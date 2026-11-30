-- Prove2me | solution 1 for IntroDelayAMDP.Infra.tape_measurability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:39:53.74807+00:00
-- url     : https://prove2.me/submissions/a217cf3c-1a57-41c4-96b9-47aa7a74acc9

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_c3.hex_c8.Def_IntroDelayAMDP_tapeFilt
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj

open MeasureTheory

namespace IntroDelayAMDP.TapeAux

/-- A map with countable range whose fibres are measurable. -/
def Disc {Ω X : Type*} (m : MeasurableSpace Ω) (F : Ω → X) : Prop :=
  (Set.range F).Countable ∧ ∀ x, MeasurableSet[m] (F ⁻¹' {x})

lemma disc_const {Ω X : Type*} (m : MeasurableSpace Ω) (x : X) : Disc m (fun _ : Ω => x) := by
  refine ⟨(Set.countable_singleton x).mono (by rintro _ ⟨_, rfl⟩; rfl), fun y => ?_⟩
  by_cases h : x = y
  · subst h
    have : (fun _ : Ω => x) ⁻¹' {x} = Set.univ := by ext; simp
    rw [this]; exact @MeasurableSet.univ _ m
  · have : (fun _ : Ω => x) ⁻¹' {y} = ∅ := by ext; simp [h]
    rw [this]; exact @MeasurableSet.empty _ m

lemma disc_bind {Ω X Y : Type*} {m : MeasurableSpace Ω} {F : Ω → X} (hF : Disc m F)
    {Ψ : X → Ω → Y} (hΨ : ∀ x, Disc m (Ψ x)) : Disc m (fun ω => Ψ (F ω) ω) := by
  constructor
  · apply (hF.1.biUnion (fun x _ => (hΨ x).1)).mono
    rintro _ ⟨ω, rfl⟩
    exact Set.mem_biUnion (x := F ω) ⟨ω, rfl⟩ ⟨ω, rfl⟩
  · intro y
    have : (fun ω => Ψ (F ω) ω) ⁻¹' {y} = ⋃ x ∈ Set.range F, (F ⁻¹' {x} ∩ Ψ x ⁻¹' {y}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_range, exists_prop]
      constructor
      · intro h; exact ⟨F ω, ⟨ω, rfl⟩, rfl, h⟩
      · rintro ⟨x, _, h1, h2⟩; subst h1; exact h2
    rw [this]
    exact MeasurableSet.biUnion hF.1 (fun x _ => (hF.2 x).inter ((hΨ x).2 y))

lemma disc_comp {Ω X Y : Type*} {m : MeasurableSpace Ω} {F : Ω → X} (hF : Disc m F)
    (g : X → Y) : Disc m (fun ω => g (F ω)) :=
  disc_bind hF (fun x => disc_const m (g x))

lemma disc_mono {Ω X : Type*} {m m' : MeasurableSpace Ω} (h : m ≤ m') {F : Ω → X}
    (hF : Disc m F) : Disc m' F :=
  ⟨hF.1, fun x => h _ (hF.2 x)⟩

lemma disc_of_fibers {Ω X : Type*} [Countable X] {m : MeasurableSpace Ω} {F : Ω → X}
    (h : ∀ x, MeasurableSet[m] (F ⁻¹' {x})) : Disc m F :=
  ⟨Set.to_countable _, h⟩

lemma disc_pi {Ω ι : Type*} [Fintype ι] {X : ι → Type*} {m : MeasurableSpace Ω}
    {F : Ω → ∀ i, X i} (h : ∀ i, Disc m (fun ω => F ω i)) : Disc m F := by
  constructor
  · apply (Set.countable_pi (fun i => (h i).1)).mono
    rintro _ ⟨ω, rfl⟩ i
    exact ⟨ω, rfl⟩
  · intro x
    have : F ⁻¹' {x} = ⋂ i, (fun ω => F ω i) ⁻¹' {x i} := by
      ext ω; simp [funext_iff]
    rw [this]; exact MeasurableSet.iInter (fun i => (h i).2 (x i))

lemma disc_factor {Ω X Y : Type*} [Nonempty Ω] {m : MeasurableSpace Ω} {Z : Ω → X} {G : Ω → Y}
    (hZ : Disc m Z) (hG : ∀ ω ω', Z ω = Z ω' → G ω = G ω') : Disc m G := by
  have : G = fun ω => (fun z => G (Classical.epsilon (fun ω' => Z ω' = z))) (Z ω) := by
    funext ω
    exact hG _ _ (Classical.epsilon_spec (p := fun ω' => Z ω' = Z ω) ⟨ω, rfl⟩).symm
  rw [this]; exact disc_comp hZ (fun z => G (Classical.epsilon (fun ω' => Z ω' = z)))

lemma disc_measurable {Ω X : Type*} {m : MeasurableSpace Ω} {F : Ω → X} (hF : Disc m F)
    (g : X → ℝ) : Measurable[m] (fun ω => g (F ω)) := by
  intro B _
  have : (fun ω => g (F ω)) ⁻¹' B = ⋃ x ∈ Set.range F ∩ (g ⁻¹' B), F ⁻¹' {x} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h; exact ⟨F ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
  rw [this]
  exact MeasurableSet.biUnion (hF.1.mono Set.inter_subset_left) (fun x _ => hF.2 x)

/-- the preimage of a measurable set under a measurable real map, with countable target. -/
lemma disc_of_real {Ω X : Type*} [Countable X] {m : MeasurableSpace Ω} {r : Ω → ℝ}
    (hr : Measurable[m] r) (g : ℝ → X) (hg : ∀ x, MeasurableSet (g ⁻¹' {x})) :
    Disc m (fun ω => g (r ω)) :=
  disc_of_fibers (fun x => hr (hg x))

lemma choose_eq_of_pred_eq {α : Type*} {p q : α → Prop} (hpq : p = q) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : Classical.choose hp = Classical.choose hq := by
  subst hpq; rfl

open Classical in
lemma sampleCat_measurableSet {X : Type} [Fintype X] (d : X) (q : X → ℝ) (x : X) :
    MeasurableSet {u : ℝ | sampleCat d q u = x} := by
  set n := Fintype.card X
  let R : ℝ → Fin n → Prop := fun u j =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), q ((Fintype.equivFin X).symm i)) ≤ u ∧
      u < ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < (j : ℕ) + 1),
        q ((Fintype.equivFin X).symm i)
  let W : Finset (Fin n) → X := fun S =>
    if h : ∃ j, j ∈ S then (Fintype.equivFin X).symm (Classical.choose h) else d
  have key : ∀ u, sampleCat d q u = W (Finset.univ.filter (R u)) := by
    intro u
    unfold sampleCat
    simp only [W]
    by_cases h : ∃ j, R u j
    · have h' : ∃ j, j ∈ Finset.univ.filter (R u) := by simpa using h
      rw [dif_pos h, dif_pos h']
      congr 1
      apply choose_eq_of_pred_eq
      funext j; apply propext
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    · have h' : ¬ ∃ j, j ∈ Finset.univ.filter (R u) := by simpa using h
      rw [dif_neg h, dif_neg h']
  have hF : Disc (borel ℝ) (fun u => Finset.univ.filter (R u)) := by
    apply disc_of_fibers
    intro S
    have : (fun u => Finset.univ.filter (R u)) ⁻¹' {S} =
        ⋂ j : Fin n, {u | R u j ↔ j ∈ S} := by
      ext u; simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter (fun j => ?_)
    have hRm : MeasurableSet {u | R u j} :=
      (measurableSet_Ici).inter (measurableSet_Iio)
    by_cases hj : j ∈ S
    · have e : {u | R u j ↔ j ∈ S} = {u | R u j} := by ext; simp [hj]
      rw [e]; exact hRm
    · have e : {u | R u j ↔ j ∈ S} = {u | R u j}ᶜ := by ext; simp [hj]
      rw [e]; exact hRm.compl
  have := (disc_comp hF W).2 x
  have e : {u : ℝ | sampleCat d q u = x} = (fun u => W (Finset.univ.filter (R u))) ⁻¹' {x} := by
    ext u; simp [key u]
  rw [e]; exact this


lemma disc_decide_lt {Ω : Type*} {m : MeasurableSpace Ω} {r : Ω → ℝ} (hr : Measurable[m] r)
    (c : ℝ) : Disc m (fun ω => decide (r ω < c)) := by
  apply disc_of_fibers
  intro b
  cases b
  · have : (fun ω => decide (r ω < c)) ⁻¹' {false} = (r ⁻¹' Set.Iio c)ᶜ := by ext; simp
    rw [this]; exact (hr measurableSet_Iio).compl
  · have : (fun ω => decide (r ω < c)) ⁻¹' {true} = r ⁻¹' Set.Iio c := by ext; simp
    rw [this]; exact hr measurableSet_Iio

set_option linter.unusedSectionVars false
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H K : ℕ}

lemma coord_meas (κ : ℕ) (c : Coord St A K H) (hc : coordEpisode c < κ) :
    Measurable[tapeFilt St A K H κ] (fun ω : Tape St A K H => ((ω c : unitInterval) : ℝ)) := by
  have h1 : Measurable[MeasurableSpace.comap (fun ω : Tape St A K H => ω c) inferInstance]
      (fun ω : Tape St A K H => ω c) := comap_measurable _
  have h2 : MeasurableSpace.comap (fun ω : Tape St A K H => ω c) inferInstance ≤
      tapeFilt St A K H κ := by
    unfold tapeFilt
    exact le_iSup₂ (f := fun (c : Coord St A K H) (_ : coordEpisode c < κ) =>
      MeasurableSpace.comap (fun ω : Tape St A K H => ω c) inferInstance) c hc
  exact measurable_subtype_coe.comp (h1.mono h2 le_rfl)

lemma act_meas (κ h : ℕ) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).act h) := by
  by_cases hk : κ < K ∧ h < H
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma nxt_meas (κ h : ℕ) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).nxt h) := by
  by_cases hk : κ < K ∧ h < H
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma acc_meas (κ k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).acc k s a) := by
  by_cases hk : k < K ∧ κ < K
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma stop_meas (κ k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H (κ + 1)] (fun ω : Tape St A K H => (coins ω κ).stop k s a) := by
  by_cases hk : k < K ∧ κ < K
  · simp only [coins, dif_pos hk]
    exact coord_meas _ _ (by simp [coordEpisode])
  · simp only [coins, dif_neg hk]; exact measurable_const

lemma states_disc {Ω : Type*} {m : MeasurableSpace Ω} (L : LayeredSpace St H)
    (P : St → A → St → ℝ) (π : St → A → ℝ) (act nxt : Ω → ℕ → ℝ)
    (hact : ∀ i, Measurable[m] (fun ω => act ω i)) (hnxt : ∀ i, Measurable[m] (fun ω => nxt ω i))
    (a0 : A) : ∀ i, Disc m (fun ω => sampleStates L P π (act ω) (nxt ω) a0 i)
  | 0 => by simp only [sampleStates]; exact disc_const _ _
  | i + 1 => by
    simp only [sampleStates]
    refine disc_bind (F := fun ω => sampleStates L P π (act ω) (nxt ω) a0 i)
      (states_disc L P π act nxt hact hnxt a0 i)
      (Ψ := fun s ω => sampleCat s (P s (sampleCat a0 (π s) (act ω i))) (nxt ω i)) (fun s => ?_)
    exact disc_bind (F := fun ω => sampleCat a0 (π s) (act ω i))
      (disc_of_real (hact i) _ (fun x => sampleCat_measurableSet _ _ _))
      (Ψ := fun a ω => sampleCat s (P s a) (nxt ω i))
      (fun a => disc_of_real (hnxt i) _ (fun x => sampleCat_measurableSet _ _ _))

lemma traj_disc {Ω : Type*} {m : MeasurableSpace Ω} (L : LayeredSpace St H)
    (P : St → A → St → ℝ) (π : St → A → ℝ) (act nxt : Ω → ℕ → ℝ)
    (hact : ∀ i, Measurable[m] (fun ω => act ω i)) (hnxt : ∀ i, Measurable[m] (fun ω => nxt ω i))
    (a0 : A) (i : ℕ) : Disc m (fun ω => sampleTraj L P π (act ω) (nxt ω) a0 i) := by
  simp only [sampleTraj]
  exact disc_bind (F := fun ω => sampleStates L P π (act ω) (nxt ω) a0 i)
    (states_disc L P π act nxt hact hnxt a0 i)
    (Ψ := fun s ω => (s, sampleCat a0 (π s) (act ω i)))
    (fun s => disc_comp (disc_of_real (hact i) _ (fun x => sampleCat_measurableSet _ _ _)) _)

lemma sampleTraj_tail (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ)
    (act nxt act' nxt' : ℕ → ℝ) (a0 : A) (hact : ∀ n, H ≤ n → act n = act' n)
    (hnxt : ∀ n, H ≤ n → nxt n = nxt' n)
    (h : ∀ i ≤ H, sampleTraj L P π act nxt a0 i = sampleTraj L P π act' nxt' a0 i) :
    sampleTraj L P π act nxt a0 = sampleTraj L P π act' nxt' a0 := by
  have hs : ∀ n, sampleStates L P π act nxt a0 n = sampleStates L P π act' nxt' a0 n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hn : n + 1 ≤ H
      · have := congrArg Prod.fst (h (n + 1) hn)
        simpa [sampleTraj] using this
      · simp only [sampleStates]
        rw [ih, hact n (by omega), hnxt n (by omega)]
  funext n
  by_cases hn : n ≤ H
  · exact h n hn
  · simp only [sampleTraj]
    rw [hs n, hact n (by omega)]

lemma algStep_congr (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (a0 : A) (σ : AlgState St A) (κ : ℕ) (c c' : EpisodeCoins St A)
    (hτ : sampleTraj L P (expPolicy p.eta σ.cumG) c.act c.nxt a0 =
      sampleTraj L P (expPolicy p.eta σ.cumG) c'.act c'.nxt a0)
    (hacc : ∀ k s a, (c.acc k s a < min 1 (accProb (σ.pol k) (expPolicy p.eta σ.cumG)
        (fun i : Fin (L.layer s + 1) => sampleTraj L P (expPolicy p.eta σ.cumG) c.act c.nxt a0 i))) =
      (c'.acc k s a < min 1 (accProb (σ.pol k) (expPolicy p.eta σ.cumG)
        (fun i : Fin (L.layer s + 1) => sampleTraj L P (expPolicy p.eta σ.cumG) c.act c.nxt a0 i))))
    (hstop : ∀ k s a, (c.stop k s a < p.gamma) = (c'.stop k s a < p.gamma)) :
    algStep L P ℓ p a0 σ κ c = algStep L P ℓ p a0 σ κ c' := by
  simp only [algStep, hacc, hstop]
  rw [hτ]

variable [Nonempty A]

instance : Nonempty (Tape St A K H) := ⟨fun _ => 0⟩

lemma step_disc (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (σ : AlgState St A) (κ : ℕ) :
    Disc (tapeFilt St A K H (κ + 1))
      (fun ω => algStep L P ℓ p (Classical.arbitrary A) σ κ (coins ω κ)) := by
  set π := expPolicy p.eta σ.cumG with hπ
  set a0 := Classical.arbitrary A
  set m := tapeFilt St A K H (κ + 1)
  let τ : Tape St A K H → ℕ → St × A :=
    fun ω => sampleTraj L P π (coins ω κ).act (coins ω κ).nxt a0
  let T : Tape St A K H → Fin (H + 1) → St × A := fun ω i => τ ω i
  have hT : Disc m T := disc_pi (fun i => traj_disc L P π (fun ω => (coins ω κ).act)
    (fun ω => (coins ω κ).nxt) (fun i => act_meas κ i) (fun i => nxt_meas κ i) a0 i)
  let thr : (Fin (H + 1) → St × A) → Fin K × St × A → ℝ := fun t ksa =>
    min 1 (accProb (σ.pol ksa.1) π (fun i : Fin (L.layer ksa.2.1 + 1) =>
      t ⟨i, by have := L.layer_lt ksa.2.1; omega⟩))
  let B : Tape St A K H → Fin K × St × A → Bool × Bool := fun ω ksa =>
    (decide ((coins ω κ).acc ksa.1 ksa.2.1 ksa.2.2 < thr (T ω) ksa),
      decide ((coins ω κ).stop ksa.1 ksa.2.1 ksa.2.2 < p.gamma))
  have hB : Disc m B := by
    refine disc_bind (F := T) hT (Ψ := fun t ω ksa =>
      (decide ((coins ω κ).acc ksa.1 ksa.2.1 ksa.2.2 < thr t ksa),
        decide ((coins ω κ).stop ksa.1 ksa.2.1 ksa.2.2 < p.gamma))) (fun t => ?_)
    refine disc_pi (fun ksa => ?_)
    exact disc_bind (disc_decide_lt (acc_meas κ ksa.1 ksa.2.1 ksa.2.2) (thr t ksa))
      (Ψ := fun b ω => (b, decide ((coins ω κ).stop ksa.1 ksa.2.1 ksa.2.2 < p.gamma)))
      (fun b => disc_comp (disc_decide_lt (stop_meas κ ksa.1 ksa.2.1 ksa.2.2) p.gamma) _)
  have hZ : Disc m (fun ω => (T ω, B ω)) :=
    disc_bind hT (Ψ := fun t ω => (t, B ω)) (fun t => disc_comp hB _)
  refine disc_factor hZ (fun ω ω' hZe => ?_)
  have hTe : T ω = T ω' := congrArg Prod.fst hZe
  have hBe : B ω = B ω' := congrArg Prod.snd hZe
  have hτe : τ ω = τ ω' := by
    apply sampleTraj_tail
    · intro n hn; simp [coins, show ¬ (κ < K ∧ n < H) by omega]
    · intro n hn; simp [coins, show ¬ (κ < K ∧ n < H) by omega]
    · intro i hi; exact congrFun hTe ⟨i, by omega⟩
  apply algStep_congr L P ℓ p a0 σ κ _ _ hτe
  · intro k s a
    by_cases hk : k < K ∧ κ < K
    · have h1 := congrArg Prod.fst (congrFun hBe (⟨k, hk.1⟩, s, a))
      simp only [B] at h1
      rw [← hTe] at h1
      simp only [decide_eq_decide] at h1
      exact propext h1
    · simp [coins, dif_neg hk]
  · intro k s a
    by_cases hk : k < K ∧ κ < K
    · have h1 := congrArg Prod.snd (congrFun hBe (⟨k, hk.1⟩, s, a))
      exact propext (by simpa [B] using h1)
    · simp [coins, dif_neg hk]

lemma runState_disc (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) : ∀ κ, Disc (tapeFilt St A K H κ) (fun ω => runState L P ℓ p ω κ)
  | 0 => by simp only [runState]; exact disc_const _ _
  | κ + 1 => by
    simp only [runState]
    have hmono : tapeFilt St A K H κ ≤ tapeFilt St A K H (κ + 1) := by
      unfold tapeFilt
      exact iSup₂_le fun c hc => le_iSup₂ (f := fun (c : Coord St A K H)
        (_ : coordEpisode c < κ + 1) => MeasurableSpace.comap (fun ω : Tape St A K H => ω c)
          inferInstance) c (by omega)
    exact disc_bind (disc_mono hmono (runState_disc L P ℓ p κ))
      (Ψ := fun σ ω => algStep L P ℓ p (Classical.arbitrary A) σ κ (coins ω κ))
      (fun σ => step_disc L P ℓ p σ κ)

end IntroDelayAMDP.TapeAux

open IntroDelayAMDP IntroDelayAMDP.TapeAux in
theorem solution {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (ℓ : ℕ → St → A → ℝ) (p : AlgParams) :
    (∀ κ, tapeFilt St A K H κ ≤ (inferInstance : MeasurableSpace (Tape St A K H))) ∧
    (∀ κ κ', κ ≤ κ' → tapeFilt St A K H κ ≤ tapeFilt St A K H κ') ∧
    (∀ κ, ∃ (D : Type) (_ : Countable D) (d : Tape St A K H → D) (Φ : D → AlgState St A),
      (∀ x : D, MeasurableSet[tapeFilt St A K H κ] {ω | d ω = x}) ∧
      ∀ ω, runState L P ℓ p ω κ = Φ (d ω)) ∧
    (∀ κ (i : ℕ) (x : St × A),
      MeasurableSet[tapeFilt St A K H (κ + 1)] {ω | alg1Traj L P ℓ p ω κ i = x}) ∧
    (∀ κ k s a, Measurable[tapeFilt St A K H (κ + 1)] (fun ω => (coins ω κ).acc k s a) ∧
      Measurable[tapeFilt St A K H (κ + 1)] (fun ω => (coins ω κ).stop k s a)) := by
  have hmono : ∀ κ κ', κ ≤ κ' → tapeFilt St A K H κ ≤ tapeFilt St A K H κ' := by
    intro κ κ' h
    unfold tapeFilt
    exact iSup₂_le fun c hc => le_iSup₂ (f := fun (c : Coord St A K H)
      (_ : coordEpisode c < κ') => MeasurableSpace.comap (fun ω : Tape St A K H => ω c)
        inferInstance) c (by omega)
  refine ⟨fun κ => ?_, hmono, fun κ => ?_, fun κ i x => ?_, fun κ k s a =>
    ⟨acc_meas κ k s a, stop_meas κ k s a⟩⟩
  · unfold tapeFilt
    exact iSup₂_le fun c _ => (measurable_pi_apply c).comap_le
  · have hD := runState_disc (K := K) L P ℓ p κ
    haveI : Countable (Set.range (fun ω : Tape St A K H => runState L P ℓ p ω κ)) :=
      hD.1.to_subtype
    refine ⟨Set.range (fun ω : Tape St A K H => runState L P ℓ p ω κ), inferInstance,
      fun ω => ⟨runState L P ℓ p ω κ, ω, rfl⟩, Subtype.val, fun x => ?_, fun ω => rfl⟩
    have : {ω : Tape St A K H | (⟨runState L P ℓ p ω κ, ω, rfl⟩ :
        Set.range (fun ω : Tape St A K H => runState L P ℓ p ω κ)) = x} =
        (fun ω => runState L P ℓ p ω κ) ⁻¹' {x.1} := by
      ext ω; simp [Subtype.ext_iff]
    rw [this]; exact hD.2 _
  · have hD : Disc (tapeFilt St A K H (κ + 1)) (fun ω => alg1Traj L P ℓ p ω κ i) := by
      simp only [alg1Traj, alg1Policy]
      exact disc_bind (disc_mono (hmono κ (κ + 1) (by omega)) (runState_disc L P ℓ p κ))
        (Ψ := fun σ ω => sampleTraj L P (expPolicy p.eta σ.cumG) (coins ω κ).act (coins ω κ).nxt
          (Classical.arbitrary A) i)
        (fun σ => traj_disc L P _ (fun ω => (coins ω κ).act) (fun ω => (coins ω κ).nxt)
          (fun i => act_meas κ i) (fun i => nxt_meas κ i) _ i)
    exact hD.2 x
