-- Prove2me | solution 1 for LocalDecodersFT.theorem_9_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:50:16.441981+00:00
-- url     : https://prove2.me/submissions/907e17c7-4947-471d-9e67-71c6d8d8bf27

import Mathlib
import Definitions.hex_b4.hex_fb.Def_LocalDecodersFT_Groebner

open LocalDecodersFT

namespace T93

lemma zmod2_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma shift_inj {D m : ℕ} (v : Fin D → ℤ) :
    Function.Injective (fun ua : ModMon D m => (ua.1 + v, ua.2)) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext (add_right_cancel hab.1) hab.2

lemma translate_apply_shift {D m : ℕ} (v : Fin D → ℤ) (f : LMod D m) (ua : ModMon D m) :
    translate v f (ua.1 + v, ua.2) = f ua := by
  unfold LocalDecodersFT.translate
  exact Finsupp.mapDomain_apply (shift_inj v) f ua

lemma mem_support_translate {D m : ℕ} {v : Fin D → ℤ} {f : LMod D m} {ν : ModMon D m}
    (hν : ν ∈ (translate v f).support) : ∃ μ ∈ f.support, ν = (μ.1 + v, μ.2) := by
  classical
  unfold LocalDecodersFT.translate at hν
  have := Finsupp.mapDomain_support hν
  simp only [Finset.mem_image] at this
  obtain ⟨μ, hμ, rfl⟩ := this
  exact ⟨μ, hμ, rfl⟩

lemma weight_shift {D m : ℕ} (ω : Fin D → ℝ) (η : Fin m → ℕ) (μ : ModMon D m)
    (v : Fin D → ℤ) :
    weight ω η (μ.1 + v, μ.2) = weight ω η μ + ∑ i, ω i * (v i : ℝ) := by
  unfold weight
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  ring

lemma weight_inj {D m : ℕ} {ω : Fin D → ℝ} {η : Fin m → ℕ} (hωη : IsWeightOrderData ω η)
    {μ ν : ModMon D m} (h : weight ω η μ = weight ω η ν) : μ = ν := by
  obtain ⟨_, hli, _, hinj⟩ := hωη
  rw [Fintype.linearIndependent_iff] at hli
  let c : Fin (D + 1) → ℚ :=
    Fin.cons ((η μ.2 : ℚ) - (η ν.2 : ℚ)) (fun i => ((μ.1 i - ν.1 i : ℤ) : ℚ))
  have hsum : ∑ i, c i • (Fin.cons (1 : ℝ) ω : Fin (D + 1) → ℝ) i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ, Rat.smul_def]
    unfold weight at h
    push_cast
    have : ∑ i : Fin D, ((μ.1 i : ℝ) - (ν.1 i : ℝ)) * ω i =
        ∑ i, ω i * (μ.1 i : ℝ) - ∑ i, ω i * (ν.1 i : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linarith
  have hc := hli c hsum
  have h0 := hc 0
  simp only [c, Fin.cons_zero, sub_eq_zero, Nat.cast_inj] at h0
  have h2 : μ.2 = ν.2 := hinj h0
  have h1 : μ.1 = ν.1 := by
    funext i
    have := hc i.succ
    simp only [c, Fin.cons_succ, Int.cast_eq_zero, sub_eq_zero] at this
    exact this
  exact Prod.ext h1 h2

/-- positivity of weights in the orthant -/
lemma weight_pos {D m : ℕ} {ω : Fin D → ℝ} {η : Fin m → ℕ} (hωη : IsWeightOrderData ω η)
    (μ : ModMon D m) (hμ : ∀ i, 0 ≤ μ.1 i) : 0 < weight ω η μ := by
  unfold weight
  have h1 : 0 ≤ ∑ i, ω i * (μ.1 i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hωη.1 i).le (by exact_mod_cast hμ i)
  have h2 : (0 : ℝ) < η μ.2 := by exact_mod_cast hωη.2.2.1 μ.2
  linarith

/-- coordinate bound from the weight -/
lemma coord_le_weight {D m : ℕ} {ω : Fin D → ℝ} {η : Fin m → ℕ} (hωη : IsWeightOrderData ω η)
    (μ : ModMon D m) (hμ : ∀ i, 0 ≤ μ.1 i) (i : Fin D) :
    ω i * (μ.1 i : ℝ) ≤ weight ω η μ := by
  unfold weight
  have h1 : ω i * (μ.1 i : ℝ) ≤ ∑ k, ω k * (μ.1 k : ℝ) :=
    Finset.single_le_sum (f := fun k => ω k * (μ.1 k : ℝ))
      (fun k _ => mul_nonneg (hωη.1 k).le (by exact_mod_cast hμ k)) (Finset.mem_univ i)
  have h2 : (0 : ℝ) ≤ η μ.2 := by exact_mod_cast Nat.zero_le _
  linarith

section main

variable {D n m s : ℕ} (ε : TIMap D n m) (lt : Fin s → ModMon D m) (h : Fin s → LMod D n)

/-- a monomial is triggered iff it is divisible by some leading term -/
def Trig (ua : ModMon D m) : Prop := ∃ j, MonDvd (lt j) ua

lemma tm_of_trig {ua : ModMon D m} (hj : Trig lt ua) :
    ∃ j, MonDvd (lt j) ua ∧ triggeredMove lt h ua = translate (ua.1 - (lt j).1) (h j) := by
  classical
  unfold triggeredMove
  simp only
  have hJ : (Finset.univ.filter fun j => MonDvd (lt j) ua).Nonempty := by
    obtain ⟨j, hj⟩ := hj
    exact ⟨j, by simp [hj]⟩
  rw [dif_pos hJ]
  refine ⟨_, ?_, rfl⟩
  have := Finset.min'_mem _ hJ
  simpa using this

lemma tm_of_not_trig {ua : ModMon D m} (hj : ¬ Trig lt ua) : triggeredMove lt h ua = 0 := by
  classical
  unfold triggeredMove
  simp only
  have hJ : ¬ (Finset.univ.filter fun j => MonDvd (lt j) ua).Nonempty := by
    rintro ⟨j, hj'⟩
    exact hj ⟨j, by simpa using hj'⟩
  rw [dif_neg hJ]

lemma dp_succ (f : LMod D m) (t : ℕ) :
    divisionProcess ε lt h f (t + 1) =
      ((divisionProcess ε lt h f t).1 + ε.toFun (roundMove lt h (divisionProcess ε lt h f t).1),
       (divisionProcess ε lt h f t).2 + roundMove lt h (divisionProcess ε lt h f t).1) := rfl


lemma exc_tm (g : Fin s → LMod D m) (hh : ∀ j, ε.toFun (h j) = g j) {ua : ModMon D m}
    (hj : Trig lt ua) :
    ∃ j, MonDvd (lt j) ua ∧
      ε.toFun (triggeredMove lt h ua) = LocalDecodersFT.translate (ua.1 - (lt j).1) (g j) := by
  obtain ⟨j, hdvd, heq⟩ := tm_of_trig lt h hj
  refine ⟨j, hdvd, ?_⟩
  rw [heq, ε.comm, hh]

lemma exc_tm_not {ua : ModMon D m} (hj : ¬ Trig lt ua) :
    ε.toFun (triggeredMove lt h ua) = 0 := by
  rw [tm_of_not_trig lt h hj, map_zero]

lemma exc_round_apply (F : LMod D m) (ν : ModMon D m) :
    ε.toFun (roundMove lt h F) ν = ∑ ua ∈ F.support, ε.toFun (triggeredMove lt h ua) ν := by
  unfold roundMove
  rw [map_sum, Finsupp.finsetSum_apply]

lemma self_eq {j : Fin s} {ν : ModMon D m} (hd : MonDvd (lt j) ν) (f : LMod D m) :
    LocalDecodersFT.translate (ν.1 - (lt j).1) f ν = f (lt j) := by
  have key := translate_apply_shift (ν.1 - (lt j).1) f (lt j)
  have : ((lt j).1 + (ν.1 - (lt j).1), (lt j).2) = ν := Prod.ext (add_sub_cancel _ _) hd.1
  rw [this] at key
  exact key

lemma child_weight (ω : Fin D → ℝ) (η : Fin m → ℕ) (g : Fin s → LMod D m) (δ : ℝ)
    (hδ : ∀ j, ∀ μ ∈ (g j).support, μ ≠ lt j → weight ω η μ + δ ≤ weight ω η (lt j))
    {j : Fin s} {ua ν : ModMon D m} (hd : MonDvd (lt j) ua)
    (hν : ν ∈ (LocalDecodersFT.translate (ua.1 - (lt j).1) (g j)).support) (hne : ν ≠ ua) :
    weight ω η ν + δ ≤ weight ω η ua := by
  obtain ⟨μ, hμ, rfl⟩ := mem_support_translate hν
  have hua : ((lt j).1 + (ua.1 - (lt j).1), (lt j).2) = ua := Prod.ext (add_sub_cancel _ _) hd.1
  have hμne : μ ≠ lt j := by
    rintro rfl
    exact hne hua
  have h1 := hδ j μ hμ hμne
  have h2 := weight_shift ω η (lt j) (ua.1 - (lt j).1)
  rw [hua] at h2
  rw [weight_shift, h2]
  linarith

lemma round_cases (ω : Fin D → ℝ) (η : Fin m → ℕ) (g : Fin s → LMod D m)
    (hG : IsGroebnerBasis ε ω η g lt) (hh : ∀ j, ε.toFun (h j) = g j)
    (F : LMod D m) (ν : ModMon D m) (hν : ν ∈ (F + ε.toFun (roundMove lt h F)).support) :
    (∃ ua ∈ F.support, ∃ j, MonDvd (lt j) ua ∧ ν ≠ ua ∧
        ν ∈ (LocalDecodersFT.translate (ua.1 - (lt j).1) (g j)).support) ∨
      (ν ∈ F.support ∧ ¬ Trig lt ν) := by
  classical
  by_cases hex : ∃ ua ∈ F.support, ua ≠ ν ∧ ε.toFun (triggeredMove lt h ua) ν ≠ 0
  · obtain ⟨ua, hua, hne, hval⟩ := hex
    left
    by_cases ht : Trig lt ua
    · obtain ⟨j, hd, heq⟩ := exc_tm ε lt h g hh ht
      refine ⟨ua, hua, j, hd, fun h' => hne h'.symm, ?_⟩
      rw [Finsupp.mem_support_iff, ← heq]
      exact hval
    · exfalso
      apply hval
      rw [exc_tm_not ε lt h ht]
      rfl
  · push Not at hex
    right
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, exc_round_apply] at hν
    by_cases hF : ν ∈ F.support
    · rw [Finset.sum_eq_single_of_mem ν hF (fun ua hua hne => hex ua hua hne)] at hν
      refine ⟨hF, fun ht => ?_⟩
      obtain ⟨j, hd, heq⟩ := exc_tm ε lt h g hh ht
      rw [heq, self_eq lt hd] at hν
      have h1 : F ν = 1 := zmod2_eq_one (Finsupp.mem_support_iff.mp hF)
      have h2 : g j (lt j) = 1 := zmod2_eq_one (Finsupp.mem_support_iff.mp (hG.1 j).2.1)
      rw [h1, h2] at hν
      exact hν (by decide)
    · exfalso
      rw [Finset.sum_eq_zero (fun ua hua => hex ua hua (fun h' => hF (h' ▸ hua)))] at hν
      rw [Finsupp.notMem_support_iff.mp hF] at hν
      exact hν (by simp)

lemma corr_cases (F : LMod D m) (ν : ModMon D n) (hν : ν ∈ (roundMove lt h F).support) :
    ∃ ua ∈ F.support, ∃ j, MonDvd (lt j) ua ∧
      ν ∈ (LocalDecodersFT.translate (ua.1 - (lt j).1) (h j)).support := by
  classical
  unfold roundMove at hν
  have := Finsupp.support_finsetSum hν
  rw [Finset.mem_biUnion] at this
  obtain ⟨ua, hua, hν'⟩ := this
  by_cases ht : Trig lt ua
  · obtain ⟨j, hd, heq⟩ := tm_of_trig lt h ht
    rw [heq] at hν'
    exact ⟨ua, hua, j, hd, hν'⟩
  · rw [tm_of_not_trig lt h ht] at hν'
    simp at hν'


end main

open Classical in
theorem main {D n m s : ℕ} (ε : TIMap D n m) (ω : Fin D → ℝ) (η : Fin m → ℕ)
    (hωη : IsWeightOrderData ω η) (g : Fin s → LMod D m) (lt : Fin s → ModMon D m)
    (hG : IsGroebnerBasis ε ω η g lt) (h : Fin s → LMod D n) (hh : ∀ j, ε.toFun (h j) = g j) :
    ∃ C : ℕ, ∀ (W : ℕ) (f : LMod D m), f ∈ Set.range ε.toFun →
      (∀ ua ∈ f.support, ∀ i, 0 ≤ ua.1 i ∧ ua.1 i ≤ W) →
      (∀ t, C * (W + 1) ≤ t → (divisionProcess ε lt h f t).1 = 0) ∧
      (∀ t, ∀ ua ∈ (divisionProcess ε lt h f t).1.support, ∀ i,
        0 ≤ ua.1 i ∧ ua.1 i ≤ (C * (W + 1) : ℕ)) ∧
      ∀ t, ∃ corner : Fin D → ℤ, ∀ ua ∈ (divisionProcess ε lt h f t).2.support, ∀ i,
        corner i ≤ ua.1 i ∧ ua.1 i ≤ corner i + (C * (W + 1) : ℕ) := by
  -- the weight gap δ
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ μ ∈ (g j).support, μ ≠ lt j →
      weight ω η μ + δ ≤ weight ω η (lt j) := by
    let S : Finset (Σ _ : Fin s, ModMon D m) :=
      Finset.univ.sigma (fun j => (g j).support.filter (· ≠ lt j))
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hmin⟩ :=
        S.exists_min_image (fun p => weight ω η (lt p.1) - weight ω η p.2) hS
      refine ⟨weight ω η (lt p.1) - weight ω η p.2, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        have := (hG.1 p.1).2.2 p.2 hp.1 hp.2
        linarith
      · intro j μ hμ hne
        have := hmin ⟨j, μ⟩ (by simp [S, hμ, hne])
        simp only at this
        linarith
    · refine ⟨1, one_pos, ?_⟩
      intro j μ hμ hne
      exact absurd ⟨⟨j, μ⟩, by simp [S, hμ, hne]⟩ hS
  -- coordinate bound for the `h j` and the leading terms
  set A : ℕ := ∑ j, ∑ μ ∈ (h j).support, ∑ i, (μ.1 i).natAbs +
    ∑ j, ∑ i, ((lt j).1 i).natAbs with hAdef
  have hAh : ∀ j, ∀ μ ∈ (h j).support, ∀ i, (μ.1 i).natAbs ≤ A := by
    intro j μ hμ i
    have h1 : (μ.1 i).natAbs ≤ ∑ i, (μ.1 i).natAbs :=
      Finset.single_le_sum (f := fun i => (μ.1 i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ i, (μ.1 i).natAbs ≤ ∑ μ ∈ (h j).support, ∑ i, (μ.1 i).natAbs :=
      Finset.single_le_sum (f := fun μ => ∑ i, (μ.1 i).natAbs) (fun _ _ => Nat.zero_le _) hμ
    have h3 : ∑ μ ∈ (h j).support, ∑ i, (μ.1 i).natAbs ≤
        ∑ j, ∑ μ ∈ (h j).support, ∑ i, (μ.1 i).natAbs :=
      Finset.single_le_sum (f := fun j => ∑ μ ∈ (h j).support, ∑ i, (μ.1 i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hAl : ∀ j, ∀ i, ((lt j).1 i).natAbs ≤ A := by
    intro j i
    have h1 : ((lt j).1 i).natAbs ≤ ∑ i, ((lt j).1 i).natAbs :=
      Finset.single_le_sum (f := fun i => ((lt j).1 i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ i, ((lt j).1 i).natAbs ≤ ∑ j, ∑ i, ((lt j).1 i).natAbs :=
      Finset.single_le_sum (f := fun j => ∑ i, ((lt j).1 i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  set Sω : ℝ := ∑ i, ω i with hSω
  set Sη : ℝ := ∑ a, (η a : ℝ) with hSη
  have hSω0 : 0 ≤ Sω := Finset.sum_nonneg fun i _ => (hωη.1 i).le
  have hSη0 : 0 ≤ Sη := Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
  set C₀ : ℕ := ⌈(Sω + Sη) / δ⌉₊ with hC₀
  set C₁ : ℕ := ⌈∑ i, (Sω + Sη) / ω i⌉₊ with hC₁
  refine ⟨C₀ + C₁ + 4 * A, ?_⟩
  intro W f hf hbox
  set w0 : ℝ := Sω * W + Sη with hw0def
  -- initial weights
  have hw0 : ∀ ν ∈ f.support, weight ω η ν ≤ w0 := by
    intro ν hν
    unfold weight
    have h1 : ∑ i, ω i * (ν.1 i : ℝ) ≤ ∑ i, ω i * (W : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have : (ν.1 i : ℝ) ≤ (W : ℝ) := by exact_mod_cast (hbox ν hν i).2
      exact mul_le_mul_of_nonneg_left this (hωη.1 i).le
    have h2 : (η ν.2 : ℝ) ≤ Sη :=
      Finset.single_le_sum (f := fun a => (η a : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ ν.2)
    rw [← Finset.sum_mul] at h1
    linarith
  -- the invariant
  have inv : ∀ t, (divisionProcess ε lt h f t).1 ∈ EpsPlus ε ∧
      ∀ ν ∈ (divisionProcess ε lt h f t).1.support,
        ¬ Trig lt ν ∨ weight ω η ν + t * δ ≤ w0 := by
    intro t
    induction t with
    | zero =>
      refine ⟨⟨hf, fun ν hν i => (hbox ν hν i).1⟩, fun ν hν => Or.inr ?_⟩
      simpa using hw0 ν hν
    | succ t ih =>
      obtain ⟨⟨hrange, horth⟩, hwt⟩ := ih
      rw [dp_succ]
      set F := (divisionProcess ε lt h f t).1 with hF
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨x, hx⟩ := hrange
        exact ⟨x + roundMove lt h F, by rw [map_add, hx]⟩
      · intro ν hν i
        rcases round_cases ε lt h ω η g hG hh F ν hν with
          ⟨ua, hua, j, hd, _, hν'⟩ | ⟨hν', _⟩
        · obtain ⟨μ, hμ, rfl⟩ := mem_support_translate hν'
          have h1 := (hG.1 j).1.2 μ hμ i
          have h2 := hd.2 i
          simp only [Pi.add_apply, Pi.sub_apply]
          linarith
        · exact horth ν hν' i
      · intro ν hν
        rcases round_cases ε lt h ω η g hG hh F ν hν with
          ⟨ua, hua, j, hd, hne, hν'⟩ | ⟨_, hnt⟩
        · right
          have h1 := child_weight lt ω η g δ hδ hd hν' hne
          have h2 : weight ω η ua + t * δ ≤ w0 := by
            rcases hwt ua hua with h3 | h3
            · exact absurd ⟨j, hd⟩ h3
            · exact h3
          push_cast
          linarith
        · exact Or.inl hnt
  -- the leading-term bound
  have hLT : ∀ t, ∀ ν ∈ (divisionProcess ε lt h f t).1.support,
      weight ω η ν + t * δ ≤ w0 := by
    intro t ν hν
    set F := (divisionProcess ε lt h f t).1 with hF
    have hne : F.support.Nonempty := ⟨ν, hν⟩
    obtain ⟨μ, hμ, hmax⟩ := F.support.exists_max_image (weight ω η) hne
    have hLTμ : IsLeadingTerm ω η F μ :=
      ⟨hμ, fun ν' hν' hne' => lt_of_le_of_ne (hmax ν' hν')
        (fun heq => hne' (weight_inj hωη heq))⟩
    have hF0 : F ≠ 0 := by
      intro h0
      rw [h0] at hν
      simp at hν
    obtain ⟨j, hj⟩ := hG.2 F (inv t).1 hF0 μ hLTμ
    have hμb : weight ω η μ + t * δ ≤ w0 := by
      rcases (inv t).2 μ hμ with h3 | h3
      · exact absurd ⟨j, hj⟩ h3
      · exact h3
    linarith [hmax ν hν]
  -- the syndrome box
  have hbox' : ∀ t, ∀ ua ∈ (divisionProcess ε lt h f t).1.support, ∀ i,
      0 ≤ ua.1 i ∧ ua.1 i ≤ (C₁ * (W + 1) : ℕ) := by
    intro t ua hua i
    have horth := (inv t).1.2 ua hua
    refine ⟨horth i, ?_⟩
    have h1 := coord_le_weight hωη ua horth i
    have h2 := hLT t ua hua
    have ht0 : (0 : ℝ) ≤ t * δ := mul_nonneg (Nat.cast_nonneg _) hδpos.le
    have hωi := hωη.1 i
    have h3 : (ua.1 i : ℝ) ≤ w0 / ω i := by
      rw [le_div_iff₀ hωi]
      linarith
    have h4 : w0 / ω i ≤ (Sω + Sη) / ω i * (W + 1) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hωi.le
      have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
      nlinarith
    have h5 : (Sω + Sη) / ω i ≤ ∑ k, (Sω + Sη) / ω k :=
      Finset.single_le_sum (f := fun k => (Sω + Sη) / ω k)
        (fun k _ => div_nonneg (by linarith) (hωη.1 k).le) (Finset.mem_univ i)
    have h6 : ∑ k, (Sω + Sη) / ω k ≤ (C₁ : ℝ) := Nat.le_ceil _
    have hW1 : (0 : ℝ) ≤ (W : ℝ) + 1 := by positivity
    have h7 : (ua.1 i : ℝ) ≤ ((C₁ * (W + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h7
  refine ⟨?_, ?_, ?_⟩
  · -- termination
    intro t ht
    by_contra hne
    obtain ⟨ν, hν⟩ := Finsupp.support_nonempty_iff.mpr hne
    have h1 := hLT t ν hν
    have h2 := weight_pos hωη ν ((inv t).1.2 ν hν)
    have h3 : ((C₀ * (W + 1) : ℕ) : ℝ) ≤ t := by
      exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by omega)) ht
    have h4 : (Sω + Sη) / δ ≤ (C₀ : ℝ) := Nat.le_ceil _
    have h5 : Sω + Sη ≤ C₀ * δ := by
      rw [div_le_iff₀ hδpos] at h4
      linarith
    have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    push_cast at h3
    have h6 : (Sω + Sη) * (W + 1) ≤ t * δ := by
      calc (Sω + Sη) * (W + 1) ≤ C₀ * δ * (W + 1) := by
            apply mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = C₀ * (W + 1) * δ := by ring
        _ ≤ t * δ := mul_le_mul_of_nonneg_right h3 hδpos.le
    have h7 : w0 ≤ (Sω + Sη) * (W + 1) := by
      rw [hw0def]
      nlinarith
    linarith
  · intro t ua hua i
    obtain ⟨h1, h2⟩ := hbox' t ua hua i
    refine ⟨h1, le_trans h2 ?_⟩
    have : C₁ * (W + 1) ≤ (C₀ + C₁ + 4 * A) * (W + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this
  · -- the correction box
    have hcorr : ∀ t, ∀ ν ∈ (divisionProcess ε lt h f t).2.support, ∀ i,
        -(2 * A : ℤ) ≤ ν.1 i ∧ ν.1 i ≤ (C₁ * (W + 1) : ℕ) + 2 * A := by
      intro t
      induction t with
      | zero =>
        intro ν hν
        simp [divisionProcess] at hν
      | succ t ih =>
        intro ν hν i
        rw [dp_succ] at hν
        have := Finsupp.support_add hν
        rw [Finset.mem_union] at this
        rcases this with hν' | hν'
        · exact ih ν hν' i
        · obtain ⟨ua, hua, j, hd, hν''⟩ := corr_cases lt h _ ν hν'
          obtain ⟨μ, hμ, rfl⟩ := mem_support_translate hν''
          have h1 := hAh j μ hμ i
          have h2 := hAl j i
          have h3 := hbox' t ua hua i
          simp only [Pi.add_apply, Pi.sub_apply]
          omega
    intro t
    refine ⟨fun _ => -(2 * A : ℤ), fun ν hν i => ?_⟩
    obtain ⟨h1, h2⟩ := hcorr t ν hν i
    refine ⟨h1, ?_⟩
    show ν.1 i ≤ -(2 * (A : ℤ)) + (((C₀ + C₁ + 4 * A) * (W + 1) : ℕ) : ℤ)
    have : C₁ * (W + 1) + 4 * A ≤ (C₀ + C₁ + 4 * A) * (W + 1) := by nlinarith
    have h3 : ((C₁ * (W + 1) : ℕ) : ℤ) + 4 * A ≤ (((C₀ + C₁ + 4 * A) * (W + 1) : ℕ) : ℤ) := by
      exact_mod_cast this
    omega

end T93

open LocalDecodersFT in
theorem solution {D n m s : ℕ} (ε : TIMap D n m) (ω : Fin D → ℝ) (η : Fin m → ℕ)
    (hωη : IsWeightOrderData ω η) (g : Fin s → LMod D m) (lt : Fin s → ModMon D m)
    (hG : IsGroebnerBasis ε ω η g lt) (h : Fin s → LMod D n) (hh : ∀ j, ε.toFun (h j) = g j) :
    ∃ C : ℕ, ∀ (W : ℕ) (f : LMod D m), f ∈ Set.range ε.toFun →
      (∀ ua ∈ f.support, ∀ i, 0 ≤ ua.1 i ∧ ua.1 i ≤ W) →
      (∀ t, C * (W + 1) ≤ t → (divisionProcess ε lt h f t).1 = 0) ∧
      (∀ t, ∀ ua ∈ (divisionProcess ε lt h f t).1.support, ∀ i,
        0 ≤ ua.1 i ∧ ua.1 i ≤ (C * (W + 1) : ℕ)) ∧
      ∀ t, ∃ corner : Fin D → ℤ, ∀ ua ∈ (divisionProcess ε lt h f t).2.support, ∀ i,
        corner i ≤ ua.1 i ∧ ua.1 i ≤ corner i + (C * (W + 1) : ℕ) :=
  T93.main ε ω η hωη g lt hG h hh
