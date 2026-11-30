-- Prove2me | solution 1 for SwitchingRegret.Dyadic.cont_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:15.044084+00:00
-- url     : https://prove2.me/submissions/503a5759-96c4-48c1-965e-0c3ecb861b24

import Theorems.hex_11.hex_f2.Thm_SwitchingRegret_Dyadic_trajectory_measurable

open MeasureTheory

namespace SwitchingRegret.Dyadic.Meas2

instance finsetMS {ι : Type*} : MeasurableSpace (Finset ι) := ⊤

theorem meas_dep {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] {a : α → β} (ha : Measurable a)
    {h : β → α → γ} (hh : ∀ b, Measurable (h b)) : Measurable fun x => h (a x) x := by
  have : Measurable (fun p : α × β => h p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hh b)
  exact this.comp (measurable_id.prodMk ha)

theorem filter_meas {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (P : ι → α → Prop)
    {dec : ∀ x, DecidablePred fun i => P i x} (hP : ∀ i ∈ s, MeasurableSet {x | P i x}) :
    Measurable (fun x => s.filter (fun i => P i x)) := by
  classical
  intro B _
  have key : ∀ S ∈ s.powerset, MeasurableSet {x | s.filter (fun i => P i x) = S} := by
    intro S hS
    have : {x | s.filter (fun i => P i x) = S} = ⋂ i ∈ s, {x | P i x ↔ i ∈ S} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro h i hi
        rw [← h]; simp [hi]
      · intro h
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hp⟩; exact (h i hi).1 hp
        · intro hiS
          have hi := Finset.mem_powerset.1 hS hiS
          exact ⟨hi, (h i hi).2 hiS⟩
    rw [this]
    refine MeasurableSet.biInter (Finset.countable_toSet s) (fun i hi => ?_)
    by_cases hiS : i ∈ S
    · simpa [hiS] using hP i hi
    · have e : {x | P i x ↔ i ∈ S} = {x | P i x}ᶜ := by ext x; simp [hiS]
      rw [e]; exact (hP i hi).compl
  have : (fun x => s.filter (fun i => P i x)) ⁻¹' B =
      ⋃ S ∈ s.powerset.filter (fun S => S ∈ B), {x | s.filter (fun i => P i x) = S} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_powerset, exists_prop]
    constructor
    · intro hx; exact ⟨_, ⟨Finset.filter_subset _ _, hx⟩, rfl⟩
    · rintro ⟨S, ⟨_, hS⟩, rfl⟩; exact hS
  rw [this]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) (fun S hS => ?_)
  exact key S (Finset.mem_filter.1 hS).1

theorem sum_filter_meas {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (P : ι → α → Prop)
    {dec : ∀ x, DecidablePred fun i => P i x} (f : ι → α → ℝ)
    (hP : ∀ i ∈ s, MeasurableSet {x | P i x}) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x => ∑ i ∈ s.filter (fun i => P i x), f i x := by
  have : (fun x => ∑ i ∈ s.filter (fun i => P i x), f i x) =
      fun x => ∑ i ∈ s, if P i x then f i x else 0 := by
    funext x; rw [Finset.sum_filter]
  rw [this]
  exact Finset.measurable_sum _ (fun i hi => Measurable.ite (hP i hi) (hf i hi) measurable_const)


theorem sum_rand_meas {α ι : Type*} [MeasurableSpace α] [Fintype ι] (A : α → Finset ι)
    (f : ι → α → ℝ) (hA : ∀ i, MeasurableSet {x | i ∈ A x}) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => ∑ i ∈ A x, f i x := by
  classical
  have : (fun x => ∑ i ∈ A x, f i x) =
      fun x => ∑ i ∈ Finset.univ.filter (fun i => i ∈ A x), f i x := by
    funext x; congr 1; ext i; simp
  rw [this]
  exact sum_filter_meas _ _ f (fun i _ => hA i) (fun i _ => hf i)

/-- The measurable fields of a family of choices. -/
structure ChoiceMeas {α : Type*} [MeasurableSpace α] {K T : ℕ} (C : α → Choice K T) : Prop where
  p : ∀ i, Measurable fun x => (C x).p i
  q : ∀ i, Measurable fun x => (C x).state.q i
  x : ∀ J i, Measurable fun x => (C x).state.x J i
  rates : ∀ J, Measurable fun x => (C x).state.rates J
  credit : Measurable fun x => (C x).state.credit
  arm : Measurable fun x => (C x).arm
  main : Measurable fun x => (C x).main
  epoch : Measurable fun x => (C x).state.epoch
  active : ∀ J, MeasurableSet {x | J ∈ (C x).state.active}

theorem choiceMeas_of_traj {K T : ℕ} [NeZero K] {Θ : Type*} [MeasurableSpace Θ]
    (ell : LossTable K) (seeds : Θ → ℕ → EpochSeed T)
    (hs : ∀ e (k : SeedKey T), Measurable fun θ => seeds θ e k)
    (restart : Bool) (tau j t : ℕ) :
    ChoiceMeas (fun θ => trajectory ell (seeds θ) restart tau j t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    trajectory_measurable ell seeds hs restart tau j t
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem cont_choiceMeas {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau t : ℕ) :
    ChoiceMeas (fun xi : EpochSeed T => cont ell j tau xi t) :=
  choiceMeas_of_traj ell (fun xi _ => xi) (fun _ k => measurable_pi_apply k) false tau j t

theorem run_choiceMeas {K T : ℕ} [NeZero K] (ell : LossTable K) (t : ℕ) :
    ChoiceMeas (fun omega : RunSeed T => run ell omega t) :=
  choiceMeas_of_traj ell (fun (omega : RunSeed T) e => omega (timeKey T e))
    (fun e k => (measurable_pi_apply k).comp (measurable_pi_apply (timeKey T e))) true 1 1 t

section
variable {α : Type*} [MeasurableSpace α] {K T : ℕ} {C : α → Choice K T}

theorem ChoiceMeas.mainSet (hC : ChoiceMeas C) : MeasurableSet {x | (C x).main = true} :=
  hC.main (measurableSet_singleton true)

theorem ChoiceMeas.massM (hC : ChoiceMeas C) (J : Dyad T) :
    Measurable fun x => mass ((C x).state.x J) := by
  unfold mass; exact Finset.measurable_sum _ (fun i _ => hC.x J i)

theorem ChoiceMeas.dotq (hC : ChoiceMeas C) (v : Vec K) :
    Measurable fun x => dot (C x).state.q v := by
  unfold dot; exact Finset.measurable_sum _ (fun i _ => (hC.q i).mul_const _)

theorem ChoiceMeas.dotp (hC : ChoiceMeas C) (v : Vec K) :
    Measurable fun x => dot (C x).p v := by
  unfold dot; exact Finset.measurable_sum _ (fun i _ => (hC.p i).mul_const _)

theorem ChoiceMeas.credit_sample (hC : ChoiceMeas C) (ell : LossTable K) (t : ℕ) :
    Measurable fun x => creditSample (C x) (ell t (C x).arm) := by
  have key := meas_dep (γ := ℝ) (h := fun (b : Fin K) (x : α) => if (C x).main then (0:ℝ) else
        ell t b * ((C x).state.q b / (C x).p b - 1)) hC.arm
    (fun b => Measurable.ite hC.mainSet measurable_const
      (measurable_const.mul (((hC.q b).div (hC.p b)).sub measurable_const)))
  exact key

theorem ChoiceMeas.denom (hC : ChoiceMeas C) :
    Measurable fun x => denominatorTerm (C x) := by
  have key := meas_dep (γ := ℝ) (h := fun (b : Fin K) (x : α) => if (C x).main then (0:ℝ) else
        alpha T * ∑ J ∈ (C x).state.active,
          (C x).state.rates J *
            ((C x).state.x J b / ((C x).p b * ((C x).p b + (C x).state.rates J)) +
              ((1 - mass ((C x).state.x J)) * (C x).state.q b + (C x).state.x J b) /
                (2 * ((C x).p b + (C x).state.rates J) ^ 2))) hC.arm
    (fun b => Measurable.ite hC.mainSet measurable_const
      (measurable_const.mul (sum_rand_meas _ _ hC.active (fun J =>
        (hC.rates J).mul (Measurable.add
          ((hC.x J b).div ((hC.p b).mul ((hC.p b).add (hC.rates J))))
          ((((measurable_const.sub (hC.massM J)).mul (hC.q b)).add (hC.x J b)).div
            (measurable_const.mul (((hC.p b).add (hC.rates J)).pow_const 2))))))))
  exact key

end

end SwitchingRegret.Dyadic.Meas2

namespace SwitchingRegret.Dyadic.Meas2

theorem negativeCredit_eq {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) :
    negativeCredit ell j tau xi = if h : (Finset.Icc tau T).Nonempty then
      max ((Finset.Icc tau T).sup' h (fun n => max 0 (-continuationCredit ell j tau xi n))) 0
      else 0 := by
  unfold negativeCredit
  split_ifs with h
  · apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_max_right _ _
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
        exact le_max_of_le_left (Finset.le_sup' (fun n => max 0 (-continuationCredit ell j tau xi n)) hn)
    · apply max_le
      · apply Finset.sup'_le
        intro n hn
        exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
          (fun n => max 0 (-continuationCredit ell j tau xi n)) hn))
      · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  · have : Finset.Icc tau T = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
    simp [this]

theorem intervalRate_meas {K T : ℕ} (j : ℕ) (J : Dyad T) :
    Measurable fun xi : EpochSeed T => intervalRate K T j xi J := by
  unfold intervalRate rateSeed
  exact measurable_const.div (measurable_pi_apply _)

end SwitchingRegret.Dyadic.Meas2

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.Meas2

theorem solution {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) :
    (∀ n, Measurable fun xi : EpochSeed T => continuationCredit ell j tau xi n) ∧
      Measurable (fun xi : EpochSeed T => rho ell j tau xi) ∧
      Measurable (fun xi : EpochSeed T => stoppedRegret ell u j tau xi) ∧
      Measurable (fun xi : EpochSeed T => stoppedLength ell j tau xi) ∧
      Measurable (fun xi : EpochSeed T => stoppedAdvantage ell u j tau xi) ∧
      (∀ n, Measurable fun xi : EpochSeed T => W ell u j tau xi n) ∧
      Measurable (fun xi : EpochSeed T => Gamma K T j tau xi) ∧
      Measurable (fun xi : EpochSeed T => negativeCredit ell j tau xi) ∧
      (∀ n, Measurable fun xi : EpochSeed T => advantageSum ell u j tau xi n) ∧
      (∀ n, Measurable fun xi : EpochSeed T => denominatorSum ell j tau xi n) ∧
      (∀ J n, Measurable fun xi : EpochSeed T => advantage ell u j tau xi J n) ∧
      (∀ (family : Finset (Dyad T)) n,
        Measurable fun xi : EpochSeed T => familyAdvantage ell u j tau xi family n) ∧
      (∀ (family : Finset (Dyad T)) n,
        Measurable fun xi : EpochSeed T => estimatedAdvantage ell u j tau xi family n) ∧
      (∀ (family : Finset (Dyad T)) (g : Dyad T → ℝ),
        Measurable fun xi : EpochSeed T => armPenalty (K := K) j xi family g) := by
  have hC : ∀ t, ChoiceMeas (fun xi : EpochSeed T => cont ell j tau xi t) :=
    fun t => cont_choiceMeas ell j tau t
  have hcred : ∀ n, Measurable fun xi : EpochSeed T => continuationCredit ell j tau xi n :=
    fun n => Finset.measurable_sum _ (fun t _ => (hC t).credit_sample ell t)
  have hrho : Measurable fun xi : EpochSeed T => rho ell j tau xi := by
    have hf := filter_meas (α := EpochSeed T) (dec := fun _ => inferInstance) (Finset.Icc tau T)
      (fun n xi => 4 * (K:ℝ) * T * eta K T j ≤ continuationCredit ell j tau xi n)
      (fun n _ => measurableSet_le measurable_const (hcred n))
    exact (measurable_from_top
      (f := fun S : Finset ℕ => if h : S.Nonempty then S.min' h else T)).comp hf
  have hreg : ∀ m, Measurable fun xi : EpochSeed T =>
      regretOn (cont ell j tau xi) ell u (Finset.Icc tau m) true := fun m => by
    simp only [regretOn, ↓reduceIte]
    exact Finset.measurable_sum _ (fun t _ => ((hC t).dotq (ell t)).sub measurable_const)
  have hadv : ∀ J n, Measurable fun xi : EpochSeed T => advantage ell u j tau xi J n := by
    intro J n
    unfold advantage
    refine sum_filter_meas _ (fun t xi => t ≤ n ∧ (cont ell j tau xi t).main = false) _
      (fun t _ => ?_) (fun t _ => ((hC t).dotq (ell t)).sub measurable_const)
    by_cases htn : t ≤ n
    · convert (hC t).main (measurableSet_singleton false) using 1
      ext x; simp [htn]
    · simp [htn]
  have hadvS : ∀ n, Measurable fun xi : EpochSeed T => advantageSum ell u j tau xi n :=
    fun n => Finset.measurable_sum _ (fun J _ => hadv J n)
  refine ⟨hcred, hrho, ?_, ?_, ?_, ?_, ?_, ?_, hadvS, ?_, hadv, ?_, ?_, ?_⟩
  · exact meas_dep (γ := ℝ)
      (h := fun m xi => regretOn (cont ell j tau xi) ell u (Finset.Icc tau m) true) hrho hreg
  · exact (measurable_from_nat (f := fun m => ((Finset.Icc tau m).card : ℝ))).comp hrho
  · exact meas_dep (γ := ℝ) (h := fun m xi => advantageSum ell u j tau xi m) hrho hadvS
  · intro n
    unfold W
    refine measurable_const.mul (Finset.measurable_sum _ (fun J _ => ?_))
    exact Measurable.ite (measurableSet_le measurable_const
      ((intervalRate_meas j J).mul (hadv J n))) (hadv J n) measurable_const
  · unfold Gamma
    exact Finset.measurable_sum _ (fun J _ => measurable_const.mul
      ((measurable_const.mul (intervalRate_meas j J)).min measurable_const))
  · have : (fun xi : EpochSeed T => negativeCredit ell j tau xi) = fun xi =>
        if h : (Finset.Icc tau T).Nonempty then
        max ((Finset.Icc tau T).sup' h (fun n => max 0 (-continuationCredit ell j tau xi n))) 0
        else 0 := funext (negativeCredit_eq ell j tau)
    rw [this]
    by_cases h : (Finset.Icc tau T).Nonempty
    · simp only [h, dite_true]
      refine Measurable.max ?_ measurable_const
      have hs := Finset.measurable_sup' h
        (f := fun n (xi : EpochSeed T) => max 0 (-continuationCredit ell j tau xi n))
        (fun n _ => measurable_const.max (hcred n).neg)
      convert hs using 1
      funext xi
      rw [Finset.sup'_apply]
    · simp only [h, dite_false]
      exact measurable_const
  · intro n
    exact Finset.measurable_sum _ (fun t _ => (hC t).denom)
  · intro family n
    unfold familyAdvantage
    exact measurable_const.mul (Finset.measurable_sum _ (fun J _ => hadv J n))
  · intro family n
    unfold estimatedAdvantage
    refine measurable_const.mul (Finset.measurable_sum _ (fun J _ => ?_))
    refine sum_filter_meas _ (fun t xi => t ≤ n ∧ (cont ell j tau xi t).main = false) _
      (fun t _ => ?_) (fun t _ => ?_)
    · by_cases htn : t ≤ n
      · convert (hC t).main (measurableSet_singleton false) using 1
        ext x; simp [htn]
      · simp [htn]
    · have hCt := hC t
      have key := meas_dep (γ := ℝ) (h := fun (b : Fin K) (xi : EpochSeed T) =>
          dot (cont ell j tau xi t).state.q (fun i => if i = b then ell t b /
            ((cont ell j tau xi t).p b + (cont ell j tau xi t).state.rates J) else 0) -
          (if u (first J) = b then ell t b /
            ((cont ell j tau xi t).p b + (cont ell j tau xi t).state.rates J) else 0))
        hCt.arm (fun b => by
          refine Measurable.sub ?_ ?_
          · unfold dot
            refine Finset.measurable_sum _ (fun i _ => (hCt.q i).mul ?_)
            by_cases hib : i = b
            · simp only [hib, ↓reduceIte]
              exact measurable_const.div ((hCt.p b).add (hCt.rates J))
            · simp only [hib, ↓reduceIte]; exact measurable_const
          · by_cases hub : u (first J) = b
            · simp only [hub, ↓reduceIte]
              exact measurable_const.div ((hCt.p b).add (hCt.rates J))
            · simp only [hub, ↓reduceIte]; exact measurable_const)
      exact key
  · intro family g
    unfold armPenalty
    exact Finset.measurable_sum _ (fun J _ =>
      (measurable_const.div (intervalRate_meas j J)).mul measurable_const)
