-- Prove2me | solution 1 for PopRAM.lemma_10_race
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-11T17:34:03.457422+00:00
-- url     : https://prove2.me/submissions/caca68c8-97ec-4101-aebe-5b69d8cc1743

import Mathlib
import Definitions.hex_9f.hex_26.Def_PopRAM_Meeting

set_option autoImplicit false
open MeasureTheory PopRAM Filter
open scoped ENNReal Topology

private theorem pairCard (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let e : Pair n ≃ ↥s := Equiv.subtypeEquivRight fun p => by simp [s, Finset.mem_offDiag]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card]
  simp [Nat.mul_sub]

private theorem oneStep (n : ℕ) (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    (pairPMF n hn).toMeasure {p | meets a b p = true} = 2 / ((n * (n-1) : ℕ) : ℝ≥0∞) := by
  classical
  let l : Pair n := ⟨(a,b), hab⟩
  let r : Pair n := ⟨(b,a), hab.symm⟩
  let : Nonempty (Pair n) := ⟨l⟩
  have ne : l ≠ r := fun e => hab (congrArg (fun p : Pair n => p.val.1) e)
  have he : {p | meets a b p = true} = (({l,r} : Finset (Pair n)) : Set (Pair n)) := by
    ext p; change (meets a b p = true) ↔ p ∈ ({l,r} : Finset (Pair n))
    simp only [Finset.mem_insert, Finset.mem_singleton, meets, decide_eq_true_eq]
    constructor
    · exact Or.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
    · exact Or.imp (congrArg Subtype.val) (congrArg Subtype.val)
  rw [he]; unfold pairPMF
  rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
  simp [ne, pairCard]

private def splice {X : Type*} (k : ℕ) (p : (ℕ → X) × (ℕ → X)) (i : ℕ) : X :=
  if i < k then p.1 i else p.2 i

private lemma spliceMeas {X : Type*} [MeasurableSpace X] (k : ℕ) : Measurable (splice (X := X) k) := by
  apply measurable_pi_lambda; intro i
  by_cases h : i < k <;> simp [splice,h] <;> fun_prop

private lemma spliceLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (P.prod P).map (splice k) = P := by
  dsimp only
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let l := s.filter (· < k)
  let r := s.filter (fun i => ¬ i < k)
  have pre : splice k ⁻¹' Set.pi (s : Set ℕ) t = (Set.pi (l : Set ℕ) t) ×ˢ (Set.pi (r : Set ℕ) t) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, l,r, Finset.mem_filter]
    constructor
    · intro h; exact ⟨fun i hi => by simpa [splice,hi.2] using h i hi.1,
                       fun i hi => by simpa [splice,hi.2] using h i hi.1⟩
    · rintro ⟨hl,hr⟩ i hi
      by_cases hk : i < k
      · simpa [splice,hk] using hl i ⟨hi,hk⟩
      · simpa [splice,hk] using hr i ⟨hi,hk⟩
  have hmeas := (measurableSet_pi s.countable_toSet).2 (Or.inl fun i _ => ht i)
  rw [Measure.map_apply (spliceMeas k) hmeas, pre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· < k) _


private def tail {X : Type*} (ω : ℕ → X) (i : ℕ) := ω (i+1)
private def block {X : Type*} (E : Set X) (U : Set (ℕ → X)) : Set (ℕ → X) :=
  {ω | ω 0 ∈ E ∧ tail ω ∈ U}

private lemma blockMeas {X : Type*} [MeasurableSpace X] {E : Set X} {U : Set (ℕ → X)}
    (hE : MeasurableSet E) (hU : MeasurableSet U) : MeasurableSet (block E U) :=
  ((measurable_pi_apply 0) hE).inter ((show Measurable (tail (X := X)) by unfold tail; fun_prop) hU)

private lemma blockLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set X} {U : Set (ℕ → X)} (hE : MeasurableSet E) (hU : MeasurableSet U) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    P (block E U) = μ E * P U := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hpre : splice 1 ⁻¹' block E U =
      ((fun (ω : ℕ → X) => ω 0) ⁻¹' E) ×ˢ (tail ⁻¹' U) := by
    ext p
    have ht : tail (splice 1 p) = tail p.2 := by funext i; simp [tail,splice]
    change (splice 1 p 0 ∈ E ∧ tail (splice 1 p) ∈ U) ↔ _
    simp [ht,splice]
  have law := spliceLaw μ 1
  change P (block E U) = μ E * P U
  calc
    _ = ((P.prod P).map (splice 1)) (block E U) := by rw [law]
    _ = _ := by
      rw [Measure.map_apply (spliceMeas _) (blockMeas hE hU),hpre,Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_apply 0) hE,
        ← Measure.map_apply (show Measurable (tail (X := X)) by unfold tail; fun_prop) hU]
      have htail : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : i+1=j+1); omega)
      rw [htail, Measure.infinitePi_map_eval]

private lemma raceStep {n : ℕ} (A H b : Fin n) (m : ℕ) (ω : ℕ → Pair n) :
    HelperFirst A H b (m+1) ω ↔ meets A b (ω 0) = false ∧
      (if meets A H (ω 0) then HelperFirst A H b m (tail ω) else HelperFirst A H b (m+1) (tail ω)) := by
  have count (t : ℕ) : ((Finset.range (t+1)).filter (fun s => meets A H (ω s) = true)).card =
      ((Finset.range t).filter (fun s => meets A H (tail ω s) = true)).card + (if meets A H (ω 0) then 1 else 0) := by
    unfold tail; rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  have avoid (t : ℕ) : (∀ s < t+1, meets A b (ω s) = false) ↔
      meets A b (ω 0) = false ∧ ∀ s < t, meets A b (tail ω s) = false := by
    constructor
    · exact fun h => ⟨h 0 (by omega), fun s hs => h (s+1) (by omega)⟩
    · rintro ⟨h0,ht⟩ (_|s) hs
      · exact h0
      · exact ht s (by omega)
  constructor
  · rintro ⟨(_|t),hc,ha⟩
    · simp at hc
    · obtain ⟨h0,ht⟩ := (avoid t).mp ha
      refine ⟨h0,?_⟩
      cases hh : meets A H (ω 0) <;> simp only [count, hh, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_left_inj] at hc ⊢ <;> exact ⟨t,hc,ht⟩
  · rintro ⟨h0,h⟩
    cases hh : meets A H (ω 0) <;> simp [hh] at h <;> obtain ⟨t,hc,ht⟩ := h
    all_goals exact ⟨t+1,by simp [count,hh,hc],(avoid t).mpr ⟨h0,ht⟩⟩

private lemma raceMeas {n : ℕ} (A H b : Fin n) (m : ℕ) :
    MeasurableSet {ω | HelperFirst A H b m ω} := by
  simp only [HelperFirst, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.iUnion; intro t
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_)
  · simp only [Finset.card_filter]
    apply measurableSet_eq_fun _ measurable_const
    apply Finset.measurable_fun_sum; intro i _
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurable_pi_apply (X := fun _ : ℕ => Pair n) i) (MeasurableSet.of_discrete (s := {p | meets A H p = true}))
  · exact (measurable_pi_apply (X := fun _ : ℕ => Pair n) i) (MeasurableSet.of_discrete (s := {p | meets A b p = false}))

private theorem race {n : ℕ} (hn : 3 ≤ n) (A H b : Fin n) (hAH : A ≠ H) (hbA : b ≠ A) (hbH : b ≠ H) (m : ℕ) :
    sched n {ω | HelperFirst A H b m ω} = (2 ^ m : ℝ≥0∞)⁻¹ := by
  classical
  have h2 : 2 ≤ n := by omega
  let μ := (pairPMF n h2).toMeasure
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hs : sched n = P := dif_pos h2
  let X := {p | meets A H p = true}
  let Y := {p | meets A b p = true}
  let Z := (X ∪ Y)ᶜ
  let R := fun m => {ω | HelperFirst A H b m ω}
  have dis : Disjoint X Y := by
    apply Set.disjoint_left.mpr
    intro p hx hy
    simp only [X,Y,Set.mem_ofPred_eq,meets,decide_eq_true_eq] at hx hy
    rcases hx with h|h <;> rcases hy with h'|h' <;> rw [h] at h' <;> simp_all
  have good (m) : MeasurableSet (R m) := raceMeas A H b m
  have splitR (m) : R (m+1) = block X (R m) ∪ block Z (R (m+1)) := by
    ext ω
    have hxy : ω 0 ∈ X → ω 0 ∈ Y → False := fun hx => Set.disjoint_left.mp dis hx
    change HelperFirst A H b (m+1) ω ↔ _
    rw [raceStep]
    simp only [Set.mem_union,block,Set.mem_ofPred_eq,Z,Set.mem_compl_iff,Set.mem_union, X, Y,R] at *
    cases hh : meets A H (ω 0) <;> cases hy : meets A b (ω 0) <;> simp_all
  have hXY : μ X = μ Y := (oneStep n h2 A H hAH).trans (oneStep n h2 A b hbA.symm).symm
  have hp : 0 < (μ X).toReal := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [show μ X = _ from oneStep n h2 A H hAH]
    exact ENNReal.div_ne_zero.mpr ⟨by norm_num, ENNReal.natCast_ne_top _⟩
  have hZ : (μ Z).toReal = 1 - 2*(μ X).toReal := by
    change μ.real (X ∪ Y)ᶜ = _
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_union dis MeasurableSet.of_discrete]
    simp only [measureReal_def, ← hXY]; ring
  have prob (j : ℕ) : (P (R j)).toReal = ((2:ℝ)^j)⁻¹ := by
    induction j with
    | zero =>
      have : R 0 = Set.univ := Set.eq_univ_of_forall fun ω => ⟨0,by simp,by simp⟩
      simp [this]
    | succ j ih =>
      have hd : Disjoint (block X (R j)) (block Z (R (j+1))) :=
        Set.disjoint_left.mpr fun _ hx hz => hz.1 (Or.inl hx.1)
      have eq : P (R (j+1)) = μ X * P (R j) + μ Z * P (R (j+1)) := by
        conv_lhs => rw [splitR, measure_union hd (blockMeas MeasurableSet.of_discrete (good _))]
        rw [blockLaw μ MeasurableSet.of_discrete (good j), blockLaw μ MeasurableSet.of_discrete (good (j+1))]
      have he := congrArg ENNReal.toReal eq
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at he
      simp only [ENNReal.toReal_mul, hZ] at he
      have hcancel : (μ X).toReal * (2*(P (R (j+1))).toReal - (P (R j)).toReal) = 0 := by linarith only [he]
      have := (mul_eq_zero.mp hcancel).resolve_left hp.ne'
      rw [pow_succ, mul_inv_rev]; linarith [ih]
  rw [hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp
  simpa using prob m

theorem solution (n : ℕ) (hn : 3 ≤ n) (A H : Fin n) (hAH : A ≠ H) (m : ℕ) :
    (∀ b : Fin n, b ≠ A → b ≠ H → sched n {ω | HelperFirst A H b m ω} = (2 ^ m : ℝ≥0∞)⁻¹) ∧
    ∀ B : Finset (Fin n), A ∉ B → H ∉ B →
      sched n {ω | ∃ b ∈ B, HelperFirst A H b m ω} ≤ (B.card : ℝ≥0∞) * (2 ^ m : ℝ≥0∞)⁻¹ := by
  classical
  refine ⟨fun b ha hh => race hn A H b hAH ha hh m, ?_⟩
  intro B hA hH
  have eq : {ω | ∃ b ∈ B, HelperFirst A H b m ω} = ⋃ b ∈ B, {ω | HelperFirst A H b m ω} := by ext; simp
  rw [eq]
  calc
    _ ≤ ∑ b ∈ B, sched n {ω | HelperFirst A H b m ω} := measure_biUnion_finset_le _ _
    _ = ∑ _b ∈ B, (2 ^ m : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl (fun b hb => race hn A H b hAH (fun eq => hA (eq ▸ hb)) (fun eq => hH (eq ▸ hb)) m)
    _ = _ := by simp
