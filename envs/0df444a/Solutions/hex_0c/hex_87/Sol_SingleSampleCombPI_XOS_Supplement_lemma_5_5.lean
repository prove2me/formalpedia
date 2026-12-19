-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:34.101956+00:00
-- url     : https://prove2.me/submissions/6d64c0e6-7f7c-4ded-b36c-a31822484c62

import Mathlib
import Definitions.hex_f4.hex_3a.Def_SingleSampleCombPI_XOS_Supplement_Knapsack

open scoped ENNReal

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open MeasureTheory

private noncomputable def ordered {n : ℕ} (r : Fin n → Item) :=
  ((List.finRange n).map r).mergeSort (fun a b => decide (b.1 ≤ a.1))

private lemma orderPerm {n : ℕ} (r : Fin n → Item) :
    (ordered r).Perm ((List.finRange n).map r) := List.mergeSort_perm _ _

private lemma orderedSum {n : ℕ} (r : Fin n → Item) (f : Item → ℝ) :
    ((ordered r).map f).sum = ∑ i, f (r i) := by
  rw [((orderPerm r).map f).sum_eq, ← List.ofFn_id, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma orderedMem {n : ℕ} (r : Fin n → Item) {a : Item} (h : a ∈ ordered r) :
    ∃ i, r i = a := by
  obtain ⟨i, _, h⟩ := List.mem_map.mp ((orderPerm r).mem_iff.mp h)
  exact ⟨i, h⟩

private lemma scan_tail (L : List Item) (hl : L.Pairwise (fun a b => b.1 ≤ a.1))
    (hn : ∀ a ∈ L, 0 ≤ a.2) (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    t < quantileScan L u ↔ u < (L.map (fun a => if t < a.1 then a.2 else 0)).sum := by
  induction L generalizing u with
  | nil => simp [quantileScan, not_lt.mpr ht, not_lt.mpr hu]
  | cons a L ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hl
    have hn' (b) (h : b ∈ L) := hn b (List.mem_cons_of_mem _ h)
    let f := fun b : Item => if t < b.1 then b.2 else 0
    have hp : 0 ≤ (L.map f).sum := by
      refine List.sum_nonneg fun z hz => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      unfold f; split <;> [exact hn' b hb; exact le_rfl]
    simp only [List.map_cons, List.sum_cons, quantileScan]
    split_ifs with h hta hta
    · exact iff_of_true hta (h.trans_le (le_add_of_nonneg_right hp))
    · have he : (L.map f).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
        exact if_neg (not_lt.mpr ((ha b hb).trans (le_of_not_gt hta)))
      rw [zero_add, he]
      exact iff_of_false hta (not_lt.mpr hu)
    · rw [ih hs hn' _ (sub_nonneg.mpr (le_of_not_gt h))]
      exact sub_lt_iff_lt_add'.trans Iff.rfl
    · have he : (L.map f).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
        exact if_neg (not_lt.mpr ((ha b hb).trans (le_of_not_gt hta)))
      rw [ih hs hn' _ (sub_nonneg.mpr (le_of_not_gt h)), zero_add, he]
      exact iff_of_false (not_lt.mpr (sub_nonneg.mpr (le_of_not_gt h))) (not_lt.mpr hu)

private lemma tail {n : ℕ} (r : Fin n → Item) (hr : ∀ i, ItemValid .divisible (r i))
    (t : ℝ) (ht : 0 ≤ t) :
    knapTail r t = uavg (fun u => if t < densityQuantile r u then 1 else 0) := by
  have sorted : (ordered r).Pairwise (fun a b => b.1 ≤ a.1) := by
    have h := List.pairwise_mergeSort (le := fun a b : Item => decide (b.1 ≤ a.1))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ h k => k.trans h)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun a b => le_total _ _)
      ((List.finRange n).map r)
    simpa only [ordered, decide_eq_true_eq] using h
  have hn (a) (ha : a ∈ ordered r) : 0 ≤ a.2 := by
    obtain ⟨i, rfl⟩ := orderedMem r ha
    exact (hr i).2.1
  let M := ∑ i, if t < (r i).1 then (r i).2 else 0
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => by split <;> [exact (hr i).2.1; exact le_rfl]
  have htau (u : ℝ) (hu : 0 ≤ u) : t < densityQuantile r u ↔ u < M := by
    have h := scan_tail _ sorted hn t ht u hu
    rw [orderedSum] at h
    exact h
  unfold uavg
  rw [← setIntegral_congr_set Ico_ae_eq_Icc]
  symm
  calc
    _ = ∫ u in Set.Ico (0:ℝ) 1, (Set.Iio M).indicator (fun _ => (1:ℝ)) u := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro u hu
      simp [Set.indicator, htau u hu.1]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio, Set.Ico_inter_Iio, setIntegral_const,
        Real.volume_real_Ico, sub_zero, max_eq_left (le_min zero_le_one hm), smul_eq_mul, mul_one]
      rfl

private lemma scan_mem (L : List Item) (u : ℝ) (h : u < (L.map Prod.snd).sum) :
    0 ≤ u → ∃ a ∈ L, quantileScan L u = a.1 := by
  induction L generalizing u with
  | nil => simp at h; exact fun hu => (not_lt_of_ge hu h).elim
  | cons a L ih =>
    intro _
    rw [quantileScan]
    split_ifs with ha
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · simp only [List.map_cons, List.sum_cons] at h
      obtain ⟨b, hb, he⟩ := ih _ (sub_lt_iff_lt_add'.mpr h) (sub_nonneg.mpr (le_of_not_gt ha))
      exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

private lemma quant_mem {n : ℕ} (r : Fin n → Item) (h : 1 ≤ ∑ i, (r i).2)
    {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) : ∃ i, densityQuantile r u = (r i).1 := by
  obtain ⟨a, ha, he⟩ := scan_mem (ordered r) u
    (by rw [orderedSum]; exact hu.2.trans_le h) hu.1
  obtain ⟨i, rfl⟩ := orderedMem r ha
  exact ⟨i, he⟩

private lemma scan_meas (L : List Item) : Measurable (quantileScan L) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    simp only [show quantileScan (a :: L) = fun u =>
      if u < a.2 then a.1 else quantileScan L (u-a.2) by funext; rw [quantileScan]]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (ih.comp (measurable_id.sub measurable_const))

private lemma qmeas {n : ℕ} (r : Fin n → Item) : Measurable (densityQuantile r) :=
  scan_meas (ordered r)

private lemma uconst (a : ℝ) : uavg (fun _ => a) = a := by
  simp [uavg]

private lemma ucongr {f g : ℝ → ℝ} (h : ∀ u ∈ Set.Ico (0:ℝ) 1, f u = g u) :
    uavg f = uavg g := by
  unfold uavg
  rw [← setIntegral_congr_set Ico_ae_eq_Icc (f := f), ← setIntegral_congr_set Ico_ae_eq_Icc (f := g)]
  exact setIntegral_congr_fun measurableSet_Ico h

private def reverseCoins (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun := fun c i => !(c i)
  invFun := fun c i => !(c i)
  left_inv := by intro c; funext i; simp
  right_inv := by intro c; funext i; simp

private noncomputable def S {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :=
  fun i => (gogPair (V i) (c i)).1

private noncomputable def R {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :=
  fun i => (gogPair (V i) (c i)).2

private lemma swapS {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :
    S V (reverseCoins n c) = R V c := by
  funext i; simp [S, R, reverseCoins, gogPair]; cases c i <;> rfl

private lemma swapR {n : ℕ} (V : Fin n → Fin 2 → Item) (c : Fin n → Bool) :
    R V (reverseCoins n c) = S V c := by
  funext i; simp [S, R, reverseCoins, gogPair]; cases c i <;> rfl

private lemma validPair {n : ℕ} {V : Fin n → Fin 2 → Item} (hV : FilledDistinct V)
    (c : Fin n → Bool) (i : Fin n) :
    ItemValid .divisible (S V c i) ∧ ItemValid .divisible (R V c i) := by
  unfold S R gogPair
  cases c i <;> simp [hV.1]

private lemma distinctPair {n : ℕ} {V : Fin n → Fin 2 → Item} (hV : FilledDistinct V)
    (c : Fin n → Bool) {u v : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1) :
    densityQuantile (S V c) u ≠ densityQuantile (R V c) v := by
  have hr : 1 ≤ ∑ i, (R V c i).2 := by rw [← swapS]; exact hV.2.2 _
  obtain ⟨i, hi⟩ := quant_mem (S V c) (hV.2.2 c) hu
  obtain ⟨j, hj⟩ := quant_mem (R V c) hr hv
  rw [hi, hj]
  intro h
  let a : Fin 2 := if c i then 1 else 0
  let b : Fin 2 := if c j then 0 else 1
  have eq : (V i a).1 = (V j b).1 := by
    unfold a b
    unfold S R gogPair at h
    split_ifs at h ⊢ <;> exact h
  have he : (i,a) = (j,b) := hV.2.1 eq
  have hij := congrArg Prod.fst he
  change i = j at hij
  subst j
  have h' := congrArg Prod.snd he
  change a = b at h'
  unfold a b at h'
  cases hc : c i <;> simp [hc] at h'

private noncomputable def eventAvg {n : ℕ} (E : ℝ → ℝ → ℝ) (s r : Fin n → Item) : ℝ :=
  uavg fun u => uavg fun v => E (densityQuantile s u) (densityQuantile r v)

private lemma joint {n : ℕ} (V : Fin n → Fin 2 → Item) (hV : FilledDistinct V)
    (E J : ℝ → ℝ → ℝ) (hE : Measurable (Function.uncurry E))
    (hb : ∀ x y, ‖E x y‖ ≤ 1) (he : ∀ x y, x ≠ y → E x y + E y x = J x y) :
    2 * quantileExp V (fun _ _ x y => E x y) = quantileExp V (fun _ _ x y => J x y) := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  have pair (c : Fin n → Bool) :
      eventAvg E (S V c) (R V c) + eventAvg E (R V c) (S V c) =
      eventAvg J (S V c) (R V c) := by
    let f := fun u v => E (densityQuantile (S V c) u) (densityQuantile (R V c) v)
    let g := fun u v => E (densityQuantile (R V c) v) (densityQuantile (S V c) u)
    have hf : Integrable (Function.uncurry f) (μ.prod μ) := by
      apply Integrable.of_bound (C := 1)
      · exact (hE.comp (((qmeas _).comp measurable_fst).prodMk ((qmeas _).comp measurable_snd))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun _ => hb _ _
    have hg : Integrable (Function.uncurry g) (μ.prod μ) := by
      apply Integrable.of_bound (C := 1)
      · exact (hE.comp (((qmeas _).comp measurable_snd).prodMk ((qmeas _).comp measurable_fst))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun _ => hb _ _
    change (∫ u, ∫ v, f u v ∂μ ∂μ) + (∫ v, ∫ u, g u v ∂μ ∂μ) = _
    rw [← integral_integral_swap hg]
    have hf' : Integrable (fun u => ∫ v, f u v ∂μ) μ := hf.integral_prod_left
    have hg' : Integrable (fun u => ∫ v, g u v ∂μ) μ := hg.integral_prod_left
    rw [← integral_add hf' hg']
    apply ucongr
    intro u hu
    have hf'' : Integrable (f u) μ := by
      apply Integrable.of_bound (C := 1)
      · exact (hE.comp (measurable_const.prodMk (qmeas _))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun _ => hb _ _
    have hg'' : Integrable (g u) μ := by
      apply Integrable.of_bound (C := 1)
      · exact (hE.comp ((qmeas _).prodMk measurable_const)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun _ => hb _ _
    rw [← integral_add hf'' hg'']
    exact ucongr fun v hv => he _ _ (distinctPair hV c hu hv)
  let A := fun c => eventAvg E (S V c) (R V c)
  change 2 * avgR A = avgR (fun c => eventAvg J (S V c) (R V c))
  unfold avgR
  have hs : (∑ c, A c) = ∑ c, A (reverseCoins n c) :=
    (Equiv.sum_comp (reverseCoins n) A).symm
  rw [mul_left_comm, two_mul, hs] -- combine the paired orientation terms
  congr 1
  conv_lhs => lhs; rw [← hs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold A
  rw [swapS, swapR]
  exact pair c

private lemma collapse {n : ℕ} (V : Fin n → Fin 2 → Item) (hV : FilledDistinct V)
    (f : (Fin n → Item) → ℝ → ℝ) (E : ℝ → ℝ → ℝ)
    (h : ∀ r : Fin n → Item, (∀ i, ItemValid .divisible (r i)) →
      ∀ x : ℝ, 0 ≤ x → f r x = uavg (fun v => E x (densityQuantile r v))) :
    quantileExp V (fun _ r x _ => f r x) = quantileExp V (fun _ _ x y => E x y) := by
  unfold quantileExp avgR
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply ucongr
  intro u hu
  obtain ⟨i, hi⟩ := quant_mem (S V c) (hV.2.2 c) hu
  rw [uconst]
  exact h (R V c) (fun j => (validPair hV c j).2) _ (hi.symm ▸ (validPair hV c i).1.1)

theorem solution {n : ℕ} (V : Fin n → Fin 2 → Item)
    (hV : FilledDistinct V) (t : ℝ) (ht : 0 ≤ t) :
    2 * quantileExp V (fun _ r τs _ => if τs < t then 1 - knapTail r τs else 0) =
      quantileExp V (fun _ _ τs τr => if τs < t ∧ τr < t then 1 else 0) := by
  let E := fun x y : ℝ => if x < t ∧ y ≤ x then (1:ℝ) else 0
  rw [collapse V hV (fun r x => if x < t then 1 - knapTail r x else 0) E (by
    intro r hr x hx
    by_cases h : x < t
    · rw [if_pos h, tail r hr x hx]
      have hi : IntegrableOn (fun u => if x < densityQuantile r u then (1:ℝ) else 0)
          (Set.Icc (0:ℝ) 1) := by
        refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun u => ?_)
        · exact (Measurable.ite (measurableSet_lt measurable_const (qmeas r))
            measurable_const measurable_const).aestronglyMeasurable
        · split <;> norm_num
      conv_lhs => lhs; rw [← uconst 1]
      unfold uavg
      rw [← integral_sub (integrable_const _) hi]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        dsimp only [E]
        split_ifs <;> grind
    · simp [E, h, uconst])]
  apply joint V hV E (fun x y => if x < t ∧ y < t then 1 else 0)
  · exact Measurable.ite ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_fst)) measurable_const measurable_const
  · intro x y; unfold E; split <;> norm_num
  · intro x y h
    unfold E
    split_ifs <;> grind
