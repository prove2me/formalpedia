-- Prove2me | solution 1 for LefebvreVariations.gw_extinction_iff_mean_le_one
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T16:26:08.165703+00:00
-- url     : https://prove2.me/submissions/ffbb2c6e-003a-4fe4-9b5b-abf0837410fc

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

section GWHelpers

private noncomputable def pgfENN (p : PMF ℕ) (s : ENNReal) : ENNReal :=
  ∑' k : ℕ, p k * s ^ k

private noncomputable def pgfReal (p : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (p k).toReal * s ^ k

private lemma pmf_ne_top (p : PMF ℕ) (k : ℕ) : p k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum k).trans p.tsum_coe.le)

private lemma pmf_summable (p : PMF ℕ) : Summable (fun k : ℕ => (p k).toReal) :=
  ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)

private lemma pmf_tsum_toReal (p : PMF ℕ) : ∑' k : ℕ, (p k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (pmf_ne_top p), p.tsum_coe, ENNReal.toReal_one]

private lemma pgfReal_summable (p : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable (fun k : ℕ => (p k).toReal * s ^ k) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0 _))
    (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs0 hs1))
    (pmf_summable p)

private lemma pgfENN_ofReal (p : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    pgfENN p (ENNReal.ofReal s) = ENNReal.ofReal (pgfReal p s) := by
  rw [pgfENN, pgfReal, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0 k)) (pgfReal_summable p hs0 hs1)]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (pmf_ne_top p k),
    ENNReal.ofReal_pow hs0]

private lemma pgfReal_mapsTo (p : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ pgfReal p s ∧ pgfReal p s ≤ 1 := by
  constructor
  · exact tsum_nonneg fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0 k)
  · calc pgfReal p s ≤ ∑' k : ℕ, (p k).toReal :=
          (pgfReal_summable p hs0 hs1).tsum_le_tsum
            (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs0 hs1))
            (pmf_summable p)
      _ = 1 := pmf_tsum_toReal p

private lemma pgfReal_mono (p : PMF ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    pgfReal p s ≤ pgfReal p t :=
  (pgfReal_summable p hs0 (hst.trans ht1)).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hst k) ENNReal.toReal_nonneg)
    (pgfReal_summable p (hs0.trans hst) ht1)

private lemma pgfReal_continuousOn (p : PMF ℕ) : ContinuousOn (pgfReal p) (Set.Icc 0 1) := by
  refine continuousOn_tsum (u := fun k : ℕ => (p k).toReal) (fun k => by fun_prop) (pmf_summable p) ?_
  intro k x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx.1 k))]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hx.1 hx.2)

private lemma pgfReal_iter_mem (p : PMF ℕ) (n : ℕ) :
    0 ≤ (pgfReal p)^[n] 0 ∧ (pgfReal p)^[n] 0 ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact pgfReal_mapsTo p ih.1 ih.2

private lemma pgfENN_iter_zero_eq_ofReal (p : PMF ℕ) (n : ℕ) :
    (pgfENN p)^[n] 0 = ENNReal.ofReal ((pgfReal p)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hmem := pgfReal_iter_mem p n
    exact pgfENN_ofReal p hmem.1 hmem.2

private lemma pgfENN_iter_zero_toReal (p : PMF ℕ) (n : ℕ) :
    ((pgfENN p)^[n] 0).toReal = (pgfReal p)^[n] 0 := by
  rw [pgfENN_iter_zero_eq_ofReal, ENNReal.toReal_ofReal (pgfReal_iter_mem p n).1]

@[instance_reducible]
private def mOf {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (ni : ℕ × ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (ξ ni.1 ni.2) inferInstance

@[instance_reducible]
private def mGen {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ ni ∈ {ni : ℕ × ℕ | ni.1 < n}, mOf ξ ni

@[instance_reducible]
private def mRow {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (n m : ℕ) : MeasurableSpace Ω :=
  ⨆ ni ∈ {ni : ℕ × ℕ | ni.1 = n ∧ ni.2 < m}, mOf ξ ni

@[instance_reducible]
private def mRowAll {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ ni ∈ {ni : ℕ × ℕ | ni.1 = n}, mOf ξ ni

private lemma mOf_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i)) (ni : ℕ × ℕ) :
    mOf ξ ni ≤ mΩ :=
  (hξ_meas ni.1 ni.2).comap_le

private lemma mRow_le_ambient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i)) (n m : ℕ) :
    mRow ξ n m ≤ mΩ :=
  iSup₂_le fun p _ => mOf_le hξ_meas p

private lemma mGen_le_ambient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ξ : ℕ → ℕ → Ω → ℕ} (hξ_meas : ∀ n i, Measurable (ξ n i)) (n : ℕ) :
    mGen ξ n ≤ mΩ :=
  iSup₂_le fun p _ => mOf_le hξ_meas p

private lemma mset_mem {Ω : Type*} {ξ : ℕ → ℕ → Ω → ℕ}
    {S : Set (ℕ × ℕ)} {ni : ℕ × ℕ} (hni : ni ∈ S) (A : Set ℕ) :
    MeasurableSet[⨆ p ∈ S, mOf ξ p] (ξ ni.1 ni.2 ⁻¹' A) :=
  (le_biSup (fun p => mOf ξ p) hni) _ ⟨A, MeasurableSpace.measurableSet_top, rfl⟩

private lemma mset_sum {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ) (n m a : ℕ) :
    MeasurableSet[mRow ξ n m] {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} := by
  induction m generalizing a with
  | zero =>
    by_cases ha : 0 = a
    · subst ha; simp
    · have h0 : {ω : Ω | (∑ i ∈ Finset.range 0, ξ n i ω) = a} = ∅ := by ext ω; simp [ha]
      rw [h0]; exact @MeasurableSet.empty _ (mRow ξ n 0)
  | succ m ih =>
    have hset : {ω : Ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = a} =
        ⋃ b : ℕ, ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = b} ∩ {ω | b + ξ n m ω = a}) := by
      ext ω; simp [Finset.sum_range_succ]
    rw [hset]
    refine @MeasurableSet.iUnion _ _ (mRow ξ n (m + 1)) _ _ fun b => ?_
    have hle : mRow ξ n m ≤ mRow ξ n (m + 1) :=
      biSup_mono fun p hp => ⟨hp.1, Nat.lt_succ_of_lt hp.2⟩
    have hmem : (n, m) ∈ {ni : ℕ × ℕ | ni.1 = n ∧ ni.2 < m + 1} := ⟨rfl, Nat.lt_succ_self m⟩
    exact @MeasurableSet.inter _ (mRow ξ n (m + 1)) _ _ (hle _ (ih b))
      (mset_mem (S := {ni : ℕ × ℕ | ni.1 = n ∧ ni.2 < m + 1}) hmem {c : ℕ | b + c = a})

private lemma mset_Z {Ω : Type*} (ξ : ℕ → ℕ → Ω → ℕ)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) (n k : ℕ) :
    MeasurableSet[mGen ξ n] {ω | Z n ω = k} := by
  induction n generalizing k with
  | zero =>
    by_cases hk : 1 = k
    · subst hk
      have h1 : {ω : Ω | Z 0 ω = 1} = Set.univ := by ext ω; simp [hZ0]
      rw [h1]; exact @MeasurableSet.univ _ (mGen ξ 0)
    · have h0 : {ω : Ω | Z 0 ω = k} = ∅ := by ext ω; simp [hZ0, hk]
      rw [h0]; exact @MeasurableSet.empty _ (mGen ξ 0)
  | succ n ih =>
    have hset : {ω : Ω | Z (n + 1) ω = k} =
        ⋃ m : ℕ, ({ω | Z n ω = m} ∩ {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k}) := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, hZ]
      exact ⟨fun h => ⟨Z n ω, rfl, h⟩, fun ⟨m, hm, hk⟩ => by
        change Z n ω = m at hm
        change (∑ i ∈ Finset.range m, ξ n i ω) = k at hk
        show (∑ i ∈ Finset.range (Z n ω), ξ n i ω) = k
        rw [hm]; exact hk⟩
    rw [hset]
    refine @MeasurableSet.iUnion _ _ (mGen ξ (n + 1)) _ _ fun m => ?_
    have hle1 : mGen ξ n ≤ mGen ξ (n + 1) := biSup_mono fun p hp => Nat.lt_succ_of_lt hp
    have hle2 : mRow ξ n m ≤ mGen ξ (n + 1) :=
      biSup_mono fun p hp => hp.1 ▸ Nat.lt_succ_self n
    exact @MeasurableSet.inter _ (mGen ξ (n + 1)) _ _ (hle1 _ (ih m)) (hle2 _ (mset_sum ξ n m k))

private lemma sum_pgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k) (n m : ℕ) (s : ENNReal) :
    ∑' k : ℕ, P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k} * s ^ k = (pgfENN p s) ^ m := by
  have hind : iIndep (mOf ξ) P := (iIndepFun_iff_iIndep (fun _ => inferInstance) _ P).mp hξ_indep
  induction m with
  | zero =>
    rw [pow_zero, tsum_eq_single 0]
    · simp [measure_univ]
    · intro k hk
      have h0 : {ω : Ω | (∑ i ∈ Finset.range 0, ξ n i ω) = k} = ∅ := by ext ω; simp [Ne.symm hk]
      rw [h0]; simp
  | succ m ih =>
    have hpart : ∀ k : ℕ, P {ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = k} =
        ∑' a : ℕ, P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) := by
      intro k
      have hset : {ω : Ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = k} =
          ⋃ a : ℕ, ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) := by
        ext ω; simp [Finset.sum_range_succ]
      rw [hset]
      refine measure_iUnion
        (fun a b hab => Set.disjoint_left.mpr fun ω h1 h2 => hab (h1.1.symm.trans h2.1))
        fun a => MeasurableSet.inter (mRow_le_ambient hξ_meas n m _ (mset_sum ξ n m a))
          (hξ_meas n m (t := {c : ℕ | a + c = k}) MeasurableSpace.measurableSet_top)
    have hind_step : Indep (mRow ξ n m) (⨆ ni ∈ ({(n, m)} : Set (ℕ × ℕ)), mOf ξ ni) P :=
      indep_iSup_of_disjoint (mOf_le hξ_meas) hind
        (Set.disjoint_singleton_right.mpr fun h => lt_irrefl m h.2)
    have hmul_inter : ∀ a b : ℕ, P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | ξ n m ω = b}) =
        P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} * p b := fun a b => by
      have h1 := (Indep_iff _ _ P).mp hind_step _ _ (mset_sum ξ n m a)
        (mset_mem (Set.mem_singleton (n, m)) {b})
      change P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ ξ n m ⁻¹' {b}) = _
      rw [h1, hξ_law n m b]
    calc ∑' k : ℕ, P {ω | (∑ i ∈ Finset.range (m + 1), ξ n i ω) = k} * s ^ k
        = ∑' k : ℕ, ∑' a : ℕ,
            P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) * s ^ k := by
          simp_rw [hpart, ENNReal.tsum_mul_right]
      _ = ∑' a : ℕ, ∑' k : ℕ,
            P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) * s ^ k :=
          ENNReal.tsum_comm
      _ = ∑' a : ℕ, ∑' b : ℕ,
            P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | ξ n m ω = b}) * s ^ (a + b) := by
          refine tsum_congr fun a => ?_
          have hts := Function.Injective.tsum_eq
            (f := fun k => P ({ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} ∩ {ω | a + ξ n m ω = k}) * s ^ k)
            (g := fun b : ℕ => a + b) (fun _ _ h => Nat.add_left_cancel h) fun k hk => by
              by_contra hnot
              have hempty : {ω : Ω | a + ξ n m ω = k} = ∅ := by
                ext ω
                simp only [Set.mem_empty_iff_false, iff_false]
                intro heq
                exact hnot ⟨ξ n m ω, heq⟩
              exact hk (by simp [hempty])
          rw [← hts]
          refine tsum_congr fun b => ?_
          congr 2; ext ω; simp
      _ = ∑' a : ℕ, ∑' b : ℕ, (P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} * s ^ a) * (p b * s ^ b) := by
          refine tsum_congr fun a => tsum_congr fun b => ?_
          rw [hmul_inter a b, pow_add]; ring
      _ = (∑' a : ℕ, P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = a} * s ^ a) * pgfENN p s := by
          simp_rw [ENNReal.tsum_mul_left, pgfENN, ENNReal.tsum_mul_right]
      _ = (pgfENN p s) ^ (m + 1) := by rw [ih, pow_succ]

private lemma Z_pgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω)
    (n : ℕ) (s : ENNReal) :
    ∑' m : ℕ, P {ω | Z n ω = m} * s ^ m = (pgfENN p)^[n] s := by
  have hind : iIndep (mOf ξ) P := (iIndepFun_iff_iIndep (fun _ => inferInstance) _ P).mp hξ_indep
  induction n generalizing s with
  | zero =>
    rw [Function.iterate_zero_apply, tsum_eq_single 1]
    · have h1 : {ω : Ω | Z 0 ω = 1} = Set.univ := by ext ω; simp [hZ0]
      simp [h1, measure_univ]
    · intro m hm
      have h0 : {ω : Ω | Z 0 ω = m} = ∅ := by ext ω; simp [hZ0, Ne.symm hm]
      simp [h0]
  | succ n ih =>
    have hpart : ∀ k : ℕ,
        P {ω | Z (n + 1) ω = k} =
        ∑' m : ℕ, P ({ω | Z n ω = m} ∩ {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k}) := by
      intro k
      have hset : {ω : Ω | Z (n + 1) ω = k} =
          ⋃ m : ℕ, ({ω | Z n ω = m} ∩ {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k}) := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff, hZ]
        exact ⟨fun h => ⟨Z n ω, rfl, h⟩, fun ⟨m, hm, hk⟩ => by
          change Z n ω = m at hm
          change (∑ i ∈ Finset.range m, ξ n i ω) = k at hk
          show (∑ i ∈ Finset.range (Z n ω), ξ n i ω) = k
          rw [hm]; exact hk⟩
      rw [hset]
      refine measure_iUnion
        (fun m₁ m₂ hm => Set.disjoint_left.mpr fun ω h1 h2 => hm (h1.1.symm.trans h2.1))
        fun m => MeasurableSet.inter (mGen_le_ambient hξ_meas n _ (mset_Z ξ Z hZ0 hZ n m))
          (mRow_le_ambient hξ_meas n m _ (mset_sum ξ n m k))
    have hind_gen : Indep (mGen ξ n) (mRowAll ξ n) P :=
      indep_iSup_of_disjoint (mOf_le hξ_meas) hind
        (Set.disjoint_left.mpr fun q hq1 hq2 => by exact lt_irrefl n (hq2 ▸ hq1))
    have hmul_gen : ∀ m k : ℕ,
        P ({ω | Z n ω = m} ∩ {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k}) =
        P {ω | Z n ω = m} * P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k} := by
      intro m k
      have hle : mRow ξ n m ≤ mRowAll ξ n := biSup_mono fun q hq => hq.1
      exact (Indep_iff _ _ P).mp hind_gen _ _
        (mset_Z ξ Z hZ0 hZ n m)
        (hle _ (mset_sum ξ n m k))
    calc ∑' k : ℕ, P {ω | Z (n + 1) ω = k} * s ^ k
        = ∑' k : ℕ, (∑' m : ℕ, P {ω | Z n ω = m} * P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k}) * s ^ k := by
          simp_rw [hpart, hmul_gen]
      _ = ∑' k : ℕ, ∑' m : ℕ, P {ω | Z n ω = m} * (P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k} * s ^ k) := by
          refine tsum_congr fun k => ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun m => mul_assoc _ _ _
      _ = ∑' m : ℕ, ∑' k : ℕ, P {ω | Z n ω = m} * (P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k} * s ^ k) :=
          ENNReal.tsum_comm
      _ = ∑' m : ℕ, P {ω | Z n ω = m} * (∑' k : ℕ, P {ω | (∑ i ∈ Finset.range m, ξ n i ω) = k} * s ^ k) := by
          simp_rw [ENNReal.tsum_mul_left]
      _ = ∑' m : ℕ, P {ω | Z n ω = m} * (pgfENN p s) ^ m := by
          simp_rw [sum_pgf P p ξ hξ_meas hξ_indep hξ_law n _ s]
      _ = (pgfENN p)^[n] (pgfENN p s) := ih (pgfENN p s)
      _ = (pgfENN p)^[n + 1] s := by rw [Function.iterate_succ_apply]

private lemma gw_extinction_isLeast
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ)
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    IsLeast {s : ℝ | s ∈ Set.Icc 0 1 ∧ pgfReal p s = s}
      (P.real {ω | ∃ n, Z n ω = 0}) := by
  have hZ_zero_step : ∀ n ω, Z n ω = 0 → Z (n + 1) ω = 0 := fun n ω h0 => by
    rw [hZ, h0]; simp
  have hE_mono : Monotone (fun n : ℕ => {ω : Ω | Z n ω = 0}) :=
    monotone_nat_of_le_succ fun n ω h0 => hZ_zero_step n ω h0
  have hZ_prob0 : ∀ n : ℕ, P {ω | Z n ω = 0} = (pgfENN p)^[n] 0 := fun n => by
    have h := Z_pgf P p ξ hξ_meas hξ_indep hξ_law Z hZ0 hZ n 0
    rw [tsum_eq_single 0] at h
    · simpa using h
    · intro m hm
      rw [zero_pow hm, mul_zero]
  have hUnion : (⋃ n : ℕ, {ω : Ω | Z n ω = 0}) = {ω : Ω | ∃ n, Z n ω = 0} := by
    ext ω; simp
  have htend_enn : Filter.Tendsto (fun n : ℕ => P {ω | Z n ω = 0}) Filter.atTop
      (nhds (P {ω | ∃ n, Z n ω = 0})) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop hE_mono
  have htend_real : Filter.Tendsto (fun n : ℕ => (pgfReal p)^[n] 0) Filter.atTop
      (nhds (P.real {ω | ∃ n, Z n ω = 0})) := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend_enn
    refine ht.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [hZ_prob0 n, pgfENN_iter_zero_toReal]
  set q : ℝ := P.real {ω | ∃ n, Z n ω = 0}
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    rw [Measure.real_def]
    calc (P {ω | ∃ n, Z n ω = 0}).toReal ≤ (P Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
  have hq_fix : pgfReal p q = q := by
    have ht1 : Filter.Tendsto (fun n : ℕ => pgfReal p ((pgfReal p)^[n] 0)) Filter.atTop (nhds (pgfReal p q)) :=
      ((pgfReal_continuousOn p q ⟨hq0, hq1⟩).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_real
          (Filter.Eventually.of_forall fun n => pgfReal_iter_mem p n))
    have ht2 : Filter.Tendsto (fun n : ℕ => pgfReal p ((pgfReal p)^[n] 0)) Filter.atTop (nhds q) := by
      have := htend_real.comp (Filter.tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [Function.iterate_succ_apply']
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨⟨⟨hq0, hq1⟩, hq_fix⟩, ?_⟩
  intro s ⟨⟨hs0, hs1⟩, hs_fix⟩
  have hle_iter : ∀ n : ℕ, (pgfReal p)^[n] 0 ≤ s := fun n => by
    induction n with
    | zero => simpa using hs0
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← hs_fix]
      exact pgfReal_mono p (pgfReal_iter_mem p n).1 ih hs1
  exact le_of_tendsto htend_real (Filter.Eventually.of_forall hle_iter)

private noncomputable def pgfSlope (p : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (p k).toReal * (∑ j ∈ Finset.range k, s ^ j)

private lemma mean_summable (p : PMF ℕ) (hm : ∑' k : ℕ, (k : ENNReal) * p k ≠ ⊤) :
    Summable (fun k : ℕ => (k : ℝ) * (p k).toReal) :=
  (ENNReal.summable_toReal hm).congr fun k => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

private lemma mean_toReal_eq (p : PMF ℕ) :
    (∑' k : ℕ, (k : ENNReal) * p k).toReal = ∑' k : ℕ, (k : ℝ) * (p k).toReal := by
  rw [ENNReal.tsum_toReal_eq fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (pmf_ne_top p k)]
  exact tsum_congr fun k => by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

private lemma geom_sum_le_card {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, s ^ j ≤ (k : ℝ) := by
  calc ∑ j ∈ Finset.range k, s ^ j ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => pow_le_one₀ hs0 hs1
    _ = (k : ℝ) := by simp

private lemma geom_sum_lt_card {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range k, s ^ j < (k : ℝ) := by
  calc ∑ j ∈ Finset.range k, s ^ j < ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_lt_sum (fun _ _ => pow_le_one₀ hs0 hs1.le)
          ⟨1, Finset.mem_range.mpr (by omega), by simpa using hs1⟩
    _ = (k : ℝ) := by simp

private lemma pgfSlope_summable (p : PMF ℕ) (hm : ∑' k : ℕ, (k : ENNReal) * p k ≠ ⊤)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable (fun k : ℕ => (p k).toReal * (∑ j ∈ Finset.range k, s ^ j)) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg hs0 _))
    (fun k => by
      calc (p k).toReal * (∑ j ∈ Finset.range k, s ^ j) ≤ (p k).toReal * (k : ℝ) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_card hs0 hs1 k) ENNReal.toReal_nonneg
        _ = (k : ℝ) * (p k).toReal := mul_comm _ _)
    (mean_summable p hm)

private lemma pgfSlope_continuousOn (p : PMF ℕ) (hm : ∑' k : ℕ, (k : ENNReal) * p k ≠ ⊤) :
    ContinuousOn (pgfSlope p) (Set.Icc 0 1) := by
  refine continuousOn_tsum (u := fun k : ℕ => (k : ℝ) * (p k).toReal)
    (fun k => by fun_prop) (mean_summable p hm) ?_
  intro k x hx
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg hx.1 _))]
  calc (p k).toReal * (∑ j ∈ Finset.range k, x ^ j) ≤ (p k).toReal * (k : ℝ) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_card hx.1 hx.2 k) ENNReal.toReal_nonneg
    _ = (k : ℝ) * (p k).toReal := mul_comm _ _

private lemma pgfSlope_one (p : PMF ℕ) : pgfSlope p 1 = ∑' k : ℕ, (k : ℝ) * (p k).toReal :=
  tsum_congr fun k => by simp [mul_comm]

private lemma one_sub_pgfReal_eq (p : PMF ℕ) (hm : ∑' k : ℕ, (k : ENNReal) * p k ≠ ⊤)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 1 - pgfReal p s = (1 - s) * pgfSlope p s := by
  have h1 : 1 - pgfReal p s = ∑' k : ℕ, ((p k).toReal - (p k).toReal * s ^ k) := by
    rw [(pmf_summable p).tsum_sub (pgfReal_summable p hs0 hs1), pmf_tsum_toReal p, pgfReal]
  have h2 : (1 - s) * pgfSlope p s =
      ∑' k : ℕ, (1 - s) * ((p k).toReal * ∑ j ∈ Finset.range k, s ^ j) := by
    rw [pgfSlope, ← (pgfSlope_summable p hm hs0 hs1).tsum_mul_left (1 - s)]
  rw [h1, h2]
  refine tsum_congr fun k => ?_
  have hgs := geom_sum_mul s k
  linear_combination (p k).toReal * hgs

end GWHelpers

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (hp1 : p 1 < 1) (hm : ∑' k : ℕ, (k : ENNReal) * p k ≠ ⊤)
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    P.real {ω | ∃ n, Z n ω = 0} = 1 ↔ ∑' k : ℕ, (k : ENNReal) * p k ≤ 1 := by
  have hleast := gw_extinction_isLeast P p ξ hξ_meas hξ_indep hξ_law Z hZ0 hZ
  set q := P.real {ω | ∃ n, Z n ω = 0}
  set M := ∑' k : ℕ, (k : ENNReal) * p k
  set μ := ∑' k : ℕ, (k : ℝ) * (p k).toReal
  have hM_toReal : M.toReal = μ := mean_toReal_eq p
  have hM_le_iff : M ≤ 1 ↔ μ ≤ 1 := by
    rw [← hM_toReal, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal hm ENNReal.one_ne_top).symm
  rw [hM_le_iff]
  constructor
  · intro hq1
    by_contra hgt
    push Not at hgt
    have hg1 : 1 < pgfSlope p 1 := by rw [pgfSlope_one]; exact hgt
    have hev : ∀ᶠ s in nhds (1 : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → 1 < pgfSlope p s :=
      eventually_nhdsWithin_iff.mp ((pgfSlope_continuousOn p hm 1 ⟨by norm_num, le_rfl⟩).eventually (lt_mem_nhds hg1))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let s₁ : ℝ := max (1 / 2) (1 - δ / 2)
    have hs₁_lt1 : s₁ < 1 := max_lt (by norm_num) (by linarith)
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs₁_ball : s₁ ∈ Metric.ball (1 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : 1 - δ / 2 ≤ s₁ := le_max_right _ _
      linarith
    have hgs₁ : 1 < pgfSlope p s₁ := hball s₁ hs₁_ball ⟨hs₁_pos.le, hs₁_lt1.le⟩
    have hfs₁ : pgfReal p s₁ < s₁ := by
      have heq := one_sub_pgfReal_eq p hm hs₁_pos.le hs₁_lt1.le
      nlinarith
    let hfun : ℝ → ℝ := fun s => pgfReal p s - s
    have hh_cont : ContinuousOn hfun (Set.Icc 0 s₁) :=
      ((pgfReal_continuousOn p).mono (Set.Icc_subset_Icc_right hs₁_lt1.le)).sub continuousOn_id
    have hh0 : 0 ≤ hfun 0 := by dsimp [hfun]; linarith [(pgfReal_mapsTo p le_rfl zero_le_one).1]
    have hhs₁ : hfun s₁ < 0 := by dsimp [hfun]; linarith
    obtain ⟨s₀, ⟨hs₀0, hs₀_le⟩, hs₀_eq⟩ := intermediate_value_Icc' hs₁_pos.le hh_cont ⟨hhs₁.le, hh0⟩
    have hq_le : q ≤ s₀ := hleast.2 ⟨⟨hs₀0, hs₀_le.trans hs₁_lt1.le⟩, by dsimp [hfun] at hs₀_eq; linarith⟩
    linarith
  · intro hμ
    have hmem := hleast.1
    rcases eq_or_lt_of_le hmem.1.2 with hq1 | hq_lt1
    · exact hq1
    · exfalso
      have heq := one_sub_pgfReal_eq p hm hmem.1.1 hmem.1.2
      have hslope1 : pgfSlope p q = 1 :=
        mul_left_cancel₀ (sub_ne_zero.mpr hq_lt1.ne') (by linarith [hmem.2])
      by_cases hex : ∃ k : ℕ, 2 ≤ k ∧ 0 < (p k).toReal
      · obtain ⟨k₀, hk₀, hpk₀⟩ := hex
        have hlt : pgfSlope p q < μ :=
          (pgfSlope_summable p hm hmem.1.1 hmem.1.2).tsum_lt_tsum (i := k₀)
            (fun k => by
              calc (p k).toReal * (∑ j ∈ Finset.range k, q ^ j) ≤ (p k).toReal * (k : ℝ) :=
                    mul_le_mul_of_nonneg_left (geom_sum_le_card hmem.1.1 hmem.1.2 k) ENNReal.toReal_nonneg
                _ = (k : ℝ) * (p k).toReal := mul_comm _ _)
            (by
              calc (p k₀).toReal * (∑ j ∈ Finset.range k₀, q ^ j) < (p k₀).toReal * (k₀ : ℝ) :=
                    mul_lt_mul_of_pos_left (geom_sum_lt_card hmem.1.1 hq_lt1 hk₀) hpk₀
                _ = (k₀ : ℝ) * (p k₀).toReal := mul_comm _ _)
            (mean_summable p hm)
        linarith
      · push Not at hex
        have hp_zero : ∀ k : ℕ, 2 ≤ k → (p k).toReal = 0 := fun k hk =>
          le_antisymm (hex k hk) ENNReal.toReal_nonneg
        have hμ_eq : μ = (p 1).toReal := by
          dsimp [μ]
          rw [tsum_eq_single 1]
          · simp
          · intro k hk
            rcases Nat.eq_zero_or_pos k with rfl | _
            · simp
            · rw [hp_zero k (by omega), mul_zero]
        have hp1_lt : (p 1).toReal < 1 := by
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_lt_toReal (pmf_ne_top p 1) ENNReal.one_ne_top).mpr hp1
        have hle : pgfSlope p q ≤ μ :=
          (pgfSlope_summable p hm hmem.1.1 hmem.1.2).tsum_le_tsum
            (fun k => by
              calc (p k).toReal * (∑ j ∈ Finset.range k, q ^ j) ≤ (p k).toReal * (k : ℝ) :=
                    mul_le_mul_of_nonneg_left (geom_sum_le_card hmem.1.1 hmem.1.2 k) ENNReal.toReal_nonneg
                _ = (k : ℝ) * (p k).toReal := mul_comm _ _)
            (mean_summable p hm)
        linarith
