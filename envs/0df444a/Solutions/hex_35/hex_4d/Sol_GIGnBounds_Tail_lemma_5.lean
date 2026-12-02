-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:44:31.150671+00:00
-- url     : https://prove2.me/submissions/b6465fec-f823-4cc1-9240-3e0b324e33ed

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting
import Theorems.hex_03.hex_16.Thm_GIGnBounds_Tail_renewal_measure_identity
import Theorems.hex_4d.hex_4f.Thm_GIGnBounds_Tail_lemma_26
import Theorems.hex_ec.hex_40.Thm_GIGnBounds_Tail_corollary_13

open MeasureTheory ProbabilityTheory Real

namespace GIGnBounds.Tail
namespace L5Aux

lemma exp_neg_le (y : ℝ) (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 := by
  have h1 : 1 + y ≤ exp y := by linarith [add_one_le_exp y]
  have hpos : 0 < 1 + y := by linarith
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (1 + y)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - y + y ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith [mul_nonneg hy (sq_nonneg y)]

lemma exp_le_quad (x : ℝ) : exp x ≤ 1 + x + x ^ 2 * exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total 1 x with h1 | h1
    · have : exp x ≤ x ^ 2 * exp x := le_mul_of_one_le_left (exp_pos x).le (by nlinarith)
      linarith
    · have h := add_one_le_exp (-x)
      have h2 : exp x * (1 - x) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h (exp_pos x).le
        rw [← exp_add] at this; simp at this; linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 1 + x), exp_pos x]
  · rw [abs_of_nonpos hx]
    have h := exp_neg_le (-x) (by linarith)
    rw [neg_neg] at h
    have : x ^ 2 ≤ x ^ 2 * exp (-x) :=
      le_mul_of_one_le_right (sq_nonneg x) (one_le_exp (by linarith))
    nlinarith

lemma e_mul_le_exp (x : ℝ) : exp 1 * x ≤ exp x := by
  have h := add_one_le_exp (x - 1)
  have : exp x = exp 1 * exp (x - 1) := by rw [← exp_add]; ring_nf
  rw [this]
  nlinarith [exp_pos 1]

/-- the key termwise estimate for the layer-cake sum -/
lemma term_bound (ε a : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (ha : 0 ≤ a) (ha' : a ≤ ε / 4) (j : ℕ) :
    (2 * j + 1 + a * (j : ℝ) ^ 2) * exp (a * (j + 1)) * (1 - ε) ^ j ≤
      16 / ε * exp (-(ε / 2)) ^ j := by
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : 2 * (j : ℝ) ≤ 2 / (exp 1 * δ) * exp (δ * j) := by
    have := e_mul_le_exp (δ * j)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [exp_pos 1]
  have e2 : a * (j : ℝ) ^ 2 ≤ 4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by
    have h := e_mul_le_exp (δ * j / 2)
    have h' : (exp 1 * (δ * j / 2)) ^ 2 ≤ exp (δ * j / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [← exp_nat_mul] at h'
    have : (2 : ℕ) * (δ * j / 2) = δ * j := by push_cast; ring
    rw [this] at h'
    have hj2 : δ * (j : ℝ) ^ 2 ≤ 4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by
      calc δ * (j : ℝ) ^ 2 = 4 / (exp 1 ^ 2 * δ) * (exp 1 * (δ * j / 2)) ^ 2 := by
            field_simp; ring
        _ ≤ 4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by gcongr
    calc a * (j : ℝ) ^ 2 ≤ δ * (j : ℝ) ^ 2 := by gcongr
      _ ≤ _ := hj2
  have e3 : (1 : ℝ) ≤ exp (δ * j) := one_le_exp (by positivity)
  have hexp1 : (27 : ℝ) / 10 ≤ exp 1 := by
    have := exp_one_gt_d9; linarith
  have e4 : 2 / (exp 1 * δ) + 4 / (exp 1 ^ 2 * δ) + 1 ≤ 2 / δ := by
    have h1 : 2 / (exp 1 * δ) ≤ 2 / (27 / 10 * δ) := by gcongr
    have h2 : 4 / (exp 1 ^ 2 * δ) ≤ 4 / ((27 / 10) ^ 2 * δ) := by gcongr
    have h3 : (1 : ℝ) ≤ 1 / (16 * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have i1 : 2 / (27 / 10 * δ) = 20 / 27 * (1 / δ) := by field_simp; ring
    have i2 : 4 / ((27 / 10) ^ 2 * δ) = 400 / 729 * (1 / δ) := by field_simp; ring
    have i3 : 1 / (16 * δ) = 1 / 16 * (1 / δ) := by field_simp
    have i4 : 2 / δ = 2 * (1 / δ) := by ring
    have hp : 0 < 1 / δ := by positivity
    rw [i1] at h1; rw [i2] at h2; rw [i3] at h3; rw [i4]
    linarith
  have hpoly : 2 * (j : ℝ) + 1 + a * (j : ℝ) ^ 2 ≤ 2 / δ * exp (δ * j) := by
    calc 2 * (j : ℝ) + 1 + a * (j : ℝ) ^ 2 ≤ 2 / (exp 1 * δ) * exp (δ * j) + exp (δ * j) +
          4 / (exp 1 ^ 2 * δ) * exp (δ * j) := by linarith
      _ = (2 / (exp 1 * δ) + 4 / (exp 1 ^ 2 * δ) + 1) * exp (δ * j) := by ring
      _ ≤ 2 / δ * exp (δ * j) := by gcongr
  have hgeo : (1 - ε) ^ j ≤ exp (-ε) ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    linarith [add_one_le_exp (-ε)]
  have hea : exp a ≤ 2 := by
    have : exp a ≤ exp (1 / 2) := exp_le_exp.mpr (by linarith)
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have := exp_one_lt_d9
      have h' : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    linarith
  calc (2 * j + 1 + a * (j : ℝ) ^ 2) * exp (a * (j + 1)) * (1 - ε) ^ j
      ≤ (2 / δ * exp (δ * j)) * (exp a * exp (a * j)) * exp (-ε) ^ j := by
        rw [show a * ((j : ℝ) + 1) = a + a * j by ring, exp_add]
        have hA : 0 ≤ 2 * (j : ℝ) + 1 + a * (j : ℝ) ^ 2 :=
          add_nonneg (by positivity) (mul_nonneg ha (sq_nonneg _))
        apply mul_le_mul (mul_le_mul_of_nonneg_right hpoly (by positivity)) hgeo
          (pow_nonneg (by linarith) j) (by positivity)
    _ ≤ (2 / δ * exp (δ * j)) * (2 * exp (a * j)) * exp (-ε) ^ j := by gcongr
    _ = 16 / ε * exp ((δ + a - ε) * j) := by
        rw [← exp_nat_mul, hδ]
        rw [show (16 : ℝ) / ε = 2 / (ε / 4) * 2 by field_simp; norm_num]
        rw [show ((ε / 4 + a - ε) * j) = ε / 4 * j + a * j + (j : ℝ) * -ε by ring, exp_add, exp_add]
        ring
    _ ≤ 16 / ε * exp (-(ε / 2)) ^ j := by
        rw [← exp_nat_mul]
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        nlinarith [hj0, ha']

lemma diverge (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ N, ∃ j ≥ N, ε ≤ a j) (T t : ℝ) :
    {k : ℕ | T + ∑ j ∈ Finset.range k, a j ≤ t}.Finite := by
  have mono : ∀ k k', k ≤ k' → ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k', a j :=
    fun k k' h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      (fun i _ _ => ha i)
  have key : ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℝ) * ε ≤ ∑ j ∈ Finset.range k, a j := by
    intro M
    induction M with
    | zero => exact ⟨0, fun k _ => by simpa using Finset.sum_nonneg (fun i _ => ha i)⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨j, hj, hεj⟩ := hinf K
      refine ⟨j + 1, fun k hk => ?_⟩
      have h1 := hK j hj
      have h2 := mono (j + 1) k hk
      rw [Finset.sum_range_succ] at h2
      push_cast; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - T) / ε)
  obtain ⟨K, hK⟩ := key M
  apply (Finset.finite_toSet (Finset.range K)).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  have := hK k (not_lt.mp hcon)
  rw [div_lt_iff₀ hε] at hM
  linarith

lemma exists_eps (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsTimeLaw μ) :
    ∃ ε > 0, 0 < μ (Set.Ici ε) := by
  by_contra hc
  push Not at hc
  have hnull : μ {x : ℝ | ¬ x ≤ 0} = 0 := by
    apply measure_mono_null (t := ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    · exact measure_iUnion_null (fun n => le_antisymm (hc _ (by positivity)) bot_le)
  have hae : (fun x : ℝ => x) ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE, ae_iff]; simpa using hnull
  have := integral_nonpos_of_ae hae
  linarith [h.mean_pos]



variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma good_single (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS) :
    ∀ᵐ ω ∂P, 0 < Y none ω ∧ (∀ j, 0 ≤ Y (some j) ω) ∧
      ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, Y (some j) ω := by
  have ha : ∀ᵐ ω ∂P, 0 < Y none ω := by
    rw [ae_iff]
    have : {ω | ¬ 0 < Y none ω} = Y none ⁻¹' Set.Iic 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY none) measurableSet_Iic, h0]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hb : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ Y (some j) ω} = Y (some j) ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    exact hS.nonneg
  obtain ⟨ε, hε, hp⟩ := exists_eps μS hS
  have hq : μS (Set.Iio ε) < 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have hindX : iIndepFun (fun j : ℕ => Y (some j)) P :=
    hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
  have hc : ∀ᵐ ω ∂P, ∀ N, ∃ j ≥ N, ε ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro N
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro M
    have hsub : {ω | ¬ ∃ j ≥ N, ε ≤ Y (some j) ω} ⊆
        ⋂ j ∈ Finset.Ico N (N + M), Y (some j) ⁻¹' Set.Iio ε := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Finset.mem_Ico]
      intro j hj; exact hω j hj.1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hindX.meas_biInter (fun j _ => ⟨Set.Iio ε, measurableSet_Iio, rfl⟩)]
    have : ∀ j, P (Y (some j) ⁻¹' Set.Iio ε) = μS (Set.Iio ε) := by
      intro j
      rw [← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    simp only [this, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  filter_upwards [ha, hb, hc] with ω hω1 hω2 hω3
  refine ⟨hω1, hω2, fun t => ?_⟩
  have hfin := diverge _ hω2 ε hε hω3 0 t
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  by_contra hcon
  have : N + 1 ∈ {k : ℕ | 0 + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    simp only [Set.mem_ofPred_eq, zero_add]; exact not_lt.mp hcon
  have := hN this; omega


lemma measurable_natCard' {Ω : Type*} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount' {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => eqCount (R ω) (fun j => X j ω) t) := by
  unfold eqCount
  apply measurable_natCard' (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const

lemma eqCount_eq_of' (R : ℝ) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (t : ℝ) (K : ℕ)
    (h1 : t < R + ∑ j ∈ Finset.range K, X j) (h2 : ∀ m < K, R + ∑ j ∈ Finset.range m, X j ≤ t) :
    eqCount R X t = K := by
  unfold eqCount
  have : {k : ℕ | R + ∑ j ∈ Finset.range k, X j ≤ t} = Set.Iio K := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro hk; by_contra hc
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (not_lt.mp hc))
        (fun i _ _ => hX i) (f := X)
      linarith
    · exact h2 k
  have h' : Nat.card {k : ℕ // R + ∑ j ∈ Finset.range k, X j ≤ t} = Nat.card (Set.Iio K) := by
    rw [← this]; rfl
  rw [h']; simp

/-- the renewal sequence seen from time `a`: residual time to the next renewal, then the
subsequent intervals -/

lemma count_lt_iff (R : ℝ) (X : ℕ → ℝ) (hR : 0 ≤ R) (hX : ∀ j, 0 ≤ X j)
    (hdiv : ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, X j) (t : ℝ) (k : ℕ) :
    k < eqCount R X t ↔ R + ∑ j ∈ Finset.range k, X j ≤ t := by
  classical
  have hex : ∃ K, t < R + ∑ j ∈ Finset.range K, X j := by
    obtain ⟨K, hK⟩ := hdiv t; exact ⟨K, by linarith⟩
  have heq : eqCount R X t = Nat.find hex := by
    apply eqCount_eq_of' R X hX t _ (Nat.find_spec hex)
    intro m hm; exact not_lt.mp (Nat.find_min hex hm)
  rw [heq]
  constructor
  · intro hk; exact not_lt.mp (Nat.find_min hex hk)
  · intro hk; by_contra hc
    have h1 := Nat.find_spec hex
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (not_lt.mp hc))
      (fun i _ _ => hX i) (f := X)
    linarith

lemma exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have := exp_one_lt_d9
  have h' : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  nlinarith [exp_pos (1 / 2 : ℝ)]

lemma integrable_sq (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) :
    Integrable (fun x : ℝ => x ^ 2) μS := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg x)]
  exact hS2

lemma m2_ge_one (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) : 1 ≤ ∫ x, x ^ 2 ∂μS := by
  have hi2 := integrable_sq hS2
  have hi1 := hS.integrable
  have h : 0 ≤ ∫ x, (x ^ 2 - 2 * x + 1) ∂μS := by
    apply integral_nonneg; intro x
    show (0:ℝ) ≤ x ^ 2 - 2 * x + 1
    nlinarith [sq_nonneg (x - 1)]
  rw [integral_add (f := fun x => x ^ 2 - 2 * x) (g := fun _ => (1:ℝ))
    (hi2.sub (hi1.const_mul 2)) (integrable_const _),
    integral_sub (f := fun x => x ^ 2) (g := fun x => 2 * x) hi2 (hi1.const_mul 2),
    integral_const_mul] at h
  unfold mean at hS1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  rw [hS1] at h; linarith

lemma exp_moment (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (hS2 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μS < ⊤) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∫⁻ x, ENNReal.ofReal (exp (-θ * x)) ∂μS ≤
      ENNReal.ofReal (1 - θ + θ ^ 2 * ∫ x, x ^ 2 ∂μS) := by
  have hi2 := integrable_sq hS2
  have hi1 := hS.integrable
  have hnn : ∀ᵐ x ∂μS, 0 ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
    rw [this]; exact hS.nonneg
  have hint : Integrable (fun x : ℝ => 1 - θ * x + θ ^ 2 * x ^ 2) μS :=
    ((integrable_const _).sub (hi1.const_mul θ)).add (hi2.const_mul _)
  calc ∫⁻ x, ENNReal.ofReal (exp (-θ * x)) ∂μS
      ≤ ∫⁻ x, ENNReal.ofReal (1 - θ * x + θ ^ 2 * x ^ 2) ∂μS := by
        apply lintegral_mono_ae
        filter_upwards [hnn] with x hx
        apply ENNReal.ofReal_le_ofReal
        have := exp_neg_le (θ * x) (mul_nonneg hθ hx)
        rw [neg_mul]; nlinarith [this]
    _ = ENNReal.ofReal (∫ x, (1 - θ * x + θ ^ 2 * x ^ 2) ∂μS) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        exact Filter.Eventually.of_forall fun x => by
          show (0:ℝ) ≤ 1 - θ * x + θ ^ 2 * x ^ 2
          nlinarith [sq_nonneg (θ * x - 1 / 2)]
    _ = ENNReal.ofReal (1 - θ + θ ^ 2 * ∫ x, x ^ 2 ∂μS) := by
        congr 1
        rw [integral_add (f := fun x => 1 - θ * x) (g := fun x => θ ^ 2 * x ^ 2)
          ((integrable_const _).sub (hi1.const_mul θ)) (hi2.const_mul _),
          integral_sub (f := fun _ => (1:ℝ)) (g := fun x => θ * x) (integrable_const _)
            (hi1.const_mul θ), integral_const_mul, integral_const_mul]
        unfold mean at hS1
        simp [hS1]

lemma eqLaw_Iic_le (hrate : rate μS = 1) (t : ℝ) (ht : 0 ≤ t) :
    eqLaw μS (Set.Iic t) ≤ ENNReal.ofReal t := by
  unfold eqLaw
  rw [withDensity_apply _ measurableSet_Iic]
  calc ∫⁻ z in Set.Iic t, ENNReal.ofReal (rate μS * (μS (Set.Ioi z)).toReal)
        ∂(volume.restrict (Set.Ioi 0))
      ≤ ∫⁻ z in Set.Iic t, 1 ∂(volume.restrict (Set.Ioi 0)) := by
        apply lintegral_mono; intro z
        dsimp only
        rw [hrate, one_mul]
        apply ENNReal.ofReal_le_of_le_toReal
        simp only [ENNReal.toReal_one]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    _ = ENNReal.ofReal t := by
        rw [setLIntegral_one, Measure.restrict_apply measurableSet_Iic]
        rw [show Set.Iic t ∩ Set.Ioi (0:ℝ) = Set.Ioc 0 t by ext; simp [and_comm]]
        simp

section main
variable (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
  (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
include hS hY hind h0 h1

lemma layer (t : ℝ) (f : ℕ → ENNReal) :
    ∫⁻ ω, ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t), f k ∂P =
      ∑' k, f k * P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
  have hg := good_single hS Y hY hind h0 h1
  have hT : ∀ k, Measurable (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) :=
    fun k => (hY none).add (Finset.measurable_sum _ fun j _ => hY (some j))
  have hset : ∀ k, MeasurableSet {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} :=
    fun k => measurableSet_le (hT k) measurable_const
  calc ∫⁻ ω, ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t), f k ∂P
      = ∫⁻ ω, ∑' k, f k *
          {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t}.indicator 1 ω ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hg] with ω hω
        have hc := count_lt_iff (Y none ω) (fun j => Y (some j) ω) hω.1.le hω.2.1 hω.2.2 t
        rw [tsum_eq_sum (s := Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t))]
        · apply Finset.sum_congr rfl; intro k hk
          rw [Finset.mem_range, hc] at hk
          rw [Set.indicator_of_mem (by exact hk), Pi.one_apply, mul_one]
        · intro k hk
          rw [Finset.mem_range, hc] at hk
          rw [Set.indicator_of_notMem (by exact hk), mul_zero]
    _ = ∑' k, f k * P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
        rw [lintegral_tsum (fun k => ((measurable_one.indicator (hset k)).const_mul _).aemeasurable)]
        congr 1; funext k
        rw [lintegral_const_mul _ (measurable_one.indicator (hset k)), lintegral_indicator_one (hset k)]

lemma mean_count (hS1 : mean μS = 1) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ ω, ((eqCount (Y none ω) (fun j => Y (some j) ω) t : ℕ) : ENNReal) ∂P = ENNReal.ofReal t := by
  have hrate : rate μS = 1 := by unfold rate; rw [hS1]; norm_num
  have hT : ∀ k, Measurable (fun ω => Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) :=
    fun k => (hY none).add (Finset.measurable_sum _ fun j _ => hY (some j))
  have e1 : ∀ ω, ((eqCount (Y none ω) (fun j => Y (some j) ω) t : ℕ) : ENNReal) =
      ∑ k ∈ Finset.range (eqCount (Y none ω) (fun j => Y (some j) ω) t), (1 : ENNReal) := by
    intro ω; simp
  simp_rw [e1]
  rw [layer hS Y hY hind h0 h1 t (fun _ => 1)]
  have hR := renewal_measure_identity μS hS Ω P Y hY hind h0 h1 ((Set.Iic t).indicator 1)
    (measurable_one.indicator measurableSet_Iic)
  have e2 : ∀ k, ∫⁻ ω, (Set.Iic t).indicator 1
      (Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω) ∂P =
      P {ω | Y none ω + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    intro k
    rw [← lintegral_indicator_one (measurableSet_le (hT k) measurable_const)]
    congr 1
  simp_rw [e2] at hR
  simp only [one_mul]
  rw [hR, hrate, ENNReal.ofReal_one, one_mul, lintegral_indicator_one measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rw [show Set.Iic t ∩ Set.Ioi (0:ℝ) = Set.Ioc 0 t by ext; simp [and_comm]]
  simp

end main

lemma real5 (r n t m2 mr : ℝ) (hr : 0 < r) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    (43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * n ^ (r / 2) *
      ((76 / 100 * (m2 + 1) ^ r * (240 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) +
        21 / 100 * (m2 + 1) * (120 : ℝ) ^ r * r ^ r * (mr + 1)) * t ^ (r / 2)) =
    (76 / 100 * (m2 + 1) ^ r * (1032 : ℝ) ^ r * r ^ (2 * r) +
      21 / 100 * (m2 + 1) * (516 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) * (mr + 1)) * (n * t) ^ (r / 2) := by
  rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul hr.le, mul_rpow hn ht]
  have e1 : (1032 : ℝ) ^ r = (43 / 10) ^ r * 240 ^ r := by
    rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e2 : (516 : ℝ) ^ r = (43 / 10) ^ r * 120 ^ r := by
    rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e3 : r ^ (2 * r) = r ^ ((1 : ℝ) / 2 * r) * r ^ ((3 : ℝ) / 2 * r) := by
    rw [← rpow_add hr]; ring_nf
  have e4 : r ^ ((3 : ℝ) / 2 * r) = r ^ ((1 : ℝ) / 2 * r) * r ^ r := by
    rw [← rpow_add hr]; ring_nf
  have e5 : r ^ ((1 : ℝ) / 2 * r) = r ^ (r / 2) := by ring_nf
  rw [e1, e2, e3, e4]; ring

theorem l5 (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (r : ℝ) (hr : 2 ≤ r) (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤)
    (n : ℕ) (hn : 1 ≤ n) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (t : ℝ) (ht : 1 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r) ∂P ≤ ENNReal.ofReal ((76 / 100 * (∫ x, x ^ 2 ∂μS + 1) ^ r * (1032 : ℝ) ^ r * r ^ (2 * r) +
          21 / 100 * (∫ x, x ^ 2 ∂μS + 1) * (516 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) *
            (∫ x, x ^ r ∂μS + 1)) * ((n : ℝ) * t) ^ (r / 2)) := by
  classical
  have hr0 : 0 < r := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hind : ∀ i, iIndepFun (fun o => F.srv i o) P := fun i =>
    F.indep_srv.precomp (g := fun o : Option ℕ => (i, o)) (fun x y hxy => by simpa using hxy)
  set W : Ω → (Fin n → Option ℕ → ℝ) := fun ω i o => F.srv i o ω with hW
  have hWm : Measurable W := by
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro o; exact F.measurable_srv i o
  have hprob : ∀ i o, IsProbabilityMeasure (P.map (F.srv i o)) :=
    fun i o => Measure.isProbabilityMeasure_map (F.measurable_srv i o).aemeasurable
  have hlawW : P.map W = Measure.infinitePi (fun i => Measure.infinitePi (fun o => P.map (F.srv i o))) := by
    have h1 := F.indep_srv.map_fun_eq_infinitePi_map (fun p : Fin n × Option ℕ => F.measurable_srv p.1 p.2)
    have hW' : W = (MeasurableEquiv.curry (Fin n) (Option ℕ) ℝ) ∘
        (fun ω (p : Fin n × Option ℕ) => F.srv p.1 p.2 ω) := by
      funext ω; rfl
    rw [hW', ← Measure.map_map (MeasurableEquiv.measurable _)
      (measurable_pi_iff.mpr fun p : Fin n × Option ℕ => F.measurable_srv p.1 p.2), h1]
    exact Measure.infinitePi_map_curry (fun i o => P.map (F.srv i o))
  have hblock : iIndepFun (fun i ω => W ω i) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i ω => W ω i)
      (fun i => (measurable_pi_apply i).comp hWm)]
    have : (fun ω i => W ω i) = W := rfl
    rw [this, hlawW]
    congr 1; funext i
    rw [(hind i).map_fun_eq_infinitePi_map (F.measurable_srv i)]
  let g : (Option ℕ → ℝ) → ℝ := fun w => (eqCount (w none) (fun j => w (some j)) t : ℝ) - t
  have hgm : Measurable g :=
    (measurable_from_nat.comp (measurable_eqCount' (fun w : Option ℕ → ℝ => w none)
      (fun j w => w (some j)) (measurable_pi_apply none) (fun j => measurable_pi_apply (some j)) t)).sub
      measurable_const
  set X : Fin n → Ω → ℝ := fun i ω => g (W ω i) with hXdef
  have hXm : ∀ i, Measurable (X i) := fun i => hgm.comp ((measurable_pi_apply i).comp hWm)
  have hXind : iIndepFun X P := hblock.comp (fun _ => g) (fun _ => hgm)
  set i₀ : Fin n := ⟨0, hn⟩ with hi₀
  have hWi : ∀ i, P.map (fun ω => W ω i) = Measure.infinitePi (fun o => P.map (F.srv i₀ o)) := by
    intro i
    rw [(hind i).map_fun_eq_infinitePi_map (F.measurable_srv i)]
    congr 1; funext o
    cases o with
    | none => rw [F.law_srv_none, F.law_srv_none]
    | some j => rw [F.law_srv_some, F.law_srv_some]
  have hid : ∀ i, P.map (X i) = P.map (X i₀) := by
    intro i
    have e : ∀ k, X k = g ∘ (fun ω => W ω k) := fun k => rfl
    have m1 : Measurable (fun ω => W ω i) := (measurable_pi_apply i).comp hWm
    have m2 : Measurable (fun ω => W ω i₀) := (measurable_pi_apply i₀).comp hWm
    rw [e i, e i₀, ← Measure.map_map hgm m1, ← Measure.map_map hgm m2, hWi i, hWi i₀]
  -- single-server facts for server i₀
  have hNm : Measurable (fun ω => (F.Ne i₀ ω t : ℝ)) :=
    measurable_from_nat.comp (measurable_eqCount' (F.srv i₀ none)
      (fun j => F.srv i₀ (some j)) (F.measurable_srv i₀ none) (fun j => F.measurable_srv i₀ (some j)) t)
  have hlin : ∫⁻ ω, ENNReal.ofReal (F.Ne i₀ ω t : ℝ) ∂P = ENNReal.ofReal t := by
    simp_rw [ENNReal.ofReal_natCast]
    exact mean_count hS (fun o => F.srv i₀ o) (F.measurable_srv i₀) (hind i₀) (F.law_srv_none i₀)
      (F.law_srv_some i₀) hS1 t ht0
  have hNint : Integrable (fun ω => (F.Ne i₀ ω t : ℝ)) P :=
    ⟨hNm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _)).mpr
      (by rw [hlin]; exact ENNReal.ofReal_lt_top)⟩
  have hX0 : X i₀ = fun ω => (F.Ne i₀ ω t : ℝ) - t := rfl
  have hint : Integrable (X i₀) P := by rw [hX0]; exact hNint.sub (integrable_const t)
  have hmean : ∫ ω, X i₀ ω ∂P = 0 := by
    rw [hX0, integral_sub hNint (integrable_const t),
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _)
        hNm.aestronglyMeasurable, hlin, ENNReal.toReal_ofReal ht0]
    simp
  have hc13 := corollary_13 μS hS hS1 r hr hSr Ω P (fun o => F.srv i₀ o) (F.measurable_srv i₀)
    (hind i₀) (F.law_srv_none i₀) (F.law_srv_some i₀) t ht
  have hmom : ∫⁻ ω, ENNReal.ofReal (|X i₀ ω| ^ r) ∂P < ⊤ :=
    lt_of_le_of_lt hc13 ENNReal.ofReal_lt_top
  have h26 := lemma_26 P X hXm hXind i₀ hid hint hmean r hr hmom
  have hsum : ∀ ω, ∑ i, X i ω = ∑ i, (F.Ne i ω t : ℝ) - n * t := by
    intro ω
    show ∑ i, ((F.Ne i ω t : ℝ) - t) = _
    rw [Finset.sum_sub_distrib]; simp
  simp_rw [hsum] at h26
  refine h26.trans ?_
  have hC : 0 ≤ (43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (Fintype.card (Fin n) : ℝ) ^ (r / 2) := by
    positivity
  calc ENNReal.ofReal ((43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (Fintype.card (Fin n) : ℝ) ^ (r / 2)) *
        ∫⁻ ω, ENNReal.ofReal (|X i₀ ω| ^ r) ∂P
      ≤ ENNReal.ofReal ((43 / 10 * r ^ ((1 : ℝ) / 2)) ^ r * (Fintype.card (Fin n) : ℝ) ^ (r / 2)) *
        ENNReal.ofReal ((76 / 100 * (∫ x, x ^ 2 ∂μS + 1) ^ r * (240 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) +
          21 / 100 * (∫ x, x ^ 2 ∂μS + 1) * (120 : ℝ) ^ r * r ^ r * (∫ x, x ^ r ∂μS + 1)) *
            t ^ (r / 2)) := mul_le_mul_of_nonneg_left hc13 (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hC, Fintype.card_fin, real5 r n t _ _ hr0 (Nat.cast_nonneg n) ht0]

end L5Aux
end GIGnBounds.Tail

open GIGnBounds.Tail GIGnBounds.Tail.L5Aux in
theorem solution (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (r : ℝ) (hr : 2 ≤ r) (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤)
    (n : ℕ) (hn : 1 ≤ n) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (t : ℝ) (ht : 1 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r) ∂P ≤ ENNReal.ofReal ((76 / 100 * (∫ x, x ^ 2 ∂μS + 1) ^ r * (1032 : ℝ) ^ r * r ^ (2 * r) +
          21 / 100 * (∫ x, x ^ 2 ∂μS + 1) * (516 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) *
            (∫ x, x ^ r ∂μS + 1)) * ((n : ℝ) * t) ^ (r / 2)) :=
  l5 μS hS hS1 r hr hSr n hn Ω P F t ht
