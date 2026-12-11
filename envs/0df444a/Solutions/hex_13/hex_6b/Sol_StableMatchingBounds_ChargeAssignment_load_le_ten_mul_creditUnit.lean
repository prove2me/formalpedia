-- Prove2me | solution 1 for StableMatchingBounds.ChargeAssignment.load_le_ten_mul_creditUnit
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:24:05.454987+00:00
-- url     : https://prove2.me/submissions/847f4540-362d-40b5-a912-8a15a19c6a1a

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.Minimal
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_d7.hex_c9.Def_StableMatchingBounds_LocalCharging_Assignment
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
import Definitions.hex_7a.hex_da.Def_StableMatchingBounds_LocalCharging_Recipients
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_43.hex_09.Thm_StableMatchingBounds_Cone_even_ncard_simple_support
import Theorems.hex_24.hex_11.Thm_StableMatchingBounds_Cone_kthSupport_subset_of_le
import Theorems.hex_89.hex_d7.Thm_StableMatchingBounds_integral_geometric_weight
import Theorems.hex_c9.hex_78.Thm_StableMatchingBounds_tailDeficitWeight_eq_tsum

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- 異なる image は異なる逆像を持つ。 -/
private theorem preimageOfI_injective
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Function.Injective (preimageOfI D dir) :=
  (Equiv.ofInjective (imageOfC D dir) (imageOfC_injective D dir)).symm.injective

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 正の深さにおける対数の増分は、零以上 `log 2` 以下である。 -/
private theorem logRatio_bounds {k : ℕ} (hk : 0 < k) (g : ℕ) :
    0 ≤ Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ∧
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ≤ Real.log 2 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hDenom : 0 < (g : ℝ) + k := by linarith
  have hLower : 1 ≤ ((g : ℝ) + k + 1) / ((g : ℝ) + k) :=
    (le_div_iff₀ hDenom).mpr (by linarith)
  have hUpper : ((g : ℝ) + k + 1) / ((g : ℝ) + k) ≤ 2 :=
    (div_le_iff₀ hDenom).mpr (by linarith)
  exact ⟨Real.log_nonneg hLower, Real.log_le_log (zero_lt_one.trans_le hLower) hUpper⟩

/-- 対数の増分は、どの確率測度に関しても可積分である。 -/
private theorem integrable_logRatio (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun g : ℕ => Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) μ := by
  have hMeas : Measurable (fun g : ℕ =>
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) := Measurable.of_discrete
  apply (integrable_const (Real.log 2)).mono' hMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (logRatio_bounds hk g).1]
    exact (logRatio_bounds hk g).2

/-- 正の深さの重みは非負であり、`log 2` 以下である。 -/
private theorem tailDeficitWeight_bounds
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailDeficitWeight x k ∧ tailDeficitWeight x k ≤ Real.log 2 := by
  rw [tailDeficitWeight, dif_pos hx]
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  refine ⟨integral_nonneg (fun g => (logRatio_bounds hk g).1), ?_⟩
  have h := integral_mono (integrable_logRatio μ hk)
    (integrable_const (Real.log 2)) (fun g => (logRatio_bounds hk g).2)
  simpa [Measure.real_def] using h

end StableMatchingBounds

open MeasureTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 重み付き積分を項別に計算し、可積分性と積分値の級数表示を得る。 -/
private theorem integral_mul_pow_tailDeficitWeight_aux (d r : ℕ) (hd : 0 < d) :
    let coefficient (i : ℕ) :=
      2 * Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i)) /
        (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
    Summable coefficient ∧
      IntegrableOn (fun x : ℝ => x * (1 - x) ^ r * tailDeficitWeight x d) (Set.Icc 0 1) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ r * tailDeficitWeight x d) =
        ∑' i, coefficient i := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let logRatio (i : ℕ) := Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i))
  let term (i : ℕ) (x : ℝ) := x ^ 2 * (1 - x) ^ (r + i) * logRatio i
  let coefficient (i : ℕ) := 2 * logRatio i /
    (((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) * ((r : ℝ) + i + 3))
  let f (x : ℝ) := x * (1 - x) ^ r * tailDeficitWeight x d
  change Summable coefficient ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = ∑' i, coefficient i
  have hLog (i : ℕ) : 0 ≤ logRatio i ∧ logRatio i ≤ Real.log 2 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hj : 0 < (d : ℝ) + i := by linarith
    have hLower : 1 ≤ ((d : ℝ) + i + 1) / ((d : ℝ) + i) :=
      (le_div_iff₀ hj).mpr (by linarith)
    exact ⟨Real.log_nonneg hLower,
      Real.log_le_log (zero_lt_one.trans_le hLower) ((div_le_iff₀ hj).mpr (by linarith))⟩
  have hCoefficientNonneg (i : ℕ) : 0 ≤ coefficient i :=
    div_nonneg (mul_nonneg (by norm_num) (hLog i).1) (by positivity)
  have hCoefficient : Summable coefficient := by
    have hPower := Real.summable_nat_pow_inv.mpr (show 1 < (2 : ℕ) by decide)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    have hMajor : Summable (fun i : ℕ => (2 * Real.log 2) * ((i + 1 : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (2 * Real.log 2)
    apply hMajor.of_nonneg_of_le hCoefficientNonneg
    intro i
    rw [← div_eq_mul_inv]
    dsimp only [coefficient]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hLog i).2 (by norm_num))
      (by positivity)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [pow_two]
    calc
      (i + 1 : ℝ) * (i + 1) ≤ ((r : ℝ) + i + 1) * ((r : ℝ) + i + 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (i : ℕ) : Continuous (term i) := by
    unfold term
    fun_prop
  have hIntegrableTerm (i : ℕ) : Integrable (term i) μ :=
    (hContinuous i).integrableOn_Icc
  have hTermNonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) : 0 ≤ term i x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hx.2.le) _)) (hLog i).1
  have hSummableTerm {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      Summable (fun i => term i x) := by
    have hq : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have hq' : 1 - x < 1 := by linarith [hx.1]
    have hGeo := summable_geometric_of_lt_one hq hq'
    apply (hGeo.mul_left (x ^ 2 * (1 - x) ^ r * Real.log 2)).of_nonneg_of_le
      (hTermNonneg hx)
    intro i
    dsimp only [term]
    rw [pow_add]
    calc
      _ ≤ x ^ 2 * ((1 - x) ^ r * (1 - x) ^ i) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (hLog i).2
          (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _)))
      _ = _ := by ring
  have hExpansion {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      f x = ∑' i, term i x := by
    dsimp only [f]
    rw [tailDeficitWeight_eq_tsum hx hd, ← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [term, logRatio, pow_add, add_comm (i : ℝ) (d : ℝ)]
    ring
  have hNonneg : 0 ≤ᵐ[μ] f :=
    hInside.mono fun x hx => by rw [hExpansion hx]; exact tsum_nonneg (hTermNonneg hx)
  have hOfReal : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ]
      (fun x => ∑' i, ENNReal.ofReal (term i x)) := by
    filter_upwards [hInside] with x hx
    rw [hExpansion hx, ENNReal.ofReal_tsum_of_nonneg (hTermNonneg hx) (hSummableTerm hx)]
  have hMeasTerm (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (term i x)) μ :=
    (hContinuous i).measurable.ennreal_ofReal.aemeasurable
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (AEMeasurable.ennreal_tsum hMeasTerm).congr hOfReal.symm
  have hMeas : AEStronglyMeasurable f μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (i : ℕ) : (∫ x, term i x ∂μ) = coefficient i := by
    simp only [term, coefficient]
    rw [integral_mul_const]
    change (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ (r + i)) * logRatio i = _
    rw [integral_geometric_weight, Nat.cast_add]
    ring
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal (∑' i, coefficient i) := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum hMeasTerm]
    have hCast (i : ℕ) : (∫⁻ x, ENNReal.ofReal (term i x) ∂μ) =
        ENNReal.ofReal (coefficient i) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hIntegrableTerm i)
        (hInside.mono fun _ hx => hTermNonneg hx i), hTermIntegral]
    simp_rw [hCast]
    exact (ENNReal.ofReal_tsum_of_nonneg hCoefficientNonneg hCoefficient).symm
  refine ⟨hCoefficient, ⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg hCoefficientNonneg)

/-- 深さ `d` の裾確率の基本改善を積分すると `savingDelta d` になる。 -/
private theorem integral_mul_pow_tailDeficitWeight_eq_savingDelta
    (d : ℕ) (hd : 0 < d) :
    (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) ^ d * tailDeficitWeight x d) =
      savingDelta d :=
  (integral_mul_pow_tailDeficitWeight_aux d d hd).2.2

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

open FourPerson

/-- クレジット単位は、非負の節約量を積分した値である。 -/
private theorem creditUnit_nonneg : 0 ≤ creditUnit := by
  rw [creditUnit, ← integral_mul_pow_tailDeficitWeight_eq_savingDelta 4 (by decide)]
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  have hWeight : 0 ≤ tailDeficitWeight x 4 := by
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · exact (tailDeficitWeight_bounds h (by decide)).1
    · simp [tailDeficitWeight, h]
  exact mul_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) 4)) hWeight

/-- strong な男性の第1 support は2人より大きい。 -/
private theorem not_simple_of_strong {h : smp.Man} (hh : IsStrong D dir h) :
    ¬ IsSimple D dir h := by
  intro hs
  have hSize := hh.1
  change Cone.kthSupportSize D dir h 1 = 2 at hs
  rw [hs] at hSize
  norm_num at hSize

/-- strong な男性の第1 support は image の第1 support より大きい。 -/
private theorem not_mem_classI_of_strong {h : smp.Man} (hh : IsStrong D dir h) :
    h ∉ classI D dir := by
  rintro ⟨a, rfl⟩
  have hSize := hh.1
  rw [(kthSupportSize_imageOfC D dir a).1] at hSize
  norm_num at hSize

/-- simple からの依頼は、受取人の第1 support にいる simple な男性への単射で数えられる。 -/
private theorem simpleRequestCount_le_ncard
    (A : ChargeAssignment D dir) (h : smp.Man) {S : Set smp.Man}
    (hS : Cone.kthSupport D dir h 1 = some S) :
    A.simpleRequestCount h ≤ (S ∩ {m | IsSimple D dir m}).ncard := by
  unfold ChargeAssignment.simpleRequestCount
  apply Set.ncard_le_ncard_of_injOn (fun m : SimpleRequester D dir => m.val)
  · intro m hm
    change (A.simpleRecipient m).val = h at hm
    obtain ⟨T, _, hT, hmT⟩ := A.simpleRecipient_spec m
    change Cone.kthSupport D dir (A.simpleRecipient m).val 1 = some T at hT
    rw [hm, hS] at hT
    exact ⟨Option.some.inj hT ▸ hmT, m.property.1⟩
  · exact Subtype.val_injective.injOn

/-- Image からの依頼は、受取人の第1 support にいる逆像への単射で数えられる。 -/
private theorem imageRequestCount_le_ncard
    (A : ChargeAssignment D dir) (h : smp.Man) {S : Set smp.Man}
    (hS : Cone.kthSupport D dir h 1 = some S) :
    A.imageRequestCount h ≤ (S ∩ {m | IsSimple D dir m}).ncard := by
  unfold ChargeAssignment.imageRequestCount
  apply Set.ncard_le_ncard_of_injOn (fun a : ImageRequester D dir => (preimageOfI D dir a.val).val)
  · intro a ha
    change (A.imageRecipient a).val = h at ha
    obtain ⟨T, _, hT, haT, _⟩ := A.imageRecipient_spec a
    change Cone.kthSupport D dir (A.imageRecipient a).val 1 = some T at hT
    rw [ha, hS] at hT
    exact ⟨Option.some.inj hT ▸ haT, (preimageOfI D dir a.val).property.1⟩
  · exact (Subtype.val_injective.comp ((preimageOfI_injective D dir).comp
      Subtype.val_injective)).injOn

/-- 第1 support に本人が含まれ、その濃度はサイズ上界を満たす。 -/
private theorem first_support_self_mem_and_ncard_le_five {h : smp.Man} {S : Set smp.Man}
    (hS : Cone.kthSupport D dir h 1 = some S) (hSize : Cone.kthSupportSize D dir h 1 ≤ 5) :
    h ∈ S ∧ S.ncard ≤ 5 := by
  refine ⟨Cone.kthSupport_subset_of_le D dir h (by decide : 0 ≤ 1) rfl hS (by simp), ?_⟩
  simp only [Cone.kthSupportSize, hS] at hSize
  rw [← (Set.toFinite S).cast_ncard_eq] at hSize
  exact_mod_cast hSize

/-- 5人以下の第1 support には、strong な本人に加えて高々4人の simple な男性がいる。 -/
private theorem ncard_simple_first_support_le_four {h : smp.Man} {S : Set smp.Man}
    (hh : IsStrong D dir h) (hS : Cone.kthSupport D dir h 1 = some S)
    (hSize : Cone.kthSupportSize D dir h 1 ≤ 5) :
    (S ∩ {m | IsSimple D dir m}).ncard ≤ 4 := by
  obtain ⟨hhS, hCard⟩ := first_support_self_mem_and_ncard_le_five hS hSize
  let T := S ∩ {m | IsSimple D dir m}
  have hNot : h ∉ T := fun hm => not_simple_of_strong hh hm.2
  have hSub : insert h T ⊆ S := Set.insert_subset hhS Set.inter_subset_left
  have hLe := Set.ncard_le_ncard hSub
  rw [Set.ncard_insert_of_notMem hNot] at hLe
  change T.ncard ≤ 4
  omega

/-- Image を含む5人以下の第1 support では、simple な男性は高々2人である。 -/
private theorem ncard_simple_first_support_le_two {h : smp.Man} {S : Set smp.Man}
    (hh : IsStrong D dir h) (hS : Cone.kthSupport D dir h 1 = some S)
    (hSize : Cone.kthSupportSize D dir h 1 ≤ 5)
    (hImage : (classI D dir ∩ S).Nonempty) :
    (S ∩ {m | IsSimple D dir m}).ncard ≤ 2 := by
  obtain ⟨hhS, hCard⟩ := first_support_self_mem_and_ncard_le_five hS hSize
  obtain ⟨a, haI, haS⟩ := hImage
  let T := S ∩ {m | IsSimple D dir m}
  have hhNot : h ∉ T := fun hm => not_simple_of_strong hh hm.2
  have haNot : a ∉ insert h T := by
    intro ha
    rcases Set.mem_insert_iff.mp ha with he | ha
    · exact not_mem_classI_of_strong hh (he ▸ haI)
    · exact Set.disjoint_left.mp (disjoint_classI_simple D dir) haI ha.2
  have hSub : insert a (insert h T) ⊆ S :=
    Set.insert_subset haS (Set.insert_subset hhS Set.inter_subset_left)
  have hLe := Set.ncard_le_ncard hSub
  rw [Set.ncard_insert_of_notMem haNot, Set.ncard_insert_of_notMem hhNot] at hLe
  change (Cone.kthPrincipal D dir h 1).map Cone.support = some S at hS
  obtain ⟨K, _, rfl⟩ := Option.map_eq_some_iff.mp hS
  obtain ⟨j, hj⟩ := K.even_ncard_simple_support
  change T.ncard = j + j at hj
  change T.ncard ≤ 2
  omega

end StableMatchingBounds

open StableMatching StableMatching.SMP MeasureTheory

open scoped BigOperators

open StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

open FourPerson


theorem solution
    (A : ChargeAssignment D dir) (h : smp.Man) (hh : IsStrong D dir h) :
    A.load h ≤ 10 * creditUnit := by
  classical
  have ht := creditUnit_nonneg
  by_cases hImage : 0 < A.imageRequestCount h
  · obtain ⟨a, ha⟩ :=
      (Set.ncard_pos (Set.toFinite {a : ImageRequester D dir | (A.imageRecipient a).val = h})).mp hImage
    change (A.imageRecipient a).val = h at ha
    obtain ⟨S, hSize, hS, _, hImageS⟩ := A.imageRecipient_spec a
    change Cone.kthSupportSize D dir (A.imageRecipient a).val 1 ≤ 5 at hSize
    change Cone.kthSupport D dir (A.imageRecipient a).val 1 = some S at hS
    rw [ha] at hSize hS
    have hTwo := ncard_simple_first_support_le_two hh hS hSize hImageS
    have hs : (A.simpleRequestCount h : ℝ) ≤ 2 := by
      exact_mod_cast (simpleRequestCount_le_ncard A h hS).trans hTwo
    have hi : (A.imageRequestCount h : ℝ) ≤ 2 := by
      exact_mod_cast (imageRequestCount_le_ncard A h hS).trans hTwo
    calc
      A.load h ≤ creditUnit * 2 + 4 * creditUnit * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hs ht)
          (mul_le_mul_of_nonneg_left hi (by positivity))
      _ = 10 * creditUnit := by ring
  · have hi : A.imageRequestCount h = 0 := Nat.eq_zero_of_not_pos hImage
    by_cases hSimple : 0 < A.simpleRequestCount h
    · obtain ⟨m, hm⟩ :=
        (Set.ncard_pos (Set.toFinite {m : SimpleRequester D dir | (A.simpleRecipient m).val = h})).mp hSimple
      change (A.simpleRecipient m).val = h at hm
      obtain ⟨S, hSize, hS, _⟩ := A.simpleRecipient_spec m
      change Cone.kthSupportSize D dir (A.simpleRecipient m).val 1 ≤ 5 at hSize
      change Cone.kthSupport D dir (A.simpleRecipient m).val 1 = some S at hS
      rw [hm] at hSize hS
      have hFour := ncard_simple_first_support_le_four hh hS hSize
      have hs : (A.simpleRequestCount h : ℝ) ≤ 4 := by
        exact_mod_cast (simpleRequestCount_le_ncard A h hS).trans hFour
      simp only [ChargeAssignment.load, hi, Nat.cast_zero, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left hs ht).trans (by linarith only [ht])
    · have hs : A.simpleRequestCount h = 0 := Nat.eq_zero_of_not_pos hSimple
      simp only [ChargeAssignment.load, hs, hi, Nat.cast_zero, mul_zero, add_zero]
      positivity
