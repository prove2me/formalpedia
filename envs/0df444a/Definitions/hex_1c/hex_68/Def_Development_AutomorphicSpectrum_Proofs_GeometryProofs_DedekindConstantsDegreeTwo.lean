-- Prove2me | Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T01:25:23.836137+00:00
-- url     : https://prove2.me/theorems/1c68cf74-1155-5a1c-a082-6970a57a63a4
-- title:
--   Dedekind Constants Degree Two
-- statement:
--   Definitions and structural lemmas for Dedekind Constants Degree Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeTwo.lean

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chartRing_int_le
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem chartRing_int_le (Ω : Type) [Field Ω] (κ : Type) (x : κ → Ω) (O : Type) [CommRing O] [Algebra O Ω] (c : κ)
    {a : Ω} (ha : a ∈ chartRing ℤ x c) : a ∈ chartRing O x c := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact Algebra.subset_adjoin ha
  | algebraMap n =>
    have : algebraMap ℤ Ω n = algebraMap O Ω (n : O) := by simp
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
open GroundTheory.Heights₂.Heights.NumbersDVR (pointConeMap blockWeight IsRelevant IsVerticalDivisor)
section Cone
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} {Ω : Type} [Field Ω]
  (y : (Σ k, J k) → Ω)
variable {O : Type} [CommRing O] [Algebra O Ω]
theorem mh_mul {f g : MvPolynomial (Σ k, J k) O} {a b : K → ℕ} (hf : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f a)
    (hg : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g b) : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (f * g) (a + b) :=
  IsWeightedHomogeneous.mul hf hg
theorem mh_mul' {f g : MvPolynomial (Σ k, J k) O} {a b c : K → ℕ} (h : c = a + b)
    (hf : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f a)
    (hg : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g b) : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (f * g) c :=
  h ▸ mh_mul hf hg
theorem mh_add {f g : MvPolynomial (Σ k, J k) O} {a : K → ℕ} (hf : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f a)
    (hg : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g a) : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (f + g) a :=
  IsWeightedHomogeneous.add hf hg
theorem isMultiHomog_coord (c : (k : K) → J k) (b : K → ℕ) :
    GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (∏ k, X ⟨k, c k⟩ ^ b k : MvPolynomial (Σ k, J k) O) b := by
  have h := IsWeightedHomogeneous.prod Finset.univ (fun k => (X ⟨k, c k⟩ ^ b k : MvPolynomial (Σ k, J k) O))
    (fun k => b k • blockWeight J ⟨k, c k⟩) (fun k _ => (isWeightedHomogeneous_X O (blockWeight J) ⟨k, c k⟩).pow (b k))
  have e : ∑ k, b k • blockWeight J ⟨k, c k⟩ = b := by
    funext k'
    simp [blockWeight, Finset.sum_apply, Pi.single_apply]
  rw [e] at h
  exact h
theorem Y_add (c : (k : K) → J k) (a b : K → ℕ) :
    ∏ k, y ⟨k, c k⟩ ^ (a + b) k = (∏ k, y ⟨k, c k⟩ ^ a k) * ∏ k, y ⟨k, c k⟩ ^ b k := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => by rw [Pi.add_apply, pow_add]
theorem aeval_coord (c : (k : K) → J k) (b : K → ℕ) :
    aeval y (∏ k, X ⟨k, c k⟩ ^ b k : MvPolynomial (Σ k, J k) O) = ∏ k, y ⟨k, c k⟩ ^ b k := by
  simp [map_prod]
theorem form_add (c : (k : K) → J k) {s t : Ω} {b1 b2 : K → ℕ} {h1 h2 : MvPolynomial (Σ k, J k) O}
    (hh1 : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog h1 b1) (hh2 : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog h2 b2)
    (hv1 : aeval y h1 = s * ∏ k, y ⟨k, c k⟩ ^ b1 k) (hv2 : aeval y h2 = t * ∏ k, y ⟨k, c k⟩ ^ b2 k) :
    GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog
        (h1 * (∏ k, X ⟨k, c k⟩ ^ b2 k) + h2 * (∏ k, X ⟨k, c k⟩ ^ b1 k) : MvPolynomial (Σ k, J k) O) (b1 + b2) ∧
      aeval y (h1 * (∏ k, X ⟨k, c k⟩ ^ b2 k) + h2 * (∏ k, X ⟨k, c k⟩ ^ b1 k) : MvPolynomial (Σ k, J k) O) =
        (s + t) * ∏ k, y ⟨k, c k⟩ ^ (b1 + b2) k := by
  refine ⟨mh_add (mh_mul hh1 (isMultiHomog_coord (O := O) c b2))
    (mh_mul' (add_comm b1 b2) hh2 (isMultiHomog_coord (O := O) c b1)), ?_⟩
  rw [map_add, map_mul, map_mul, aeval_coord, aeval_coord, hv1, hv2, Y_add]
  ring
theorem form_mul (c : (k : K) → J k) {s t : Ω} {b1 b2 : K → ℕ} {h1 h2 : MvPolynomial (Σ k, J k) O}
    (hv1 : aeval y h1 = s * ∏ k, y ⟨k, c k⟩ ^ b1 k) (hv2 : aeval y h2 = t * ∏ k, y ⟨k, c k⟩ ^ b2 k) :
    aeval y (h1 * h2) = (s * t) * ∏ k, y ⟨k, c k⟩ ^ (b1 + b2) k := by
  rw [map_mul, hv1, hv2, Y_add]
  ring
theorem exists_form (c : (k : K) → J k) (hc : segreVec y c ≠ 0) {s : Ω} (hs : s ∈ chartRing O (segreVec y) c) :
    ∃ (b : K → ℕ) (h : MvPolynomial (Σ k, J k) O), GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog h b ∧
      aeval y h = s * ∏ k, y ⟨k, c k⟩ ^ b k := by
  induction hs using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    have h1 := isMultiHomog_coord (O := O) j (fun _ => 1)
    refine ⟨_, _, h1, ?_⟩
    rw [aeval_coord]
    simp only [pow_one]
    exact (div_mul_cancel₀ _ hc).symm
  | algebraMap o =>
    have h1 : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (C o : MvPolynomial (Σ k, J k) O) 0 :=
      isWeightedHomogeneous_C _ o
    refine ⟨_, _, h1, ?_⟩
    rw [aeval_C]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
  | add a b _ _ ha hb =>
    obtain ⟨b1, h1, hh1, hv1⟩ := ha
    obtain ⟨b2, h2, hh2, hv2⟩ := hb
    obtain ⟨h3, h4⟩ := form_add y c hh1 hh2 hv1 hv2
    exact ⟨_, _, h3, h4⟩
  | mul a b _ _ ha hb =>
    obtain ⟨b1, h1, hh1, hv1⟩ := ha
    obtain ⟨b2, h2, hh2, hv2⟩ := hb
    exact ⟨_, _, mh_mul hh1 hh2, form_mul y c hv1 hv2⟩
def formIdeal (c : (k : K) → J k) (hc : segreVec y c ≠ 0) (W : Ideal (MvPolynomial (Σ k, J k) O)) :
    Ideal (chartRing O (segreVec y) c) where
  carrier := {r | ∃ (b : K → ℕ) (h : MvPolynomial (Σ k, J k) O), GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog h b ∧
    aeval y h = (r : Ω) * (∏ k, y ⟨k, c k⟩ ^ b k) ∧ h ∈ W}
  add_mem' := by
    rintro a b ⟨b1, h1, hh1, hv1, hm1⟩ ⟨b2, h2, hh2, hv2, hm2⟩
    obtain ⟨h3, h4⟩ := form_add y c hh1 hh2 hv1 hv2
    exact ⟨_, _, h3, by rw [h4, AddMemClass.coe_add], add_mem (W.mul_mem_right _ hm1) (W.mul_mem_right _ hm2)⟩
  zero_mem' := by
    have h0 : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (0 : MvPolynomial (Σ k, J k) O) (0 : K → ℕ) :=
      isWeightedHomogeneous_zero _ _ _
    refine ⟨_, _, h0, ?_, W.zero_mem⟩
    rw [map_zero, ZeroMemClass.coe_zero, zero_mul]
  smul_mem' := by
    rintro a b ⟨b1, h1, hh1, hv1, hm1⟩
    obtain ⟨b2, h2, hh2, hv2⟩ := exists_form y c hc a.2
    exact ⟨_, _, mh_mul hh2 hh1, by rw [form_mul y c hv2 hv1, smul_eq_mul, MulMemClass.coe_mul],
      W.mul_mem_left _ hm1⟩
end Cone
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag


