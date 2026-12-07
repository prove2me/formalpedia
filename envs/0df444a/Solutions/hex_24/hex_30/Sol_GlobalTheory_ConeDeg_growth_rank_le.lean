-- Prove2me | solution 1 for GlobalTheory.ConeDeg.growth_rank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:00:17.482194+00:00
-- url     : https://prove2.me/submissions/8dc61d9c-7080-44d8-9c25-38707918db87

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_62.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSystemHilbertFunctionEqFinrankConePieceStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupOfEventuallyPolynomialStatement
import Definitions.hex_5d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormOfHomogeneousPrimeKrullDimStatement
import Definitions.hex_48.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyConeIdealEqFieldDegreeStatement
import Definitions.hex_66.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldDegreeLeChowFormDegreeAlgebraicPointStatement
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPointStatement
import Definitions.hex_2b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyMapBaseChangeStatement
import Definitions.hex_5d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeMapRationalFunctionsGenericLinearFormNotMStatement
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeSaturationGenericHyperplaneSectionStatement
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturationStatement
import Definitions.hex_37.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormGenericHyperplaneSectionStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConductorNeZeroFiniteTypeCharZeroStatement
import Definitions.hex_41.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLinearSystemConeAlgebraIffCoeffStatement
import Definitions.hex_14.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupShiftLeStatement
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtendStatement
import Definitions.hex_b4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexPointNormLtOfNotIsUnitStatement
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Theorems.hex_28.hex_61.Thm_GlobalTheory_ConeDeg_X_pow_mul_C_mem
import Theorems.hex_b1.hex_bb.Thm_GlobalTheory_ConeDeg_finiteType_coneAlg
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9f.hex_92.Thm_GlobalTheory_T_exists_conductor_ne_zero_finiteType_charZero
import Theorems.hex_25.hex_3c.Thm_GlobalTheory_T_mem_linearSystemConeAlgebra_iff_coeff
import Theorems.hex_84.hex_a2.Thm_GlobalTheory_T_rankGrowthLimsup_shift_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConeDeg
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt GlobalTheory.DegCmp Filter
open scoped ENNReal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
namespace GlobalTheory.ConeDeg
theorem _root_.solution [CharZero K] [FiniteDimensional K V] (ev : V →ₗ[K] Ω) (D a : ℕ) (ha : 1 ≤ a)
    (S : ℕ → Submodule K Ω) (hS : ∀ k, ∀ t ∈ S k, IsIntDeg ev (a * k) t ∧ IsRatio ev (a * k) t) :
    growth D (fun k => Cardinal.toENat (Module.rank K (S k))) ≤ growth D (fun k => hilb ev (a * k)) := by
  have := finiteType_coneAlg ev
  obtain ⟨c, hc, H⟩ := GlobalTheory.T.exists_conductor_ne_zero_finiteType_charZero K (coneAlg ev) (Polynomial Ω) Subtype.val_injective
  obtain ⟨e, he⟩ : ∃ e, (c : Polynomial Ω).coeff e ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (Subtype.ext (Polynomial.ext h))
  have hce := (GlobalTheory.T.mem_linearSystemConeAlgebra_iff_coeff K V Ω ev _).1 c.2 e
  refine le_trans ?_ (GlobalTheory.T.rankGrowthLimsup_shift_le D e fun k => hilb ev (a * k))
  refine limsup_le_limsup (Eventually.of_forall fun k => ENNReal.div_le_div_right (mul_le_mul_right
    (ENat.toENNReal_le.2 (Cardinal.toENat.monotone' ?_)) _) _)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  have key : ∀ t ∈ S k, (c : Polynomial Ω).coeff e ^ (1 + a) * t ∈
      ((LinearMap.range ev) ^ ((1 + a) * (k + e)) : Submodule K Ω) := fun t ht => by
    obtain ⟨h1, n, h, h2, h3, h4⟩ := hS k t ht
    obtain ⟨s, hs⟩ := H _ h1 ⟨⟨_, X_pow_mul_C_mem ev h2⟩, ⟨_, X_pow_mul_C_mem ev h4⟩,
      fun h0 => mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.C_ne_zero.2 h3)
        (congrArg Subtype.val h0), by
        change Polynomial.X ^ n * Polynomial.C h * _ = Polynomial.X ^ _ * Polynomial.C (t * h)
        rw [map_mul, pow_add]; ring⟩
    have h5 := (GlobalTheory.T.mem_linearSystemConeAlgebra_iff_coeff K V Ω ev _).1 s.2 (e + (1 + a) * k)
    have hs' : (s : Polynomial Ω) = (c : Polynomial Ω) * (Polynomial.X ^ ((1 + a) * k) * Polynomial.C t) := hs.symm
    rw [hs', ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow] at h5
    have h6 := Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hce a) h5
    rw [← pow_mul, ← pow_add] at h6
    rw [show (1 + a) * (k + e) = e * a + (e + (1 + a) * k) by ring, pow_add _ 1 a, pow_one, mul_comm _ (_ ^ a), mul_assoc]
    exact h6
  refine LinearMap.rank_le_of_injective
    ((LinearMap.mulLeft K ((c : Polynomial Ω).coeff e ^ (1 + a))).restrict key) fun x y hxy => ?_
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ he) (congrArg Subtype.val hxy))
end GlobalTheory.ConeDeg
