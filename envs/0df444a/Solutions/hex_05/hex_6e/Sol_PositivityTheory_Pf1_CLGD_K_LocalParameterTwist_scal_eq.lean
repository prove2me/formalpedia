-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.LocalParameterTwist.scal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:42:51.928496+00:00
-- url     : https://prove2.me/submissions/7fc7e9ae-7b52-40ec-93db-90d574c4e4f0

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNatCastNotMem
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatakeOfIsLocComp
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleRestrictNormalFiniteIndex
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleOfRestrictNormalFiniteIndex
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_b9.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_LocalParameterTwist
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal
  Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.LocalParameterTwist
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
namespace PositivityTheory.Pf1.CLGD.K.LocalParameterTwist
theorem _root_.solution (q f : ℕ) (s : ℝ) (d : ℤ) (b : ℂˣ) :
    ((((q ^ f : ℕ) : ℂ) ^ ((s : ℝ) : ℂ)) ^ d * (((b ^ f)⁻¹ : ℂˣ) : ℂ) ^ d) =
      (((q : ℂ) ^ ((s : ℝ) : ℂ)) ^ ((f : ℤ) * d) * ((b⁻¹ : ℂˣ) : ℂ) ^ ((f : ℤ) * d)) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : (((q ^ f : ℕ) : ℂ) ^ ((s : ℝ) : ℂ)) = ((q : ℂ) ^ ((s : ℝ) : ℂ)) ^ f := by
    have e0 : ((q ^ f : ℕ) : ℂ) = (((q : ℝ) ^ f : ℝ) : ℂ) := by push_cast; ring
    rw [e0, ← Complex.ofReal_cpow (pow_nonneg hq f), ← Real.rpow_natCast_mul hq, mul_comm,
      Real.rpow_mul_natCast hq, Complex.ofReal_pow, Complex.ofReal_cpow hq, Complex.ofReal_natCast]
  have h2 : (((b ^ f)⁻¹ : ℂˣ) : ℂ) = ((b⁻¹ : ℂˣ) : ℂ) ^ f := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [h1, h2, ← zpow_natCast ((q : ℂ) ^ ((s : ℝ) : ℂ)), ← zpow_natCast ((b⁻¹ : ℂˣ) : ℂ), ← zpow_mul, ← zpow_mul]
end PositivityTheory.Pf1.CLGD.K.LocalParameterTwist
