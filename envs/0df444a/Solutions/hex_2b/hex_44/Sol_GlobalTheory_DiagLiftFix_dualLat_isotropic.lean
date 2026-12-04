-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.dualLat_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:12:15.587933+00:00
-- url     : https://prove2.me/submissions/2c61b862-1e25-443a-bec2-3110804bee20

import Mathlib
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DiagonalPaddingLift
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Theorems.hex_a8.hex_96.Thm_GlobalTheory_DiagLiftFix_half_smul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_PlaceModel_symplO_add_left
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiagLiftFix
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {a : AE D} {Λ : AddSubgroup (WO S T)}
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution (ha : a * a = a) {u w : WO S T} (hu : u ∈ dualLat ψ a Λ) (hw : w ∈ dualLat ψ a Λ) :
    ψ (symplO S T u w) = 1 := by
  have hu' : a • u ∈ Λ ∧ (∀ v ∈ Λ, IsHalf a v → ψ (symplO S T v u) = 1) ∧ (a + cA D a) • u = u := hu
  have hw' : a • w ∈ Λ ∧ (∀ v ∈ Λ, IsHalf a v → ψ (symplO S T v w) = 1) ∧ (a + cA D a) • w = w := hw
  have h1 : ψ (symplO S T (a • u) w) = 1 := hw'.2.1 _ hu'.1 (half_smul ha u)
  have h2 : ψ (symplO S T (a • w) u) = 1 := hu'.2.1 _ hw'.1 (half_smul ha w)
  have key : symplO S T u w = symplO S T (a • u) w + -symplO S T (a • w) u := by
    conv_lhs => rw [← hu'.2.2]
    rw [add_smul, symplO_add_left, symplO_skew S T w (cA D a • u), ← symplO_smul S T a w u]
  rw [key, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, h1, h2, inv_one, mul_one]
end GlobalTheory.DiagLiftFix
