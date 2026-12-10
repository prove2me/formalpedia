-- Prove2me | solution 1 for GlobalTheory.LocM.KF.exists_unit_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:28.669707+00:00
-- url     : https://prove2.me/submissions/44f8f0ef-9a4b-47ab-9db5-7ce7fc14eb94

import Mathlib
import Definitions.hex_94.hex_62.Def_Formalism_LocalToGlobal_LatticeGeometry_AmpleOnAbelianBase
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ChiGen
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorial
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamUnit
import Definitions.hex_84.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FamHomogOfHomog
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorialStatement
import Definitions.hex_17.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaPowAndDegree
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NonemptyRingHomComplex
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicHolds
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaAndKeyCore
import Definitions.hex_c9.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaSqMulSqrtEtaSq
import Theorems.hex_d0.hex_5f.Thm_GlobalTheory_LocM_IsKF_famUnit
import Theorems.hex_18.hex_8b.Thm_GlobalTheory_KeyFamUnit_famUnit
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyPow GlobalTheory.KeyCl
noncomputable section
open GlobalTheory GlobalTheory.LocM
open GlobalTheory.LocM.KF
variable {g c : ℕ} (kf : KF g c)
namespace GlobalTheory.LocM.KF
theorem _root_.solution (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S] [CharZero S]
    (y : KeyIn S) : ∃ u : Sˣ, IsValue kf.coef y (u : S) := by
  obtain ⟨u, hu⟩ := kf.isKF.famUnit S y
  refine ⟨u⁻¹, fun K _ _ f x hx => ?_⟩
  rw [coef, Units.val_inv_eq_inv_val, hu K f x hx]
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.mul_inv, map_one])
end GlobalTheory.LocM.KF
