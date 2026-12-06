-- Prove2me | solution 2 for GlobalTheory.T.baseChange_thetaLiftSatakeParameter_eq_add_segment
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:35:38.232905+00:00
-- url     : https://prove2.me/submissions/c5acb33d-474e-4a8c-bfac-af8c7036f6b8

import Mathlib
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegment
import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_e1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseChangeThetaLiftSatakeParameterEqAddSegmentStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3e.hex_25.Thm_GlobalTheory_SphTheta_bcParam_liftPar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℂˣ) (n n' : ℕ), n ≤ n' → ∀ α : Fin (n / 2) → ℂˣ, (bcParam n' (liftPar q n n' α)).map (fun x => ((-1 : ℂˣ) ^ n)⁻¹ * x) = (bcParam n α).map (fun x => ((-1 : ℂˣ) ^ n')⁻¹ * x) + str q ((n' : ℤ) - n) := by
  first | exact @GlobalTheory.SphTheta.bcParam_liftPar | exact GlobalTheory.SphTheta.bcParam_liftPar | (intros; apply GlobalTheory.SphTheta.bcParam_liftPar <;> assumption)
end _root_.GlobalTheory.T
