-- Prove2me | Definitions.hex_c2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedWeierstrassCurveTransformCoefficientsW
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedWeierstrassCurveTransformCoefficientsW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:59.602965+00:00
-- url     : https://prove2.me/theorems/c25c7a95-e4b7-4090-bc1f-08e1b4765123
-- title:
--   Unramified Weierstrass Curve Transform Coefficients W
-- statement:
--   Definitions and structural lemmas for Unramified Weierstrass Curve Transform Coefficients W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedWeierstrassCurveTransformCoefficientsW.lean

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureRootsOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoefWfUnram
open Formalism.MainNotions.GL3Theta
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.CoefWfUnram


