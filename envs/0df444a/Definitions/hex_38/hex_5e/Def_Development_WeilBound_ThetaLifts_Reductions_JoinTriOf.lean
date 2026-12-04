-- Prove2me | Definitions.hex_38.hex_5e.Def_Development_WeilBound_ThetaLifts_Reductions_JoinTriOf
-- name    : Development_WeilBound_ThetaLifts_Reductions_JoinTriOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:48:47.188187+00:00
-- url     : https://prove2.me/theorems/385eefbf-0de8-5393-b0d6-2ed53695194a
-- title:
--   Join Tri Of
-- statement:
--   Definitions and structural lemmas for Join Tri Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/JoinTriOf.lean

import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
import Definitions.hex_e2.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_LocalPoly
import Definitions.hex_da.hex_93.Def_Development_WeilBound_ThetaLifts_Reductions_TensJoin
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKR.Join
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK PiTensorProduct
open PositivityTheory.ThKF.Unit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.ThKR.Join
end


