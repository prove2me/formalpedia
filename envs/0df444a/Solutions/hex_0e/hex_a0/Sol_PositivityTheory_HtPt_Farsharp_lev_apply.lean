-- Prove2me | solution 1 for PositivityTheory.HtPt.Farsharp.lev_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:27.595739+00:00
-- url     : https://prove2.me/submissions/0e9faae0-e4ed-4cd8-80b3-730a7ab1c977

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_e1.hex_56.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Farsharp
variable {p : ℕ} {O : Type} [CommRing O]
namespace PositivityTheory.HtPt.Farsharp
theorem _root_.solution (G : PDivGroup p O) (n : ℕ) (w : G.omega) : lev G n w = w.1 n := rfl
end PositivityTheory.HtPt.Farsharp
