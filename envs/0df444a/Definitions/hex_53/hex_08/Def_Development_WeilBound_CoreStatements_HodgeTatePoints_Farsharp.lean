-- Prove2me | Definitions.hex_53.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Farsharp
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_Farsharp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:23:24.959251+00:00
-- url     : https://prove2.me/theorems/530882e3-c1cb-5752-9e12-800e83cf0173
-- title:
--   Farsharp
-- statement:
--   Definitions and structural lemmas for Farsharp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Farsharp.lean

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
import Definitions.hex_bd.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpA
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
namespace PositivityTheory.HtPt.Farsharp
variable (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
  (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O)
  (hp : v (p : C) < 1)
end PositivityTheory.HtPt.Farsharp


