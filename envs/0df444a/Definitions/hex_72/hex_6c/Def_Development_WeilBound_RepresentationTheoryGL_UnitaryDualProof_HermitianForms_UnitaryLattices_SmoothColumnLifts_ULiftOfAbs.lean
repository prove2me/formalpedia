-- Prove2me | Definitions.hex_72.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_ULiftOfAbs
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_ULiftOfAbs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:42:40.869409+00:00
-- url     : https://prove2.me/theorems/726c2617-01a9-53eb-9237-44074191904c
-- title:
--   ULift Of Abs
-- statement:
--   Definitions and structural lemmas for ULift Of Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/ULiftOfAbs.lean

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_d4.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_SmoothCol
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
namespace PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.RgUd.Form.U.Lift2


