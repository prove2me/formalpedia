-- Prove2me | Definitions.hex_b5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLPlanAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_TLPlanAsm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:24:07.432146+00:00
-- url     : https://prove2.me/theorems/b51b3dbb-e833-5a8e-9889-80e1932091ed
-- title:
--   TLPlan Asm
-- statement:
--   Definitions and structural lemmas for TLPlan Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLPlanAsm.lean

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.TL
open Finset MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Classical
def P0 : M.Par := ⟨2, 1, 1, 1, fun i => if i = 0 then -2 else if i = 1 then 1 / 2 else -1 / 2,
  fun i => if i = 0 then 2 else if i = 1 then 1 / 2 else -1 / 2⟩
end
end Formalism.FourierDecayAlt.TL


