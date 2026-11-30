-- Prove2me | Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:07:42.853831+00:00
-- url     : https://prove2.me/theorems/7e148d5d-615f-524d-85a4-45bb6fbbd220
-- title:
--   Cut EXMTB
-- statement:
--   Definitions and structural lemmas for Cut EXMTB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMTB.lean

import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
section cd
variable {m : ℕ}
end cd
section wm
variable {n : ℕ}
end wm
end Formalism.FourierDecayAlt.P.CutEXMT


