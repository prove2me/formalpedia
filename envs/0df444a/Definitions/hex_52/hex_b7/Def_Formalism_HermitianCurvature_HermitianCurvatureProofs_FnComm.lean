-- Prove2me | Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:22:19.838952+00:00
-- url     : https://prove2.me/theorems/52b7111a-ba38-4bb9-9a58-07150315d6ce
-- title:
--   Fn Comm
-- statement:
--   Definitions and structural lemmas for Fn Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FnComm.lean

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {L : LevelData A r} {st : Start A}
end
end Formalism.FourierDecayAlt.TL


