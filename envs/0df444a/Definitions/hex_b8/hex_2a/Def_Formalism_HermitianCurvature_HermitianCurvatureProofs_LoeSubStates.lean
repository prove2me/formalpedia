-- Prove2me | Definitions.hex_b8.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeSubStates
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeSubStates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:22:36.665729+00:00
-- url     : https://prove2.me/theorems/b82a9421-7fd7-573e-aae7-66cf294d9bf2
-- title:
--   Loe Sub States
-- statement:
--   Definitions and structural lemmas for Loe Sub States, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LoeSubStates.lean

import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
open Classical
section abstract
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}
end abstract
end
end Formalism.FourierDecayAlt.P.PBL


