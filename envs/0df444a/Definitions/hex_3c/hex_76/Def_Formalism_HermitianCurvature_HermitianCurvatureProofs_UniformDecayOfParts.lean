-- Prove2me | Definitions.hex_3c.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_UniformDecayOfParts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:32:52.238496+00:00
-- url     : https://prove2.me/theorems/3c76526e-f494-54d5-880a-3313e02417d9
-- title:
--   Uniform Decay Of Parts
-- statement:
--   Definitions and structural lemmas for Uniform Decay Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UniformDecayOfParts.lean

import Definitions.hex_46.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormFsvSubOnePow
import Definitions.hex_b2.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDifferenceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBO
open Formalism.FourierDecayAlt
def DecayUnifOfParts : Prop := KB.RadHead → KB.HeadTop → WaveDiffForm → DecayUnif
def DecayUnifOfHeads : Prop := KB.RadHead → KB.HeadTop → DecayUnif
end Formalism.FourierDecayAlt.P.PBO


