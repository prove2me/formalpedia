-- Prove2me | Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:21:11.663847+00:00
-- url     : https://prove2.me/theorems/09fe6782-c4d6-5fb3-8ef1-c3d1a53a3757
-- title:
--   Cut NFId Pair Ptw
-- statement:
--   Definitions and structural lemmas for Cut NFId Pair Ptw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPairPtw.lean

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section place
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end place
end
end Formalism.FourierDecayAlt.P.CutBP


