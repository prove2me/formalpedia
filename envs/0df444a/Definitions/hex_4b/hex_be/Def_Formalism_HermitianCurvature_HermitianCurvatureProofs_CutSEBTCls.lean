-- Prove2me | Definitions.hex_4b.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEBTCls
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEBTCls
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T06:40:16.572883+00:00
-- url     : https://prove2.me/theorems/4bbe2d79-4c2a-5a40-b899-0982112d4779
-- title:
--   Cut SEBTCls
-- statement:
--   Definitions and structural lemmas for Cut SEBTCls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEBTCls.lean

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
section BTClsPf
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end BTClsPf
end Formalism.FourierDecayAlt.P.CutSE


