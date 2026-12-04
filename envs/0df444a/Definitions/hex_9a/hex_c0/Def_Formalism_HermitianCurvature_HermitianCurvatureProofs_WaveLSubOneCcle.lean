-- Prove2me | Definitions.hex_9a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLSubOneCcle
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLSubOneCcle
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:24.486079+00:00
-- url     : https://prove2.me/theorems/9ac04683-cf9e-536d-902a-73e48697167a
-- title:
--   Wave LSub One Ccle
-- statement:
--   Definitions and structural lemmas for Wave LSub One Ccle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WaveLSubOneCcle.lean

import Definitions.hex_e6.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormExpMulISubOne
import Definitions.hex_ab.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormLetterScal
import Definitions.hex_53.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffForm
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section one
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end one
end Formalism.FourierDecayAlt.P.StandardPairingDecay


