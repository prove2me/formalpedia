-- Prove2me | Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:43:10.703182+00:00
-- url     : https://prove2.me/theorems/b47e6e98-613d-5681-94a8-16b8cd357745
-- title:
--   Adjugate Block Single Last Column
-- statement:
--   Definitions and structural lemmas for Adjugate Block Single Last Column, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
section blocks
end blocks
section zhat
variable {k j : ℕ}
end zhat
section lift
variable {k j : ℕ}
end lift
section frame
variable {k j : ℕ}
@[reducible] def uniqueFinZeroSucc : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
attribute [local instance] uniqueFinZeroSucc
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end frame
end Formalism.FourierDecayAlt.P.PBM


