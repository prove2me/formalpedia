-- Prove2me | Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:43:08.921262+00:00
-- url     : https://prove2.me/theorems/415bf4e9-7cd0-5028-85b3-fc40c4a18bd0
-- title:
--   Compact Coefficient Append
-- statement:
--   Definitions and structural lemmas for Compact Coefficient Append, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactCoefficientAppend.lean

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.PBJ
section lev0
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
end lev0
end Formalism.FourierDecayAlt.P.PBM


