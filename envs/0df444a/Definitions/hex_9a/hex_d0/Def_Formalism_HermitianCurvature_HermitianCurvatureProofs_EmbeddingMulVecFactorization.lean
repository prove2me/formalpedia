-- Prove2me | Definitions.hex_9a.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMulVecFactorization
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMulVecFactorization
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:02.174182+00:00
-- url     : https://prove2.me/theorems/9ad02459-39a0-5e3c-a54d-5e39dae808e9
-- title:
--   Embedding Mul Vec Factorization
-- statement:
--   Definitions and structural lemmas for Embedding Mul Vec Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbeddingMulVecFactorization.lean

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace S5
variable {k r : ℕ}
end S5
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom


