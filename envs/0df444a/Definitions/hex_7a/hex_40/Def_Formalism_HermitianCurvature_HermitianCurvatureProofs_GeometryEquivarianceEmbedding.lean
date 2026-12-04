-- Prove2me | Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:27:23.850994+00:00
-- url     : https://prove2.me/theorems/7a4061a8-0c8d-5eeb-848b-21fe2679f4fe
-- title:
--   Geometry Equivariance Embedding
-- statement:
--   Definitions and structural lemmas for Geometry Equivariance Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GeometryEquivarianceEmbedding.lean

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
namespace S3
variable {k r : ℕ}
def Fsp (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) :=
  Submodule.span ℂ (Set.range (fvec k r z))
end S3
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom


