-- Prove2me | Definitions.hex_bd.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAssemble
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAssemble
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:53:58.747214+00:00
-- url     : https://prove2.me/theorems/bdc91d1d-ea4a-576b-a4e4-b411a0d7b394
-- title:
--   Cut JASSn Geom Assemble
-- statement:
--   Definitions and structural lemmas for Cut JASSn Geom Assemble, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAssemble.lean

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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
open scoped ComplexConjugate Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom


