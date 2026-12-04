-- Prove2me | Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:44:32.186591+00:00
-- url     : https://prove2.me/theorems/981110a9-1d8f-5df7-a752-93ff9f559ddf
-- title:
--   GNConj Transpose
-- statement:
--   Definitions and structural lemmas for GNConj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GNConjTranspose.lean

import Definitions.hex_a2.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixBlockThreeMul
import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section conj
variable {k p ρ : ℕ}
end conj
section gN
variable {k r : ℕ}
end gN
section mid
variable {k p ρ : ℕ}
end mid
section proper
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end proper
end Formalism.FourierDecayAlt.P.PBQ


