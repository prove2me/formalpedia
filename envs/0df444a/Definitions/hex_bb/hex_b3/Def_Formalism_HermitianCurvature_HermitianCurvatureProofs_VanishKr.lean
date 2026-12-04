-- Prove2me | Definitions.hex_bb.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishKr
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishKr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:33.071946+00:00
-- url     : https://prove2.me/theorems/bbb3758a-7cae-5dc6-9383-3d12956565b4
-- title:
--   Vanish Kr
-- statement:
--   Definitions and structural lemmas for Vanish Kr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VanishKr.lean

import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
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
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end Formalism.FourierDecayAlt.P.PartialBesselProperness


