-- Prove2me | Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
-- name    : Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:21:36.524279+00:00
-- url     : https://prove2.me/theorems/faf053d1-8e7a-4f00-a599-0acde428e11c
-- title:
--   Data LPa
-- statement:
--   Definitions and structural lemmas for Data LPa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPa.lean

import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
section CC
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]
def ccL (σ : Type) : MvPolynomial σ K →ₗ[K] K := lcoeff K 0
def ccInt (σ : Type) : Submodule R (MvPolynomial σ K) :=
  (LinearMap.range (Algebra.linearMap R K)).comap ((ccL K σ).restrictScalars R)
end CC
end Formalism.MainNotions.G.Inhab
end


