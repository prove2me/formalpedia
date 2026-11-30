-- Prove2me | Definitions.hex_b4.hex_ad.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussMul
-- name    : Formalism_GaussValuationBounds_GaussValueContraction_GaussMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:48:20.255713+00:00
-- url     : https://prove2.me/theorems/b4adad51-0cb8-5d2d-a41b-52fff8bcb06c
-- title:
--   Gauss Mul
-- statement:
--   Definitions and structural lemmas for Gauss Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/GaussMul.lean

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.NOK
open scoped ENNReal
open IsDiscreteValuationRing
section GaussMulAux
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def gaussTerm (x : ℝ) (f : PowerSeries O) (n : ℕ) : ℝ≥0∞ :=
  ((addVal O (PowerSeries.coeff n f) : ℕ∞) : ℝ≥0∞) + ENNReal.ofReal (x * n)
end GaussMulAux
end Formalism.NOK


