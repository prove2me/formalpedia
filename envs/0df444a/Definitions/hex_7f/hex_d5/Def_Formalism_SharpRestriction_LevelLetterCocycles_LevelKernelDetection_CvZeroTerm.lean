-- Prove2me | Definitions.hex_7f.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:12:32.508322+00:00
-- url     : https://prove2.me/theorems/7fd5692e-4a24-4651-99f5-a783337ce24e
-- title:
--   Cv Zero Term
-- statement:
--   Definitions and structural lemmas for Cv Zero Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
open PowerSeries
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def cv (f : PowerSeries R) (g : ℤ → M) (k : ℤ) : M := ∑ᶠ j : ℕ, coeff j f • g (k - j)
end Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
namespace Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
open PowerSeries
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]
end Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt


