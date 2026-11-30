-- Prove2me | Definitions.hex_0e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRTwO
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRTwO
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:32:01.897255+00:00
-- url     : https://prove2.me/theorems/0ea0234e-1497-59eb-9c3f-d2903eb39aa3
-- title:
--   Continuous RTw O
-- statement:
--   Definitions and structural lemmas for Continuous RTw O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousRTwO.lean

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Classical
noncomputable section
namespace GlobalTheory.TwistPotCrys
section
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
end
end GlobalTheory.TwistPotCrys
end


