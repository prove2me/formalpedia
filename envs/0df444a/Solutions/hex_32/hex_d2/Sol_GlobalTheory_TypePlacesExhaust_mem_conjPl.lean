-- Prove2me | solution 1 for GlobalTheory.TypePlacesExhaust.mem_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:33:15.977857+00:00
-- url     : https://prove2.me/submissions/7f91e466-77d5-49fa-81dd-3677cd42d448

import Mathlib
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_5e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqPlGwOrIsConjPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TypePlacesExhaust
variable {R : Ranks} (H : Host R)
variable {H}
namespace GlobalTheory.TypePlacesExhaust
theorem _root_.solution (w : HeightOneSpectrum (𝓞 H.E)) (y : 𝓞 H.E) :
    y ∈ (conjPl H w).asIdeal ↔ (cInt H).symm y ∈ w.asIdeal := Iff.rfl
end GlobalTheory.TypePlacesExhaust
