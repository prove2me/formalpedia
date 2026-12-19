-- Prove2me | solution 1 for UpperTheory.V.Pr.galEmb_mem_Ine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:06:22.160795+00:00
-- url     : https://prove2.me/submissions/c923d926-5b0a-47d2-bcaa-3e12794df79a

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Pr
variable {k E Ω : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Field Ω] [Algebra k Ω] [Algebra E Ω] [Algebra k E]
  [IsScalarTower k E Ω]
namespace UpperTheory.V.Pr
theorem _root_.solution (A : ValuationSubring Ω) (g : G E Ω) : galEmb k E Ω g ∈ Ine (F := k) A ↔ g ∈ Ine (F := E) A := Iff.rfl
end UpperTheory.V.Pr
