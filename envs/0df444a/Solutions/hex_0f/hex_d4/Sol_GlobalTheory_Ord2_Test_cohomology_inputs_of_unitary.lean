-- Prove2me | solution 1 for GlobalTheory.Ord2.Test.cohomology_inputs_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:51:27.240484+00:00
-- url     : https://prove2.me/submissions/b311d97d-9cda-4ce8-8333-a5afad409230

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_88.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoStmt
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CohomologyInputsOfUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Test
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.Test
theorem _root_.solution (h : U3.Inp) : Inp0 :=
  { h.toCohInp with
    lemM := h.lemM, lemM' := h.lemM', lemP := h.lemP, adK := h.adK, adQ := h.adQ, newAut := h.newAut,
    number := h.number }
end GlobalTheory.Ord2.Test
