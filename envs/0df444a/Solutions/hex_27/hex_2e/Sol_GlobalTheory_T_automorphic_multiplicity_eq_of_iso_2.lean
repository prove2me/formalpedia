-- Prove2me | solution 2 for GlobalTheory.T.automorphic_multiplicity_eq_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:34.389495+00:00
-- url     : https://prove2.me/submissions/505abc55-d7a3-4d7a-9d0a-b4b6b6c68341

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicMultiplicityEqOfIso
import Mathlib
import Definitions.hex_da.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfOfNodupAlg
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicMultiplicityEqOfIsoStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_13.hex_d7.Thm_GlobalTheory_MultIso_mult_eq_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (π π' : NG.AutRep L n),
    π.Iso π' → π.mult = π'.mult := by
  first | exact @GlobalTheory.MultIso.mult_eq_of_iso | exact GlobalTheory.MultIso.mult_eq_of_iso | (intros; apply GlobalTheory.MultIso.mult_eq_of_iso <;> assumption)
end _root_.GlobalTheory.T
