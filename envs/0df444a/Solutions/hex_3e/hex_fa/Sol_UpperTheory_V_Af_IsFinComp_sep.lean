-- Prove2me | solution 1 for UpperTheory.V.Af.IsFinComp.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:47:24.566962+00:00
-- url     : https://prove2.me/submissions/90544f1f-2fd2-453a-9a56-25e2ba304dce

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_ed.hex_01.Thm_UpperTheory_V_Af_Sep_of_irred
import Theorems.hex_8b.hex_b9.Thm_UpperTheory_V_Af_Sep_of_isotypic
import Theorems.hex_cf.hex_e3.Thm_UpperTheory_V_Af_IsFinComp_iSup_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Af
namespace IsFinComp
theorem _root_.solution {π : CuspSub E a} {τ : SmIrr (GL (Fin a) (Af E))} (h : IsFinComp π τ) :
    Sep (RingEquiv.refl ℂ) π.finPart τ.ρ ∧ Sep (RingEquiv.refl ℂ) τ.ρ π.finPart :=
  ⟨.of_isotypic τ.irred h.iSup_range, by
    obtain ⟨f, h0, hf⟩ := h
    exact .of_irred τ.irred f h0 hf⟩
end IsFinComp
end UpperTheory.V.Af
