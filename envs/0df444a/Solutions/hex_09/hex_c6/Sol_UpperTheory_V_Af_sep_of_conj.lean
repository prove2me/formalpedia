-- Prove2me | solution 1 for UpperTheory.V.Af.sep_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:20:37.567293+00:00
-- url     : https://prove2.me/submissions/7f30c568-07d8-44bd-a5c6-5752d931bd7e

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_15.hex_f9.Thm_UpperTheory_V_Af_Sep_trans
import Theorems.hex_18.hex_8f.Thm_UpperTheory_V_Af_IsConjBy_sep
import Theorems.hex_3e.hex_fa.Thm_UpperTheory_V_Af_IsFinComp_sep
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution {π π' : CuspSub E a} {τ τ' : SmIrr (GL (Fin a) (Af E))} {σ : ℂ ≃+* ℂ} (h : IsFinComp π τ)
    (h' : IsFinComp π' τ') (hc : IsConjBy σ τ τ') : Sep σ π.finPart π'.finPart ∧ Sep σ.symm π'.finPart π.finPart :=
  ⟨(h.sep.1.trans hc.sep.1).trans h'.sep.2, (h'.sep.1.trans hc.sep.2).trans h.sep.2⟩
end UpperTheory.V.Af
