-- Prove2me | solution 1 for GlobalTheory.Cut.Check.ccOff_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:34.155499+00:00
-- url     : https://prove2.me/submissions/9d0cbe7a-f1ca-4915-9867-800cef0d2d89

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Theorems.hex_8e.hex_7f.Thm_GlobalTheory_Cut_Check_mem_ccOff_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Check
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc)
namespace GlobalTheory.Cut.Check
theorem _root_.solution {Xs : Set (D.nd.X i)} (h : ∀ x ∈ Xs, x ∈ D.nd.Z i) (π : D.nd.X i) : ccOff i Xs π = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact mem_ccOff_of i (f := 1) (one_mem _) fun x hx hz => absurd (h x hx) hz
end GlobalTheory.Cut.Check
