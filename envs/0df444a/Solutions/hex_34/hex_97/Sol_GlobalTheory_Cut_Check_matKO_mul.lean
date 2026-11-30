-- Prove2me | solution 1 for GlobalTheory.Cut.Check.matKO_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:31:12.143832+00:00
-- url     : https://prove2.me/submissions/fed482d1-f9b9-4ca7-b183-78bf325cce89

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Theorems.hex_15.hex_b6.Thm_GlobalTheory_Cut_Check_matKO_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
variable {O : Type} [CommRing O] [IsDomain O] {k : ℕ}
namespace GlobalTheory.Cut.Check
theorem _root_.solution (A B : Matrix (Fin k) (Fin k) O) (x : KOG O k) :
    matKO (A * B) x = matKO A (matKO B x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => rw [matKO_mk, matKO_mk, matKO_mk, Matrix.mulVec_mulVec, Matrix.map_mul]
end GlobalTheory.Cut.Check
