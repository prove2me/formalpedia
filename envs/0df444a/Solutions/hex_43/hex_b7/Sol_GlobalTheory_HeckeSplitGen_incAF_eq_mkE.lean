-- Prove2me | solution 1 for GlobalTheory.HeckeSplitGen.incAF_eq_mkE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:39:14.408555+00:00
-- url     : https://prove2.me/submissions/f3076953-2b77-422d-93d1-54ed940fc21a

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4f.hex_b1.Thm_Formalism_IndefR_Fin_U1_incl_eq_mkE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSplitGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeckeSplitGen
theorem _root_.solution (δ : E) (α β : F) :
    incAF F E (algebraMap F E α + algebraMap F E β * δ) =
      mkE (F := F) δ (AF F) (algebraMap F (AF F) α) (algebraMap F (AF F) β) :=
  incl_eq_mkE δ (AF F) α β
end GlobalTheory.HeckeSplitGen
