-- Prove2me | solution 1 for GlobalTheory.TwistChoice.Records.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:40.442369+00:00
-- url     : https://prove2.me/submissions/cd3381ec-e917-4839-8091-f9cc4f4aa885

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
namespace GlobalTheory.TwistChoice
namespace Records
theorem _root_.solution {C : NChoice D} {I : TwIn D} {t : TwPl D → TwPack D} {sd : D.what₂.places.Pl → Bool}
    (hC : Records C t sd) (h : GoodData I t sd) : TwConjAt D C ∧ TwGoodAt D C I := by
  refine ⟨fun w hw => ⟨?_, fun hne => ?_⟩, fun w hw => ?_⟩
  · exact (hC (TwPl.conj ⟨w, hw⟩)).1.trans ((h ⟨w, hw⟩).2.1.trans (hC ⟨w, hw⟩).1.symm)
  · exact (hC (TwPl.conj ⟨w, hw⟩)).2.trans (((h ⟨w, hw⟩).2.2.1 hne).trans (congrArg _ (hC ⟨w, hw⟩).2.symm))
  · have h1 := (h ⟨w, hw⟩).2.2.2
    rw [← (hC ⟨w, hw⟩).1] at h1
    exact h1
end Records
end GlobalTheory.TwistChoice
