-- Prove2me | solution 1 for GlobalTheory.UnipFlagCore.fam_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:22.321568+00:00
-- url     : https://prove2.me/submissions/a192c3a2-6117-40ac-9482-239f2b2abe8d

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_7d.hex_d6.Thm_Formalism_LFunctionChainParameters_characterSumData_PB_ortho
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
variable {S : Type} [Ring S] {st : S →+ S}
variable {ι : Type} [Fintype ι] (ε : ι → S) (w : ι → ℤ)
variable {ε w}
variable {κ : Type} [Fintype κ]
namespace GlobalTheory.UnipFlagCore
theorem _root_.solution (hm : ∀ x y, st (x * y) = st y * st x) {u : κ → S} (hu : OrthogonalIdempotents u)
    (h13 : ∀ i j, u i * st (u j) = 0) (h31 : ∀ i j, st (u i) * u j = 0) : CompleteOrthogonalIdempotents (fam st u) := by
  refine CompleteOrthogonalIdempotents.option ⟨?_, ?_⟩
  · rintro (j | j)
    · exact hu.idem j
    · exact (hm _ _).symm.trans (congrArg st (hu.idem j).eq)
  · rintro (i | i) (j | j) hij
    · exact hu.ortho fun e => hij (congrArg _ e)
    · exact h13 i j
    · exact h31 i j
    · refine (hm _ _).symm.trans ?_
      rw [hu.ortho (fun e => hij (congrArg _ e.symm)), map_zero]
end GlobalTheory.UnipFlagCore
