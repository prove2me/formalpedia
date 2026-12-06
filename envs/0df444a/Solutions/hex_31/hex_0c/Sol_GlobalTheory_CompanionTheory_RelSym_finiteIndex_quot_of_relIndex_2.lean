-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RelSym.finiteIndex_quot_of_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:21.36922+00:00
-- url     : https://prove2.me/submissions/52d44d49-c7f5-44f9-873b-bf3e7aff8cd4

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
open scoped commutatorElement
variable {G : Type*} [Group G]
namespace GlobalTheory.CompanionTheory.RelSym
theorem _root_.solution {K I : Subgroup G} [K.Normal] (hKI : K ≤ I)
    (hfin : K.relIndex I ≠ 0) : Finite ↥(I.map (QuotientGroup.mk' K)) := by
  have : (K.subgroupOf I).FiniteIndex := ⟨hfin⟩
  have hf : Finite (↥I ⧸ K.subgroupOf I) := Subgroup.finite_quotient_of_finiteIndex
  let f : (↥I ⧸ K.subgroupOf I) → ↥(I.map (QuotientGroup.mk' K)) :=
    Quotient.lift (fun i : ↥I => (⟨QuotientGroup.mk' K i.1, i.1, i.2, rfl⟩ : ↥(I.map (QuotientGroup.mk' K))))
      (by
        intro a b hab
        have hab' := QuotientGroup.leftRel_apply.mp hab
        apply Subtype.ext
        show (QuotientGroup.mk a.1 : G ⧸ K) = QuotientGroup.mk b.1
        rw [QuotientGroup.eq]
        exact hab')
  refine Finite.of_surjective f ?_
  rintro ⟨_, i, hi, rfl⟩
  exact ⟨QuotientGroup.mk ⟨i, hi⟩, rfl⟩
end GlobalTheory.CompanionTheory.RelSym
