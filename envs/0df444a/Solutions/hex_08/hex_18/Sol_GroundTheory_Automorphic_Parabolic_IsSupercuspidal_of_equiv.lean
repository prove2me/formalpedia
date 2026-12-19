-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.IsSupercuspidal.of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:33:47.945295+00:00
-- url     : https://prove2.me/submissions/5013fdbe-dfb2-4515-8e60-b6bbc109e5cb

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_bb.hex_bc.Def_GroundTheory_AutomorphicForms_L2LocalComponents_LocalComponents
import Theorems.hex_71.hex_17.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_mk
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (GL (Fin n) F) V} {π' : Representation ℂ (GL (Fin n) F) V'}
namespace GroundTheory.Automorphic.Parabolic
namespace IsSupercuspidal
theorem _root_.solution (h : IsSupercuspidal π) (e : π.Equiv π') : IsSupercuspidal π' := by
  intro γ hγ
  haveI := h γ hγ
  have hsurj : Function.Surjective (jacquetMap F n γ e.toIntertwiningMap) := by
    intro x
    obtain ⟨a, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
    refine ⟨Representation.Coinvariants.mk _ (e.toLinearEquiv.symm a), ?_⟩
    rw [jacquetMap_mk]
    congr 1
    exact e.toLinearEquiv.apply_symm_apply a
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  rw [Subsingleton.elim a b]
end IsSupercuspidal
end GroundTheory.Automorphic.Parabolic
