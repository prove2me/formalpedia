-- Prove2me | solution 1 for GlobalTheory.GKPort.Closure.admissibleClosure_gKSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:05:23.695942+00:00
-- url     : https://prove2.me/submissions/b8a5d73c-a5a7-4887-94b3-1bb682748815

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_69.hex_72.Thm_GlobalTheory_GKPort_Closure_isURepOn_Kset
import Theorems.hex_8f.hex_45.Thm_GlobalTheory_GKPort_Closure_kType_exists
import Theorems.hex_ca.hex_87.Thm_GlobalTheory_GKPort_Closure_le_iSup_vIso
import Theorems.hex_5d.hex_9f.Thm_GlobalTheory_GKPort_Closure_mem_of_mem_closure
import Theorems.hex_94.hex_8e.Thm_GlobalTheory_GKPort_Closure_rep_mem_closure_of_vIso
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GKPort GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem solution : GlobalTheory.Published.AdmissibleClosure := by
  intro n ε H _ _ _ σ hU V hV hA
  refine ⟨fun g hg w hw => ?_, fun w hw hk => mem_of_mem_closure hU hV hA hw hk⟩
  have hgen : ∀ v ∈ V, σ g v ∈ V.topologicalClosure := by
    intro v hv
    refine Submodule.iSup_induction (vIso ε σ V) (motive := fun v => σ g v ∈ V.topologicalClosure)
      (le_iSup_vIso (isURepOn_Kset hU) (kType_exists hU) hV hv)
      (fun Λ y hy => rep_mem_closure_of_vIso hU hV hA Λ hg hy) (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  have hw' : w ∈ closure (V : Set H) := by rwa [← Submodule.topologicalClosure_coe]
  have := map_mem_closure (σ g).continuous hw' (t := (V.topologicalClosure : Set H)) hgen
  rwa [(Submodule.isClosed_topologicalClosure V).closure_eq] at this
