-- Prove2me | solution 1 for Formalism.L2.SG.HCReprodM.finsetSup_kstable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:44:11.501135+00:00
-- url     : https://prove2.me/submissions/dfe653df-cfa1-4fc6-aaf7-13f288a57074

import Mathlib
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.BridgeCPX
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HCReprodM
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace Formalism.L2.SG.HCReprodM
theorem _root_.solution (s : Finset (Submodule ℂ H))
    (hs : ∀ S ∈ s, FiniteDimensional ℂ S ∧ IsKStableOn ε σ S) :
    FiniteDimensional ℂ ↥(s.sup (id : Submodule ℂ H → Submodule ℂ H)) ∧
      IsKStableOn ε σ (s.sup (id : Submodule ℂ H → Submodule ℂ H)) := by
  unfold IsKStableOn at hs ⊢
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    refine ⟨inferInstance, fun g _ v hv => ?_⟩
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  · intro a s _ ih hs
    have h1 := hs a (Finset.mem_insert_self a s)
    have h2 := ih (fun S hS => hs S (Finset.mem_insert_of_mem hS))
    rw [Finset.sup_insert]
    refine ⟨?_, ?_⟩
    · haveI := h1.1
      haveI := h2.1
      show FiniteDimensional ℂ ↥(a ⊔ s.sup (id : Submodule ℂ H → Submodule ℂ H))
      infer_instance
    · intro g hg v hv
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.add_mem_sup (h1.2 g hg y hy) (h2.2 g hg z hz)
end Formalism.L2.SG.HCReprodM
