-- Prove2me | solution 1 for GlobalTheory.ExtRep.exists_proj_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:43.893546+00:00
-- url     : https://prove2.me/submissions/9221ecea-befa-444b-9837-f6a4e0b195ca

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalNegativeSets
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_e0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsKStableOfMemLowKSub
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtremalUnitVectorSameHighestImage
import Theorems.hex_cc.hex_8a.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_comm_of_stable
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_9c.hex_86.Thm_GlobalTheory_LowKProj_comm_of_stable
import Theorems.hex_79.hex_c9.Thm_GlobalTheory_LowKProj_exists_proj
import Theorems.hex_58.hex_a4.Thm_GlobalTheory_LowKProj_inner_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.IndefR.FWT Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ExtRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.ExtRep
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (hU : IsKStableOn ε σ U) :
    ∃ E : H →L[ℂ] H, IsOrthProjOnto E U ∧ ∀ k ∈ Formalism.REAL.Kset ε, ∀ x, E (σ k x) = σ k (E x) := by
  obtain ⟨E, hE⟩ := GlobalTheory.LowKProj.exists_proj U
  refine ⟨E, hE, fun k hk x => ?_⟩
  have := GlobalTheory.LowKProj.comm_of_stable hE (GlobalTheory.LowKProj.inner_adj hσ hk) (hU k hk)
    (hU _ (Formalism.REAL.Kset_star ε hk))
  exact congrArg (fun F : H →L[ℂ] H => F x) this
end GlobalTheory.ExtRep
