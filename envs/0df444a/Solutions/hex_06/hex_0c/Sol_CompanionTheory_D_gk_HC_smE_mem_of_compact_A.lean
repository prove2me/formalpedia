-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.smE_mem_of_compact_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:44:49.711152+00:00
-- url     : https://prove2.me/submissions/3be39061-0d5a-45af-959b-f8887db83832

import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Theorems.hex_ca.hex_f3.Thm_CompanionTheory_D_gk_HC_cpart_inK_A
import Theorems.hex_34.hex_42.Thm_CompanionTheory_D_gk_HC_single_comm_A
import Theorems.hex_46.hex_11.Thm_CompanionTheory_D_gk_HC_dS_mem_of_inK_A
import Theorems.hex_b7.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_smE_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS Module.End
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) {S : Submodule ℂ H}
    [FiniteDimensional ℂ S] (hK : Formalism.MainNotions.S.IsKStableOn ε σ S) {a b : Fin n} (hab : ε a = ε b) (x : smD ε σ)
    (hx : (x : H) ∈ S) : ((smE ε σ a b x : smD ε σ) : H) ∈ S := by
  obtain ⟨h1, h2⟩ := cpart_inK_A (single_comm_A hab)
  rw [smE_apply hσ]
  exact Submodule.add_mem _ (dS_mem_of_inK_A hσ hK h1 hx x.2) (Submodule.smul_mem _ _ (dS_mem_of_inK_A hσ hK h2 hx x.2))
end CompanionTheory.D.gk.HC
