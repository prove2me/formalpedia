-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:20.672544+00:00
-- url     : https://prove2.me/submissions/1fac8025-53e4-467e-9c9b-fe2ce46fa27c

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_2c.hex_28.Thm_PositivityTheory_ThKEnd_Cusp_LocB_exists_reps
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps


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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
theorem _root_.solution (h : IsUnif ϖ) {M : Type} (l : (M → ℂ) →ₗ[ℂ] ℂ) (S S' : Set M) (f : M → k) (s : k → M → M)
    (h1 : ∀ Y ∈ S', Le ϖ 0 (f Y)) (h2 : ∀ ρ, Le ϖ 0 ρ → ∀ Y, s ρ Y ∈ S ↔ Y ∈ S' ∧ Le ϖ 1 (f Y - ρ))
    (h3 : ∀ ρ, Le ϖ 0 ρ → l (fun Y => S.indicator 1 (s ρ Y)) = l (S.indicator 1)) :
    l (S'.indicator 1) = (GlobalTheory.SplitWeil.resCard k : ℂ) * l (S.indicator 1) := by
  classical
  obtain ⟨R, hc, hR, hx⟩ := exists_reps h
  have : S'.indicator (1 : M → ℂ) = ∑ ρ ∈ R, fun Y => S.indicator (1 : M → ℂ) (s ρ Y) := by
    funext Y
    rw [Finset.sum_apply]
    by_cases hY : Y ∈ S'
    · obtain ⟨ρ, hρ, h4, h5⟩ := hx _ (h1 Y hY)
      rw [Finset.sum_eq_single_of_mem ρ hρ, Set.indicator_of_mem hY, Set.indicator_of_mem ((h2 ρ (hR ρ hρ) Y).2 ⟨hY, h4⟩)]
      · rfl
      · intro ρ' hρ' hne
        exact Set.indicator_of_notMem (fun hm => hne (h5 ρ' hρ' ((h2 ρ' (hR ρ' hρ') Y).1 hm).2)) _
    · rw [Set.indicator_of_notMem hY, Finset.sum_eq_zero]
      intro ρ hρ
      exact Set.indicator_of_notMem (fun hm => hY ((h2 ρ (hR ρ hρ) Y).1 hm).1) _
  rw [this, map_sum, Finset.sum_congr rfl fun ρ hρ => h3 ρ (hR ρ hρ), Finset.sum_const, hc, nsmul_eq_mul]
end PositivityTheory.ThKEnd.Cusp.LocB
