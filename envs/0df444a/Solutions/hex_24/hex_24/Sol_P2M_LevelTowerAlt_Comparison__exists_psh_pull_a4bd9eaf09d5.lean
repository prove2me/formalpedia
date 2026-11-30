-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__exists_psh_pull_a4bd9eaf09d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:11:42.215685+00:00
-- url     : https://prove2.me/submissions/b506acd0-8e5d-46a9-95ec-530712c9e9f3

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Theorems.hex_f7.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__LocRe_congr_292239221ab9
import Theorems.hex_95.hex_6c.Thm_P2M_LevelTowerAlt_Comparison__LocRe_zero_6507b52ac513
import Theorems.hex_c6.hex_b3.Thm_P2M_LevelTowerAlt_Comparison__psh_of_locRe_0e1aa0b16bb4
import Theorems.hex_49.hex_97.Thm_P2M_LevelTowerAlt_Comparison__pot_rsmul_c382fb82da77
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_PB_PshPull_isPsh_pull
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution [CompactSpace X] [T2Space X] {h : X → Z} (hh : HoloMap A A' h) {Θ : LocPot X} (hΘ : IsPotential A Θ)
    (hΘp : IsPosPot A Θ) {Θ' : LocPot Z} (hΘ' : IsPotential A' Θ') :
    ∃ C : ℝ, ∀ (P : LocPot X) (Q : LocPot Z), IsPotential A P → IsPotential A' Q → IsPsh A' (Q + Θ') →
      (∀ x, LocRe A (fun y => P.φ x y - Q.φ (h x) (h y)) x) → IsPsh A (P + Θ.rsmul C) := by
  have hp := isPotentialPullback A' A h hh Θ' hΘ'
  obtain ⟨C, -, -, hC⟩ := TailBoundAlt.exists_psh_chern_bound A Θ _ hΘ hΘp hp
  refine ⟨C, fun P Q hP hQ hq hl => ?_⟩
  have hz : A'.Smooth (fun _ : Z => (0 : ℝ)) := fun j => contDiffOn_const
  have hQ' := isPotentialAdd A' _ _ hQ hΘ'
  have hP' := isPotentialPullback A' A h hh _ hQ'
  have h1 := (PshPull.isPsh_pull e e' X Z A A' h hh _ (Q + Θ') (fun _ => 0) hP' hQ' hz
    (fun x _ => (LocRe.zero x).congr (Eventually.of_forall fun y => sub_self _))).1
    (TailBoundAlt.isPsh_congr A' _ _ hq (fun x y hy => hy.1) (by funext x y; exact add_zero _))
  have h2 : IsPsh A ((Q + Θ').pullback h hh.1) :=
    TailBoundAlt.isPsh_congr A _ _ h1 (fun x y hy => ⟨hy, trivial⟩) (by funext x y; exact (add_zero _).symm)
  have hR := isPotentialAdd A _ _ (pot_rsmul hΘ C) (pot_rsmul hp (-1))
  refine psh_of_locRe (isPotentialAdd A _ _ hP (pot_rsmul hΘ C)) (isPotentialAdd A _ _ hP' hR) (fun x => ?_)
    (isPshAdd A _ _ hP' hR h2 hC)
  refine (hl x).congr (Eventually.of_forall fun y => ?_)
  show P.φ x y + C * Θ.φ x y - (Q.φ (h x) (h y) + Θ'.φ (h x) (h y) + (C * Θ.φ x y + -1 * Θ'.φ (h x) (h y))) = _
  ring
end LevelTowerAlt.Comparison₂
