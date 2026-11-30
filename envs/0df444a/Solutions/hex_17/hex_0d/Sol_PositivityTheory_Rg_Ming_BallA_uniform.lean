-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:50.312616+00:00
-- url     : https://prove2.me/submissions/32206fcf-51b4-40f7-9591-f81031f12cf0

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_f5.hex_92.Thm_PositivityTheory_Rg_Ming_BallA_mem_ballM_self
import Theorems.hex_38.hex_3b.Thm_PositivityTheory_Rg_Ming_BallA_ballM_mono
import Theorems.hex_18.hex_52.Thm_PositivityTheory_Rg_Ming_BallA_ballM_eq_of_mem
import Theorems.hex_c8.hex_70.Thm_PositivityTheory_Rg_Ming_BallA_isOpen_ballM
import Theorems.hex_51.hex_f8.Thm_PositivityTheory_Rg_Ming_BallA_prod_le
import Theorems.hex_36.hex_b0.Thm_PositivityTheory_Rg_Ming_BallA_nhds_ball
import Theorems.hex_81.hex_d3.Thm_PositivityTheory_Rg_Ming_BallA_isCompact_support
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
variable {M : Type} [TopologicalSpace M]
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (Ψ : SB (Matrix (Fin n) (Fin r) k)) :
    ∃ c₀ : kˣ, ∀ c : kˣ, valuation k (c : k) ≤ valuation k (c₀ : k) →
      ∀ y, Ψ.1 y ≠ 0 → ∀ z ∈ ballM c y, Ψ.1 z = Ψ.1 y := by
  have hK := isCompact_support Ψ.2
  have h1 : ∀ y : Matrix (Fin n) (Fin r) k, ∃ c : kˣ, valuation k (c : k) < 1 ∧
      ballM c y ⊆ {z | Ψ.1 z = Ψ.1 y} :=
    fun y => nhds_ball y ((Ψ.2.1.isOpen_fiber (Ψ.1 y)).mem_nhds rfl)
  choose cy hcy1 hcy2 using h1
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun y => ballM (cy y) y) (fun y => isOpen_ballM _ _)
    (fun z _ => Set.mem_iUnion.2 ⟨z, mem_ballM_self _ z⟩)
  refine ⟨∏ y ∈ T, cy y, fun c hc y hy z hz => ?_⟩
  obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.1 (hT hy)
  have hle : valuation k (c : k) ≤ valuation k (cy w : k) :=
    hc.trans (prod_le _ _ (fun j => (hcy1 j).le) hw)
  have hzw : z ∈ ballM (cy w) w := by
    rw [← ballM_eq_of_mem hyw]; exact ballM_mono hle y hz
  have e1 : Ψ.1 z = Ψ.1 w := hcy2 w hzw
  have e2 : Ψ.1 y = Ψ.1 w := hcy2 w hyw
  rw [e1, e2]
end PositivityTheory.Rg.Ming.BallA
