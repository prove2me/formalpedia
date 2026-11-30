-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.exists_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:14.673637+00:00
-- url     : https://prove2.me/submissions/e905b5af-e96f-454a-8ddc-27c930b3f1e8

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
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
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (a : k) {t : Set k} (ht : t ∈ nhds a) :
    ∃ c : kˣ, valuation k (c : k) < 1 ∧ {y : k | valuation k (y - a) ≤ valuation k (c : k)} ⊆ t := by
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_iff').mp ht
  obtain ⟨r', hr', hr1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation k)
  rcases lt_or_ge (γ : ValueGroupWithZero k) 1 with h1 | h1
  · obtain ⟨ρ, hρ⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero k)
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by simpa using hρ.symm)
    have hv0 : valuation k ρ ≠ 0 := by simpa using hρ0
    have hlt : valuation k ρ * valuation k ρ < valuation k ρ := by
      rw [hρ] at hv0 ⊢
      simpa [hv0] using h1
    refine ⟨Units.mk0 (ρ ^ 2) (pow_ne_zero 2 hρ0), ?_, fun y hy => hγ ?_⟩
    · simp only [Units.val_mk0, pow_two, map_mul]
      exact hlt.trans (hρ ▸ h1)
    · simp only [Set.mem_ofPred_eq, Units.val_mk0, pow_two, map_mul] at hy ⊢
      rw [← hρ]
      exact hy.trans_lt hlt
  · refine ⟨Units.mk0 r' hr', hr1, fun y hy => hγ ?_⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0] at hy ⊢
    exact hy.trans_lt (hr1.trans_le h1)
end PositivityTheory.Rg.Ming.BallA
