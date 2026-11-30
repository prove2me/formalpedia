-- Prove2me | solution 1 for GlobalTheory.LeviIso.isRadial_of_sublevelLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:40.656994+00:00
-- url     : https://prove2.me/submissions/ae0335ac-ae39-4540-b10c-0c6114224c90

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_27.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasEuclideanBallVolumeSublevelAsymptoticsProd
import Theorems.hex_79.hex_3f.Thm_GlobalTheory_LeviIso_volume_norm_sq_le
import Theorems.hex_e6.hex_8a.Thm_GlobalTheory_LeviIso_setOf_sqrt_le
import Theorems.hex_f9.hex_05.Thm_GlobalTheory_LeviIso_exists_one_lt_mul_mul_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.LeviIso
namespace GlobalTheory.LeviIso
theorem _root_.solution {X : Type} [MeasurableSpace X] {μ : Measure X} {q : X → ℝ} {d : ℕ}
    (h : ∀ c : ℝ≥0∞, 1 < c → c ≠ ⊤ → ∃ T > 0,
      SublevelLe (c * c) T μ q volume (fun u : EuclideanSpace ℝ (Fin d) => ‖u‖ ^ 2) ∧
      SublevelLe (c * c) T volume (fun u : EuclideanSpace ℝ (Fin d) => ‖u‖ ^ 2) μ q) :
    IsRadial μ q d := by
  unfold IsRadial
  have hv := fun r => volume_norm_sq_le d (r := r)
  set ω := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hω
  have ev : ∀ T > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ^ 2 ≤ T := by
    intro T hT
    filter_upwards [Ioc_mem_nhdsGT (Real.sqrt_pos.2 hT)] with r hr
    exact ⟨hr.1, (Real.le_sqrt hr.1.le hT.le).1 hr.2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, c1, c2, c3⟩ := exists_one_lt_mul_mul_lt ha
    obtain ⟨T, hT, -, h2⟩ := h c c1 c2
    filter_upwards [ev T hT] with r ⟨hr, hrT⟩
    have n0 : ENNReal.ofReal (r ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have := h2 _ hrT
    rw [hv r hr.le, ← setOf_sqrt_le q hr.le, mul_comm,
      ← ENNReal.le_div_iff_mul_le (Or.inl n0) (Or.inl ENNReal.ofReal_ne_top),
      mul_div_assoc] at this
    by_contra hn
    have h3 : c * c * (μ {x | √(q x) ≤ r} / ENNReal.ofReal (r ^ d)) ≤ c * c * a := by
      gcongr; exact not_lt.1 hn
    exact absurd (c3.trans_le (this.trans h3)) (lt_irrefl _)
  · obtain ⟨c, c1, c2, c3⟩ := exists_one_lt_mul_mul_lt ha
    obtain ⟨T, hT, h1, -⟩ := h c c1 c2
    filter_upwards [ev T hT] with r ⟨hr, hrT⟩
    have n0 : ENNReal.ofReal (r ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have := h1 _ hrT
    rw [hv r hr.le, ← setOf_sqrt_le q hr.le] at this
    refine lt_of_le_of_lt ?_ c3
    rw [ENNReal.div_le_iff n0 ENNReal.ofReal_ne_top]
    calc _ ≤ _ := this
      _ = _ := by ring
end GlobalTheory.LeviIso
