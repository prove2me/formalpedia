-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.inv_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:23:39.464366+00:00
-- url     : https://prove2.me/submissions/bb2a654f-4b26-45e7-9787-5702fec7dd73

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_25.hex_32.Thm_PositivityTheory_Rg_Ming_GermX_KO_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution {N : ℕ} {h : GL (Fin N) k} (hh : h ∈ KO k (Fin N)) {c : kˣ}
    (hc : h.val ∈ ballM c (1 : Matrix (Fin N) (Fin N) k)) : (h⁻¹).val ∈ ballM c (1 : Matrix (Fin N) (Fin N) k) := by
  intro i j
  have hinv : h⁻¹ ∈ KO k (Fin N) := inv_mem hh
  have key : (h⁻¹).val - 1 = (h⁻¹).val * (1 - h.val) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Units.inv_mul]
  have e : (h⁻¹).val i j - (1 : Matrix (Fin N) (Fin N) k) i j = ((h⁻¹).val * (1 - h.val)) i j := by
    rw [← key]
    rfl
  rw [e, Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  have hb : valuation k ((1 - h.val) l j) ≤ valuation k (c : k) := by
    rw [Matrix.sub_apply, Valuation.map_sub_swap]
    exact hc l j
  exact (mul_le_mul' (KO_entry hinv i l) hb).trans_eq (one_mul _)
end PositivityTheory.Rg.Ming.GermX
