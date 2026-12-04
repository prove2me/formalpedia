-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.PCI.norm_pder_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:53:49.703809+00:00
-- url     : https://prove2.me/submissions/6ce2c899-e683-4738-9a5d-d1df95e42eaa

import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_24.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_norm_Ain_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']
namespace PositivityTheory.SiegelWeilFormula.Ald.PCI
theorem _root_.solution (h : SchwartzMap (κ' ⊕ κ'' → W) ℂ) (m : ℕ) (x : κ' ⊕ κ'' → W) {s : ℝ} (hs : |s| ≤ 1) :
    ‖pder m (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) (x, s)‖ ≤ ‖iteratedFDeriv ℝ m h (Ain s x)‖ := by
  have e : pder m (fun p : (κ' ⊕ κ'' → W) × ℝ => h (Ain p.2 p.1)) (x, s)
      = iteratedFDeriv ℝ m (⇑h ∘ ⇑(Ain s : (κ' ⊕ κ'' → W) →L[ℝ] (κ' ⊕ κ'' → W))) x := rfl
  rw [e, (Ain s).iteratedFDeriv_comp_right (h.smooth ⊤) x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin m, ‖(Ain s : (κ' ⊕ κ'' → W) →L[ℝ] (κ' ⊕ κ'' → W))‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_Ain_le hs)
  calc _ ≤ ‖iteratedFDeriv ℝ m h (Ain s x)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _
end PositivityTheory.SiegelWeilFormula.Ald.PCI
