-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobGL.Expand.contDiffOn_inv_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:08.036712+00:00
-- url     : https://prove2.me/submissions/2e33611f-2b7e-4b8a-b75a-92c7cbf4352c

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
import Theorems.hex_fa.hex_c9.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_contDiff_entry
import Theorems.hex_dc.hex_a8.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_contDiff_det
import Theorems.hex_19.hex_68.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_contDiff_adjugate
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Expand
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SobGL.Expand
theorem _root_.solution (i k : Fin n) :
    ContDiffOn ℝ ∞ (fun y : Mat n => y⁻¹ i k) (GLs n) := by
  have h : ContDiffOn ℝ ∞ (fun y : Mat n => (y.det)⁻¹ * y.adjugate i k) (GLs n) :=
    ((contDiff_det (n := n) id contDiff_entry).contDiffOn.inv fun y hy => hy).mul
      (contDiff_adjugate i k).contDiffOn
  refine h.congr fun y _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
end GlobalTheory.CompanionTheory.SobGL.Expand
