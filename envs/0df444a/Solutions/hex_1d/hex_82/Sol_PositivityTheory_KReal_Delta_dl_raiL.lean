-- Prove2me | solution 1 for PositivityTheory.KReal.Delta.dl_raiL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:07:36.181415+00:00
-- url     : https://prove2.me/submissions/b8419957-75dd-454d-a61e-f10e140718aa

import Definitions.hex_d0.hex_af.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDefs
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Theorems.hex_84.hex_67.Thm_PositivityTheory_KReal_Delta_dl_mulL
import Theorems.hex_49.hex_c5.Thm_PositivityTheory_KReal_Delta_dl_pdL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace TensorProduct
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Delta
variable {p q r s : ℕ}
namespace PositivityTheory.KReal.Delta
theorem _root_.solution (a : Ix p q) (k : Fin r) (f : Pol p q r s) :
    dl p q r s (raiB (a, Sum.inl k) f) =
      (raiB ((a, Sum.inl k) : Ln p q r 0)).rTensor _ (dl p q r s f) := by
  obtain a | a := a <;> simp [raiB, linePos, dl_pdL, dl_mulL, LinearMap.rTensor_neg]
end PositivityTheory.KReal.Delta
