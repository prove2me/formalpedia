-- Prove2me | solution 1 for PositivityTheory.KReal.cas_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:27:05.019978+00:00
-- url     : https://prove2.me/submissions/447c7b60-3868-4620-a6ae-4f5870622756

import Definitions.hex_c9.hex_75.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreShape
import Definitions.hex_fa.hex_68.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasW
import Definitions.hex_d2.hex_d7.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreComb
import Theorems.hex_8e.hex_43.Thm_PositivityTheory_KReal_casW_root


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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {r s : ℕ} {ν La : Ix r s → ℚ} {a b : Ix r s} (hab : a ≠ b) (h : RootTo ν a b La) (τ : ℚ)
    (hlt : (r : ℚ) + s < 2 * (La b - La a) + 2 + (rho2 b - rho2 a)) :
    casW (fun x => La x + τ) + ((r : ℚ) + s) < casW (fun x => ν x + τ) := by
  have h' : RootTo (fun x => ν x + τ) a b (fun x => La x + τ) := fun x => by
    have := h x
    simp only
    linarith
  rw [casW_root hab h']
  linarith
end PositivityTheory.KReal
