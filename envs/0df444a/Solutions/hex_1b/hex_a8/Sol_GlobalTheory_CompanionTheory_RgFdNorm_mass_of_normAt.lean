-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgFdNorm.mass_of_normAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:14:29.773547+00:00
-- url     : https://prove2.me/submissions/274dd89d-f76c-4db5-8b09-6f48706f76eb

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_CompanionTheory_RgFdNorm_finrank_pos_KType
import Theorems.hex_a5.hex_e2.Thm_GlobalTheory_CompanionTheory_RgFdNorm_lintegral_hs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFdNorm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgFdNorm
theorem _root_.solution (hS : HsInt) {ε : Fin n → Bool} {lam : Fin n → ℝ} (hN : NormAt ε lam)
    (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : IsMu lam μ) :
    ∫⁻ z, ENNReal.ofReal (hI T μ (pP (toM z.1)) z.2) ∂(PP ε) = ENNReal.ofReal (1 / dimVlam lam) := by
  have h := hN T μ hμ
  rw [lintegral_hs hS] at h
  have hd : (0 : ℝ) < (Module.finrank ℂ T.V : ℝ) ^ 2 := by
    have := finrank_pos_KType T
    positivity
  have e : (Module.finrank ℂ T.V : ℝ) ^ 2 / dimVlam lam =
      (Module.finrank ℂ T.V : ℝ) ^ 2 * (1 / dimVlam lam) := by ring
  rw [e, ENNReal.ofReal_mul hd.le] at h
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hd).ne' ENNReal.ofReal_ne_top).1 h
end GlobalTheory.CompanionTheory.RgFdNorm
