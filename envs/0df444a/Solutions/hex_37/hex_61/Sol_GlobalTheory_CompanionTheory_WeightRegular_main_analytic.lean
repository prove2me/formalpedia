-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeightRegular.main_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:00.770877+00:00
-- url     : https://prove2.me/submissions/539b2655-595a-4aac-993e-1eb4dc70c8cc

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightRegularity
import Theorems.hex_de.hex_48.Thm_GlobalTheory_CompanionTheory_WeightRegular_weight_eq_zero_neg_det
import Theorems.hex_4d.hex_68.Thm_GlobalTheory_CompanionTheory_WeightRegular_contDiffOn_weight_pos_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightRegular
namespace GlobalTheory.CompanionTheory.WeightRegular
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) :
    (∀ h : M22, (Matrix.of h).det < 0 → w0 k h = 0) ∧
      ContDiffOn ℝ ⊤ (w0 k) {h : M22 | 0 < (Matrix.of h).det} :=
  ⟨fun h hd => weight_eq_zero_neg_det k h hd, contDiffOn_weight_pos_det k hk⟩
end GlobalTheory.CompanionTheory.WeightRegular
