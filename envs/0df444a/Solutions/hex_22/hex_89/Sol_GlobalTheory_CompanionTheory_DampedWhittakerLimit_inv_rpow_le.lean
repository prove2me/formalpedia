-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DampedWhittakerLimit.inv_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:43.238189+00:00
-- url     : https://prove2.me/submissions/ba4d5ed5-18f6-4c03-99fb-6c8b1cfffb81

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerLimit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.DampedWhittakerLimit
theorem _root_.solution {m Q δ : ℝ} (hm : 0 < m) (h1 : m ≤ Q) (h2 : m⁻¹ ≤ Q) (hδ : |δ| ≤ 1) :
    (m ^ δ)⁻¹ ≤ Q := by
  have hQ : 0 < Q := hm.trans_le h1
  have hl1 : Real.log m ≤ Real.log Q := Real.log_le_log hm h1
  have hl2 : -Real.log m ≤ Real.log Q := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hm) h2
  have hQ1 : 0 ≤ Real.log Q := by linarith
  have habs : |Real.log m| ≤ Real.log Q := abs_le.2 ⟨by linarith, hl1⟩
  rw [← Real.rpow_neg hm.le, Real.rpow_def_of_pos hm]
  calc Real.exp (Real.log m * -δ) ≤ Real.exp (Real.log Q) := by
        refine Real.exp_le_exp.2 ?_
        calc Real.log m * -δ ≤ |Real.log m * -δ| := le_abs_self _
          _ = |Real.log m| * |δ| := by rw [abs_mul, abs_neg]
          _ ≤ Real.log Q * 1 := mul_le_mul habs hδ (abs_nonneg _) hQ1
          _ = Real.log Q := mul_one _
    _ = Q := Real.exp_log hQ
end GlobalTheory.CompanionTheory.DampedWhittakerLimit
