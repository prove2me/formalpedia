-- Prove2me | solution 1 for GlobalTheory.SUCovolConj.hermC_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:41.052147+00:00
-- url     : https://prove2.me/submissions/f64d7618-50e9-4389-b893-0d86d99ffeb7

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianGramDiagonalSignatureUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCovolConj
open MeasureTheory Set
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUCovolConj
theorem _root_.solution (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (c : ℂ) (u w : Fin r → ℂ) :
    hermC τ G (c • u) (c • w) = c * starRingEnd ℂ c * hermC τ G u w := by
  simp only [hermC, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
end GlobalTheory.SUCovolConj
