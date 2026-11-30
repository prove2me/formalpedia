-- Prove2me | solution 1 for GlobalTheory.ThFr.inv_flow_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:58:58.784144+00:00
-- url     : https://prove2.me/submissions/92e99e67-d6c0-4877-879d-125a1474f3b2

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_52.hex_c8.Thm_GlobalTheory_ThFr_flowMat_mulVec_eq
import Theorems.hex_b8.hex_0e.Thm_GlobalTheory_ThFr_flowMat_neg_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable (ξ : Fin r → E)
variable {X ξ} (hξ : herm X.Gm ξ ξ = 0)
include hξ
namespace GlobalTheory.ThFr
theorem _root_.solution (s : X.Ψ → ℂ) (x : Frame X.Ψ r) (τ : X.Ψ) (v : Fin r → ℂ) :
    (mat (X.flow ξ s x) τ)⁻¹ *ᵥ v = (mat x τ)⁻¹ *ᵥ v +
      (I * X.c τ * s τ * hermC τ.1 X.Gm v (Data.emb τ.1 ξ)) • ((mat x τ)⁻¹ *ᵥ Data.emb τ.1 ξ) := by
  change (X.flowMat ξ τ (s τ) * mat x τ)⁻¹ *ᵥ v = _
  rw [Matrix.mul_inv_rev, inv_eq_left_inv (flowMat_neg_mul hξ τ _), ← mulVec_mulVec,
    flowMat_mulVec_eq, mulVec_add, mulVec_smul, mul_neg, neg_neg]
end GlobalTheory.ThFr
