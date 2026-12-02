-- Prove2me | solution 1 for GlobalTheory.Up.OrbitInterpolation.rpow_le_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:30.255148+00:00
-- url     : https://prove2.me/submissions/494c6466-22dc-4622-819f-8998cff8aec3

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DminCptEq
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_a5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLeNormDev
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KaFrameOfDelta
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnOfCharts
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Definitions.hex_9e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumRangeBlocks
import Theorems.hex_98.hex_d7.Thm_GlobalTheory_Up_IsPole_le_log_orbit
import Theorems.hex_eb.hex_5f.Thm_GlobalTheory_Up_isOrth_lact_of_isUStab
import Theorems.hex_b0.hex_1f.Thm_GlobalTheory_Up_rhX_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.OrbitInterpolation
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.Up.OrbitInterpolation
theorem _root_.solution {r : ℕ} {X : Data E r} {G : Subgroup (GL (Fin r) E)} {x0 : Frame X.Ψ r}
    (h0 : IsOrth X x0) (hG : ∀ γ ∈ G, IsUStab X.Gm X.Λ γ) {k ε C δ : ℝ} (hδ : 0 < δ)
    {ψ : Frame X.Ψ r → ℝ} (hψ : IsPole X G x0 k ε C δ ψ) {g : GL (Fin r) E} (hg : g ∈ G)
    {z : V (nd X)} (hz : z ∈ OmF X (lact g x0)) (hle : rhF X (lact g x0) z ≤ ε) :
    (rhF X (lact g x0) z + δ) ^ (-(dimX X : ℝ)) ≤ Real.exp C * Real.exp (-ψ (cpt X (lact g x0) z)) := by
  have h1 := isOrth_lact_of_isUStab (hG g hg) h0
  have h2 := hψ.le_log_orbit hG hg hz (by rwa [rhX_cpt h1 hz])
  have h3 := rhX_nonneg h1 hz
  rw [rhX_cpt h1 hz] at h2 h3
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)
end GlobalTheory.Up.OrbitInterpolation
