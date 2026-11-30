-- Prove2me | solution 1 for GlobalTheory.exists_cuspData_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:53:15.594325+00:00
-- url     : https://prove2.me/submissions/43b6fff5-0b9d-40e8-a728-70a46c6d9898

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_5d.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_NstatementHypsConsistent
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Theorems.hex_18.hex_c1.Thm_GlobalTheory_HyperbolicCusp_hyperbolicFlagData_base_point
import Theorems.hex_cb.hex_f3.Thm_P2M_GlobalTheory_HyperbolicCusp_flagData___31dbe8fad74b
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_HyperbolicCusp_dom_nonempty
import Theorems.hex_27.hex_e9.Thm_GlobalTheory_HyperbolicCusp_isIso_one
import Theorems.hex_15.hex_da.Thm_GlobalTheory_HyperbolicCusp_map_transvMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries (E4)
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∃ (X : DataX E4 2) (M : ℝ),
    X.p0 = 1 ∧ X.dom.Nonempty ∧ (∃ ξ, X.IsIso ξ) ∧ 0 < M ∧ X.Λ = X.L' ∧
    (∀ la, ∀ v ∈ X.L', herm X.Gm v v = 0 → ∀ b : E4, cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ X.Γ, X.χ la γ = 1 ∧ ∀ τ : X.Ψ, (γ : Matrix (Fin 2) (Fin 2) E4).map τ.1 = X.flowMat v τ ((M : ℂ) * τ.1 b)) := by
  refine ⟨HyperbolicCusp.cuspData, 3, HyperbolicCusp.hyperbolicFlagData_base_point, HyperbolicCusp.dom_nonempty,
    ⟨_, HyperbolicCusp.isIso_one⟩, by norm_num, HyperbolicCusp.flagData_Λ,
    fun la v hv hiso b hb hbi => ?_⟩
  obtain ⟨γ, hγ, e⟩ := HyperbolicCusp.flagData.transv v (HyperbolicCusp.flagData_Λ ▸ hv) hiso b hb hbi
  exact ⟨γ, hγ, HyperbolicCusp.flagData_χ la γ, fun τ => by
    rw [e]; exact HyperbolicCusp.map_transvMat v b τ⟩
end GlobalTheory
