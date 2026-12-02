-- Prove2me | solution 1 for GlobalTheory.FrameNorm.UnitFr.norm_dmin_unitF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:15:47.980844+00:00
-- url     : https://prove2.me/submissions/e6df410f-3e03-42bb-a5a3-2f765fad0c85

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
import Theorems.hex_0d.hex_3b.Thm_GlobalTheory_FrameNorm_UnitFr_dmin_unitF
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_FrameNorm_UnitFr_dmin_ne
import Theorems.hex_ad.hex_89.Thm_GlobalTheory_FrameNorm_UnitFr_bt_sq
import Theorems.hex_c0.hex_72.Thm_GlobalTheory_FrameNorm_UnitFr_gN_zero
import Theorems.hex_56.hex_10.Thm_GlobalTheory_FrameNorm_UnitFr_prod_gN
import Theorems.hex_2f.hex_26.Thm_GlobalTheory_FrameNorm_UnitFr_tq_castLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameNorm GlobalTheory.FrameNorm.UnitFr
open NumberField ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)
variable {X}
namespace GlobalTheory.FrameNorm.UnitFr
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (i : Fin (r + 1)) :
    ‖dmin X.Gm (unitF X x) τ i‖ = 1 := by
  rw [dmin_unitF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Finset.prod_pow]
  have h1 : ∀ a : Fin i, bt X x τ (Fin.castLE (Nat.le_of_lt_succ i.isLt) a) ^ 2 =
      gN x τ (a : ℕ) / gN x τ ((a : ℕ) + 1) := by
    intro a
    rw [bt_sq hx, tq_castLE, inv_div]
  simp_rw [h1]
  rw [Fin.prod_univ_eq_prod_range (fun m => gN x τ m / gN x τ (m + 1)), prod_gN hx, gN_zero]
  have h2 : gN x τ i = ‖dmin X.Gm x τ i‖ := by
    unfold gN
    rw [dif_pos i.isLt]
  rw [h2, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (dmin_ne hx τ i))]
end GlobalTheory.FrameNorm.UnitFr
