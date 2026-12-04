-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.dimFormC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:45:03.219473+00:00
-- url     : https://prove2.me/submissions/dd941c7f-f2fc-4ed4-acde-26f23bb21def

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_f6.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_GammaOneEqProd
import Theorems.hex_20.hex_55.Thm_PI_UnitaryDimensionFormula_gamma_one_pos
import Theorems.hex_12.hex_84.Thm_PI_UnitaryDimensionFormula_duC_eq
import Theorems.hex_56.hex_a4.Thm_PI_UnitaryDimensionFormula_card_cl_eq_sum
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.MainNotions.S.Cnt
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
variable {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (h4 : FibreBound) : Formalism.L2.SG.KappaOffDiagonal.DimFormC := by
  intro D X Y u hT
  have hG : (Y.tO u u).Gam1 = Gam1 Y.TR := rfl
  rw [hG]
  refine ⟨(gamma_one_pos Y.TR).le, ?_⟩
  rw [duC_eq Y u (hT.2.1 u), card_cl_eq_sum]
  have hd : 0 ≤ Formalism.L2.SG.KappaOffDiagonal.dpiC X u := by unfold Formalism.L2.SG.KappaOffDiagonal.dpiC; positivity
  have hm : Gam1 Y.TR * Formalism.L2.SG.KappaOffDiagonal.massC Y u ≤ ∑ Λ ∈ Y.what₂ u, ((fib (Y.cs u) Λ).card : ℝ) := by
    unfold Formalism.L2.SG.KappaOffDiagonal.massC massRows
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Λ hΛ => h4 D X Y u hT Λ hΛ
  calc Gam1 Y.TR * Formalism.L2.SG.KappaOffDiagonal.massC Y u * Formalism.L2.SG.KappaOffDiagonal.dpiC X u
      ≤ (∑ Λ ∈ Y.what₂ u, ((fib (Y.cs u) Λ).card : ℝ)) * Formalism.L2.SG.KappaOffDiagonal.dpiC X u :=
        mul_le_mul_of_nonneg_right hm hd
    _ = _ := by ring
end PI.UnitaryDimensionFormula
