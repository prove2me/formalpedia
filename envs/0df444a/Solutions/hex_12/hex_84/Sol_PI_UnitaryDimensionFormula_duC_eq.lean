-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.duC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:39:04.271366+00:00
-- url     : https://prove2.me/submissions/146564a4-fb8e-4768-bf6f-c7b71e6a865f

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_f6.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_GammaOneEqProd
import Theorems.hex_6d.hex_d3.Thm_PI_UnitaryDimensionFormula_card_classes_eq
import Theorems.hex_91.hex_e0.Thm_PI_UnitaryDimensionFormula_classFin_of
import Theorems.hex_74.hex_86.Thm_Formalism_L2_SG_PoincareInHH_Cut_cols_dim_of_neat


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
theorem _root_.solution (Y : Full X) (u : D.what₂.Word) (hN : Formalism.L2.SG.PoincareInHH.Cut.NeatKu X u Y.hK) :
    Formalism.L2.SG.RowsConc.duC X Y u = Formalism.L2.SG.KappaOffDiagonal.dpiC X u * (Fintype.card (Y.cs u).Cl : ℝ) := by
  unfold Formalism.L2.SG.RowsConc.duC Formalism.L2.SG.KappaOffDiagonal.dpiC
  rw [(Formalism.L2.SG.PoincareInHH.Cut.cols_dim_of_neat X u Y.hK hN
      (classFin_of Y.hK (Y.cs u) (Y.colReps u))).2, card_classes_eq Y.hK (Y.cs u) (Y.colReps u)]
  push_cast; ring
end PI.UnitaryDimensionFormula
