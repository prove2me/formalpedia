-- Prove2me | Definitions.hex_9e.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilDatumDoubleSpaceActsUnitScalarSeesawCM
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilDatumDoubleSpaceActsUnitScalarSeesawCM
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:07.831486+00:00
-- url     : https://prove2.me/theorems/9e0910ec-be2d-532f-beab-d5b8f3b2e48d
-- title:
--   Weil Datum Double Space Acts Unit Scalar Seesaw CM
-- statement:
--   Definitions and structural lemmas for Weil Datum Double Space Acts Unit Scalar Seesaw CM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilDatumDoubleSpaceActsUnitScalarSeesawCM.lean

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_4b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaHeisenbergCommutingThetaOperator
import Definitions.hex_24.hex_f6.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SymplOHFNegNeg
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_d6.hex_1a.Thm_PositivityTheory_ThKW_Dbl_botR_add
import Theorems.hex_65.hex_8b.Thm_PositivityTheory_ThKW_Dbl_topR_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix ComplexConjugate Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace PositivityTheory.ThKW.DblSchur
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.DblTargetDelta PositivityTheory.ThKW.Dbl GlobalTheory.ThetaSchurF
open GlobalTheory.WeilSchrodinger.DblTargetF (dblG)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}
def glue {R : Type} (a b : Matrix (Fin nT) (Fin nS) R) : Matrix (Fin (nT + nT)) (Fin nS) R :=
  fun i j => Sum.elim a b (finSumFinEquiv.symm i) j
theorem top_glue (a b : WOF F E nS nT) : topR (glue a b : WOF F E nS (nT + nT)) = a := by
  ext i j
  show Sum.elim a b (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) j = a i j
  rw [Equiv.symm_apply_apply]; rfl
theorem bot_glue (a b : WOF F E nS nT) : botR (glue a b : WOF F E nS (nT + nT)) = b := by
  ext i j
  show Sum.elim a b (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) j = b i j
  rw [Equiv.symm_apply_apply]; rfl
theorem tb_ext {x y : WOF F E nS (nT + nT)} (h1 : topR x = topR y) (h2 : botR x = botR y) : x = y := by
  ext i j
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
  rcases k with k | k
  · exact congrFun (congrFun h1 k) j
  · exact congrFun (congrFun h2 k) j
variable (F E nS nT) in

def glueE : (WOF F E nS nT × WOF F E nS nT) ≃+ WOF F E nS (nT + nT) where
  toFun p := glue p.1 p.2
  invFun x := (topR x, botR x)
  left_inv p := Prod.ext (top_glue _ _) (bot_glue _ _)
  right_inv x := tb_ext (top_glue _ _) (bot_glue _ _)
  map_add' p q := tb_ext (by rw [topR_add, top_glue, top_glue, top_glue]; rfl)
    (by rw [botR_add, bot_glue, bot_glue, bot_glue]; rfl)
variable {σ : E →ₐ[F] E} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
end PositivityTheory.ThKW.DblSchur
end


