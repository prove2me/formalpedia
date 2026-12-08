-- Prove2me | solution 3 for PositivityTheory.ThKG.Loc.mat_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:26:13.733744+00:00
-- url     : https://prove2.me/submissions/c0356ba5-440f-4017-a262-e8b66711fedf

import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
theorem solution : mat (1 : UA σ W.J) = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold W.J; first | rfl | simp_all | ring | omega | grind | aesop)
