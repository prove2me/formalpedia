-- Prove2me | solution 1 for GlobalTheory.XGeoStd.Frames.oTop_iA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:12:06.39752+00:00
-- url     : https://prove2.me/submissions/27501a6e-f8dd-479a-84bf-c8f7bbe2741d

import Mathlib
import Definitions.hex_dc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqLatFrameOfIsSDFrame
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointComponentMemSpanOfLatticeGenerators
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TopReadOfTrueQ
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormalFramesAndBasePointSplitPlace
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoeLatFrameOfEq
import Definitions.hex_33.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyVacuumData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Mem.Col2 ValuativeRel IsLocalRing
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.XGeoStd GlobalTheory.XGeoStd.Frames
open GlobalTheory.SymBridge GlobalTheory.FinPl GlobalTheory.Fam.Inhab
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {B : GlobalTheory.Mem.Base} {X : GlobalTheory.Mem.PreX B.toPre}
namespace GlobalTheory.XGeoStd.Frames
theorem _root_.solution {I : TC B X} (l : I.Laws) (Z : TC.Later B (I.cols l)) (hI : I.Ok) (n : ℕ) (h : n = (I.rec7 l Z).R.m) :
    ∀ b a, (oTop l Z hI n h).iA b a = if (a : ℕ) = (b : ℕ) then 1 else 0 := by
  subst h; intro b a; rfl
end GlobalTheory.XGeoStd.Frames
