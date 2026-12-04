-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.actTieXOf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:56.995666+00:00
-- url     : https://prove2.me/submissions/0f8f371a-f2c7-4a83-834b-6ebd59448a28

import Definitions.hex_e5.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThFEquivOf
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
import Theorems.hex_1e.hex_5b.Thm_Formalism_IndefR_Eqv_Act_toMap_g0Act
import Theorems.hex_8f.hex_35.Thm_Formalism_IndefR_Eqv_Act_lift_X
import Theorems.hex_e6.hex_e1.Thm_Formalism_IndefR_Eqv_Act_red_of_lift
import Theorems.hex_d1.hex_f5.Thm_Formalism_IndefR_Eqv_Act_actX_apply
import Theorems.hex_9b.hex_5c.Thm_Formalism_IndefR_Eqv_Act_jX_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution : ActTieXOf R := by
  intro hM hred t g x
  have hex := lift_X R hred t g
  have hκ0 := hex.choose_spec
  have hmem := mem_Q_of_lift R t g hκ0
  have hred0 := red_of_lift R hred t g hκ0
  have hch : (((levEnv D.sp.X' R.βX (R.datXt t)).ch ⟨_, hmem⟩ : ℂˣ) : ℂ) =
      levChi D.sp.X' R.βX (flagL (R.datXt t)) hex.choose := rfl
  refine LinearMap.ext fun v => funext fun h => ?_
  have e1 := congrArg (fun F : Bridge.Gf D.sp.X' → R.cX.W => R.cX.toMap R.prX F v h) (jX_act R hM t g x _ hred0)
  have e2 := toMap_g0Act R.cX hM.cX R.prX (levEnv D.sp.X' R.βX (R.datXt t)).ch ⟨_, hmem⟩ hex.choose hκ0.1 rfl
    ((R.HX t).e (R.jX t x)) v h
  have e3 := actX_apply R t g hex (fX R t (R.jX t x) v) h
  exact e1.trans (e2.trans ((congrArg (fun c : ℂ => c⁻¹ * R.cX.toMap R.prX ((R.HX t).e (R.jX t x)) v (h * hex.choose))
    hch).trans e3.symm))
end Formalism.IndefR.Eqv.Act
