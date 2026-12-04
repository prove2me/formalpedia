-- Prove2me | solution 1 for GlobalTheory.OnCoord.gaMat_mem_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:58.568111+00:00
-- url     : https://prove2.me/submissions/8a6c41fd-017a-485a-9616-c15a3799ca20

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
import Theorems.hex_6b.hex_2e.Thm_Formalism_L2_DIV_CyclotomicLifting_equivFun_end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnCoord
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Cx
open GlobalTheory.FormTies GlobalTheory.OnTies
open GlobalTheory.OntoChain (coordMap thetaMat thetaOp liftLvl liftSub supLat Mir mirIncl uni mirToGL)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace GlobalTheory.OnCoord
theorem _root_.solution (hZ : ∀ g, Z.map (B.r g) ≤ Z) (a : MonoidAlgebra K G) {z : Fin B.S.dim → K} (hz : z ∈ B.coord Z) :
    (B.S.gaMat B.r a).mulVec z ∈ B.coord Z := by
  obtain ⟨f, hf, rfl⟩ := hz
  unfold CSD.gaMat
  rw [Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ ⟨B.r t f, hZ t ⟨f, hf, rfl⟩, CyclotomicLifting.equivFun_end (B := B) (B.r t) f⟩
end GlobalTheory.OnCoord
