-- Prove2me | solution 1 for GlobalTheory.Unf.FlagSub.flagN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:11:14.394726+00:00
-- url     : https://prove2.me/submissions/a49ade51-ef3a-4248-be4d-a121021c01a3

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_01.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompact
import Theorems.hex_ef.hex_dc.Thm_Formalism_IndefR_Links_Tw_linInd
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_BesselChar_mem_NFlag_iff
import Theorems.hex_e2.hex_77.Thm_GlobalTheory_MixPer_Decomp_linInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlagSub
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
variable {D : D7} {V V₀ : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ)
attribute [local instance] GlobalTheory.Unf.FlagSub.topRingAE
attribute [local instance] GlobalTheory.Unf.FlagSub.t2AE
attribute [local instance] GlobalTheory.Unf.FlagSub.topAddAE
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubVec
attribute [local instance] GlobalTheory.Unf.FlagSub.contSubMx
attribute [local instance] GlobalTheory.Unf.FlagSub.t2Mx
namespace GlobalTheory.Unf.FlagSub
theorem _root_.solution : (flagN d : Set (GA D V)) = {g | (mt V g ⬝ d.jX = d.jX ⬝ (d.pX ⬝ (mt V g ⬝ d.jX)) ∧
        ∀ j i : Fin ρ, i ≤ j → (d.pX ⬝ (mt V g ⬝ d.jX) - 1) j i = 0) ∧
      ∀ y : Fin V.rank → AE D, (GlobalTheory.BesselChar.perpMat V d.e).map (incA D) *ᵥ y = 0 →
        mt V g *ᵥ y - y = d.jX *ᵥ (d.pX *ᵥ (mt V g *ᵥ y - y))} := by
  ext g
  change g ∈ NFlag V d.e ↔ _
  rw [GlobalTheory.BesselChar.mem_NFlag_iff V d.e (GlobalTheory.MixPer.Decomp.linInd d) g]
  constructor
  · rintro ⟨⟨T, hT, h1⟩, h2⟩
    have h1' : mt V g ⬝ d.jX = d.jX + d.jX ⬝ T := h1
    have hP : d.pX ⬝ (mt V g ⬝ d.jX) = 1 + T := by
      rw [h1', Matrix.mul_add, ← Matrix.mul_assoc, d.pX_jX, Matrix.one_mul]
    refine ⟨⟨?_, ?_⟩, fun y hy => ?_⟩
    · rw [hP, Matrix.mul_add, Matrix.mul_one, h1']
    · intro j i hij
      rw [hP, add_sub_cancel_left]
      exact hT j i hij
    · obtain ⟨a, ha⟩ := h2 y hy
      have ha' : mt V g *ᵥ y - y = d.jX *ᵥ a := by
        rw [show mt V g *ᵥ y = y + d.jX *ᵥ a from ha, add_sub_cancel_left]
      rw [ha', Matrix.mulVec_mulVec a d.pX d.jX, d.pX_jX, Matrix.one_mulVec]
  · rintro ⟨⟨h1, hT⟩, h2⟩
    refine ⟨⟨d.pX ⬝ (mt V g ⬝ d.jX) - 1, hT, ?_⟩, fun y hy => ⟨d.pX *ᵥ (mt V g *ᵥ y - y), ?_⟩⟩
    · change mt V g ⬝ d.jX = d.jX + d.jX ⬝ (d.pX ⬝ (mt V g ⬝ d.jX) - 1)
      rw [Matrix.mul_sub, Matrix.mul_one, ← h1]
      abel
    · change mt V g *ᵥ y = y + d.jX *ᵥ (d.pX *ᵥ (mt V g *ᵥ y - y))
      rw [← h2 y hy]
      abel
end GlobalTheory.Unf.FlagSub
