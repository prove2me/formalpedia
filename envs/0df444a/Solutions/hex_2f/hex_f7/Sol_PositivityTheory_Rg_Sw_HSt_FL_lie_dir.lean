-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.FL.lie_dir
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:30:36.063745+00:00
-- url     : https://prove2.me/submissions/39fee5e9-74ee-4f26-8331-ed5060de173f

import Definitions.hex_1c.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CurveGR
import Definitions.hex_a0.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockEqAdjoint
import Definitions.hex_42.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_IILeft
import Definitions.hex_eb.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_HermRealSmul
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_10.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FactorL
import Definitions.hex_21.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FarLoc
import Theorems.hex_d0.hex_e6.Thm_PositivityTheory_Rg_Sw_LVs_II_JJ_conjTranspose
import Theorems.hex_27.hex_83.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_add
import Theorems.hex_3d.hex_6a.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_continuous
import Theorems.hex_05.hex_c9.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_hasDerivAt0
import Theorems.hex_80.hex_6a.Thm_PositivityTheory_Rg_Sw_LVs_II_cE_zero
import Theorems.hex_92.hex_44.Thm_PositivityTheory_Rg_Sw_HSt_JJ_mul_self
import Theorems.hex_d0.hex_e6.Thm_PositivityTheory_Rg_Sw_LVs_II_JJ_conjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.FL
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw.LVs.II (cE cE_hasDerivAt0 cE_add cE_zero cE_continuous JJ_conjTranspose)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem solution (Z : M2 n) (b : Bool) : IsLie (if b then dir1 Z else dir2 Z) := by
  have hsig : ∀ X : M2 n, sig X = JJ n * Xᴴ * JJ n := by
    intro X
    have hJ : JJ n * JJ n = -1 := PositivityTheory.Rg.Sw.HSt.JJ_mul_self
    have hJinv : (JJ n)⁻¹ = -JJ n := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.neg_mul, hJ, neg_neg]
    unfold sig
    rw [hJinv]
    simp [Matrix.neg_mul]
  have h1 : IsLie (dir1 Z) := by
    unfold IsLie dir1
    rw [hsig, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, PositivityTheory.Rg.Sw.LVs.II.JJ_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, PositivityTheory.Rg.Sw.HSt.JJ_mul_self]
    simp only [Matrix.mul_assoc, PositivityTheory.Rg.Sw.HSt.JJ_mul_self, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one, Matrix.one_mul]
    have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [h2, add_comm]
  have h2 : IsLie (dir2 Z) := by
    unfold IsLie dir2
    rw [hsig, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, PositivityTheory.Rg.Sw.LVs.II.JJ_conjTranspose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, PositivityTheory.Rg.Sw.HSt.JJ_mul_self]
    simp only [Matrix.mul_assoc, PositivityTheory.Rg.Sw.HSt.JJ_mul_self, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one, Matrix.one_mul]
    have h3 : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
      simp [Complex.conj_I]
    rw [h3, neg_smul, ← smul_neg, neg_sub]
  cases b
  · exact h2
  · exact h1

