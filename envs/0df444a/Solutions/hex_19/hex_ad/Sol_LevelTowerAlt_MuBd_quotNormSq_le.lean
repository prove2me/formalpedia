-- Prove2me | solution 1 for LevelTowerAlt.MuBd.quotNormSq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:07:29.740136+00:00
-- url     : https://prove2.me/submissions/9a8cbc3e-1c07-4a28-8c82-e6f31edd08a2

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Theorems.hex_38.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_norm_det_le_of_loewner_f1c65a416980


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
namespace LevelTowerAlt.MuBd
theorem _root_.solution {j N : ℕ} (hj : j ≤ N) {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.PosDef) :
    quotNormSq hj G ≤ (G.submatrix (tailIdx hj) (tailIdx hj)).det.re := by
  let e : Fin j ⊕ Fin (N - j) ≃ Fin N := finSumFinEquiv.trans (finCongr (by omega))
  have el : ∀ a, e (Sum.inl a) = headIdx hj a := fun a => by ext; simp [e, headIdx]
  have er : ∀ k, e (Sum.inr k) = tailIdx hj k := fun k => by ext; simp [e, tailIdx]
  set A := G.submatrix (headIdx hj) (headIdx hj) with hA
  set B := G.submatrix (headIdx hj) (tailIdx hj) with hB
  set D := G.submatrix (tailIdx hj) (tailIdx hj) with hD
  have hb : G.submatrix e e = fromBlocks A B Bᴴ D := by
    ext (a | a) (b | b) <;> simp [el, er, hA, hB, hD]
    exact (hG.1.apply _ _).symm
  have hAp : A.PosDef := hG.submatrix (Fin.castLE_injective hj)
  have hDp : D.PosSemidef := hG.posSemidef.submatrix _
  letI : Invertible A := hAp.isUnit.invertible
  have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef := (PosDef.fromBlocks₁₁ B D hAp).1 (hb ▸ hG.posSemidef.submatrix e)
  have hT : (Bᴴ * A⁻¹ * B).PosSemidef := hAp.inv.posSemidef.conjTranspose_mul_mul_same B
  have hdet : G.det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
    rw [← det_submatrix_equiv_self e, hb, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have h1 := (norm_det_le_of_loewner (H := D - Bᴴ * A⁻¹ * B) (A := D) one_pos
    (by simpa using hT) (by simpa using hDp.add hS)).2.2
  have h2 := Complex.pos_iff.1 hAp.det_pos
  unfold quotNormSq
  rw [← hA, hdet, Complex.mul_re, ← h2.2, zero_mul, sub_zero, mul_div_cancel_left₀ _ h2.1.ne']
  exact (Complex.re_le_norm _).trans (by simpa using h1)
end LevelTowerAlt.MuBd
