-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:34:29.770934+00:00
-- url     : https://prove2.me/submissions/a419ece4-c188-461f-b1c8-5d6a5a7e8da8

import Mathlib
import Definitions.hex_28.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_StatementsGramAtPosDef
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_c2.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_PGramAtPosDef
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c3.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_unique_6a8a51a71da1
import Theorems.hex_87.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_mul_7ea2eb35845c
import Theorems.hex_49.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_isValueAt_d42d141c0dc7
import Theorems.hex_53.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_valAt_eq_ef931fa7190d
import Theorems.hex_5b.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_coeff_unique_6c6be7424f6f
import Theorems.hex_d9.hex_67.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_exists_coeff_5bd353deb38a
import Theorems.hex_d5.hex_50.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_of_isFrameOver_1fe9b1f02d47
import Theorems.hex_96.hex_14.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_iff_ed4af8d9ca80
import Theorems.hex_76.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_mul_6c092d829e24
import Theorems.hex_53.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_one_matrix_b03f818db375
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexOrder
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GramAtPosDef
theorem _root_.solution (D : ComponentData II Ψ K ι Ω E) : GramAtPosDef.Statement D := by
  classical
  intro τ z c f bfr hz hbfr hdom
  have hzX : z ∈ mcPts (mCoordIdeal D.y) \ D.Bd := hz
  have hzP : z ∈ mcPts (mCoordIdeal D.y) := hzX.1
  have hex : ∃ l, InFrameDomain D.y ((D.h τ).chart l) ((D.h τ).fr l) z := (D.h τ).cover z hzX
  have hd : InFrameDomain D.y ((D.h τ).chart hex.choose) ((D.h τ).fr hex.choose) z := hex.choose_spec
  have hbAt := HermMetricEq.isFrameAt_of_isFrameOver hbfr hzP hdom
  obtain ⟨S, hS, hSe⟩ := HermMetricEq.exists_coeff ((D.h τ).isFrame hex.choose) hzP hd hbAt.1
  have hS' : ∃ S' : Matrix (Fin D.N) (Fin D.N) Ω, ∀ q, bfr q = ∑ p, S' p q • (D.h τ).b hex.choose p :=
    ⟨S, hSe⟩
  have hchoose : hS'.choose = S := HermMetricEq.coeff_unique ((D.h τ).isFrame hex.choose).2.2.2.1
    fun q => (hS'.choose_spec q).symm.trans (hSe q)
  have hvals : (Matrix.of fun p q => valAt D.y (hS'.choose p q) z) = HermMetricEq.valM D.y S z := by
    ext p q
    rw [hchoose]
    exact valAt_eq hzP (HermMetricEq.isValueAt_iff.2 ((hS p q).isValueAt hzP))
  have hgram : gramAt (D.h τ) bfr z =
      (HermMetricEq.valM D.y S z)ᴴ * (D.h τ).gram hex.choose z * HermMetricEq.valM D.y S z := by
    rw [gramAt, dif_pos hex, dif_pos hS', hvals]
  choose U hU hUe using fun q =>
    hbAt.2 _ ((HermMetricEq.isFrameAt_of_isFrameOver ((D.h τ).isFrame hex.choose) hzP hd).1 q)
  have hSU : S * Matrix.of (fun p q => U q p) = 1 := by
    refine HermMetricEq.coeff_unique ((D.h τ).isFrame hex.choose).2.2.2.1 fun q => ?_
    have h1 : ∑ p, (1 : Matrix (Fin D.N) (Fin D.N) Ω) p q • (D.h τ).b hex.choose p =
        (D.h τ).b hex.choose q := by
      simp [Matrix.one_apply, ite_smul]
    rw [h1]
    conv_rhs => rw [hUe q]
    simp only [hSe, Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm]
  have hval : HermMetricEq.valM D.y S z * HermMetricEq.valM D.y (Matrix.of fun p q => U q p) z = 1 := by
    ext p q
    have h1 := HermMetricEq.isValueAt_mul (Sz := HermMetricEq.valM D.y S z)
      (Tz := HermMetricEq.valM D.y (Matrix.of fun p q => U q p) z)
      (fun p q => (hS p q).isValueAt hzP) (fun p q => (hU q p).isValueAt hzP) p q
    rw [hSU] at h1
    exact IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt.unique hzP h1 (HermMetricEq.isValueAt_one_matrix p q)
  have hinj : Function.Injective (HermMetricEq.valM D.y S z).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hval))
  rw [hgram]
  exact ((D.h τ).posDef hex.choose z hzX hd).conjTranspose_mul_mul_same hinj
end GramAtPosDef
end GroundTheory.Heights₂.Heights.LowerBoundFree
