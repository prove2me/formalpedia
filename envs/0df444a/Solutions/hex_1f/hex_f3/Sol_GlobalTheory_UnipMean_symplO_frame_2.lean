-- Prove2me | solution 2 for GlobalTheory.UnipMean.symplO_frame
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:01:38.093567+00:00
-- url     : https://prove2.me/submissions/95f52fbf-7fbc-4563-9f85-038ad36d1968

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
variable {C : Mx D W.rank s} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)} {g g' : GA D W} {c d : ℂ}
theorem hO_eq_trace_aux (D : D7) (S T : HSp D) (x y : WO S T) :
    hO S T x y = (giA S ⬝ (adj y ⬝ (gA T ⬝ x))).trace := by
  simp only [hO, Matrix.trace, Matrix.diag, Matrix.mul_apply, adj, gA, giA, rat, Matrix.map_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem adj_mul_aux (D : D7) {l m n : ℕ} (A : Mx D l m) (B : Mx D m n) : adj (A ⬝ B) = adj B ⬝ adj A := by
  unfold adj
  rw [Matrix.map_mul, Matrix.transpose_mul]

theorem solution (hC : adj C ⬝ (gA W ⬝ C) = 0) (y y' : Mx D s V.rank) :
    symplO V W (C ⬝ y) (C ⬝ y') = 0 := by
  unfold symplO
  rw [hO_eq_trace_aux D V W, adj_mul_aux]
  have h0 : giA V ⬝ (adj y' ⬝ adj C ⬝ (gA W ⬝ (C ⬝ y))) = 0 := by
    have e : adj y' ⬝ adj C ⬝ (gA W ⬝ (C ⬝ y)) = adj y' ⬝ (adj C ⬝ (gA W ⬝ C)) ⬝ y := by
      simp only [Matrix.mul_assoc]
    rw [e, hC, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
  rw [h0, Matrix.trace_zero, mul_zero, map_zero]

