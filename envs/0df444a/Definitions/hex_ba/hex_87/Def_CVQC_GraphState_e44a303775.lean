-- Prove2me | Definitions.hex_ba.hex_87.Def_CVQC_GraphState_e44a303775
-- name    : CVQC_GraphState_e44a303775
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T20:33:34.305431+00:00
-- url     : https://prove2.me/theorems/ba878e6b-7bde-5ebb-b13e-565a3dcb8bb8
-- title:
--   Graph Recorded Frame Mean
-- statement:
--   - **Graph Recorded Frame Mean.** A nonnegative common raw weight can be applied to a centered cross estimate before summing either positive reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc



set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif.HNTest.NativeMeasurement

open scoped Classical

/-- A nonnegative common raw weight can be applied to a centered
cross estimate before summing either positive reference. -/
theorem graphRecordedWeightedCentered_le {I O : Type*} [Fintype I] [Fintype O]
    (target : O → ℂ) (output : I → O → ℂ) (weight left right : I → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i) (hLeft : ∀ i, 0 ≤ left i) (hRight : ∀ i, 0 ≤ right i)
    (error : ℝ) (hError : 0 ≤ error)
    (hCross : ∀ i, acceptedL1 (centerAccepted target (output i)) ≤ error * Real.sqrt (left i*right i)) :
    acceptedL1 (centerAccepted target (∑ i, (weight i : ℂ) • output i)) ≤
      error * Real.sqrt ((∑ i, weight i*left i) * (∑ i, weight i*right i)) := by
  have hTriangle : acceptedL1 (centerAccepted target (∑ i, (weight i : ℂ) • output i)) ≤
      ∑ i, weight i * acceptedL1 (centerAccepted target (output i)) := by
    simp only [map_sum,map_smul,acceptedL1,Finset.sum_apply,Pi.smul_apply,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := I))]
    refine Finset.sum_le_sum fun o _ => (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by
      simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hWeight i)]
  have hSqrt (i : I) :
      weight i * Real.sqrt (left i*right i) = Real.sqrt (weight i*left i)*Real.sqrt (weight i*right i) := by
    rw [Real.sqrt_mul (hLeft i),Real.sqrt_mul (hWeight i),Real.sqrt_mul (hWeight i)]
    calc
      _ = (Real.sqrt (weight i))^2 * (Real.sqrt (left i)*Real.sqrt (right i)) :=
        (congrArg (fun z : ℝ => z * (Real.sqrt (left i)*Real.sqrt (right i))) (Real.sq_sqrt (hWeight i))).symm
      _ = _ := by ring
  have hSumPos : 0 ≤ ∑ i, weight i*left i := Finset.sum_nonneg fun i _ => mul_nonneg (hWeight i) (hLeft i)
  calc
    _ ≤ ∑ i, weight i * (error * Real.sqrt (left i*right i)) :=
      hTriangle.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hCross i) (hWeight i))
    _ = error * ∑ i, Real.sqrt (weight i*left i)*Real.sqrt (weight i*right i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hSqrt]; ring
    _ ≤ _ := by
      rw [Real.sqrt_mul hSumPos]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ
        (fun i => mul_nonneg (hWeight i) (hLeft i)) (fun i => mul_nonneg (hWeight i) (hRight i))) hError

/-- Average the original unused replies and public graph angles and
corrections while summing every admitted Bell and source-Kraus record. -/
noncomputable def graphRecordedFrameMean {U B I A T Y : Type*} [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (value : U → B → I → A → T → Y) : Y :=
  scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U, ∑ a : B, if pass a then
    ∑ i : I, (Fintype.card A : ℝ)⁻¹ • ∑ θ : A, (Fintype.card T : ℝ)⁻¹ • ∑ τ : T, value u a i θ τ
  else 0)

private noncomputable def graphRecordedFrameWeight {U B I A T : Type*} [Fintype U] [Fintype A] [Fintype T]
    (scale : ℝ) (pass : B → Prop) (q : U × B × I × A × T) : ℝ :=
  if pass q.2.1 then scale * (Fintype.card U : ℝ)⁻¹ * (Fintype.card A : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹ else 0

private theorem graphRecordedFrameMean_eq_sum {U B I A T Y : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (value : U → B → I → A → T → Y) :
    graphRecordedFrameMean scale pass value =
      ∑ q : U × B × I × A × T, graphRecordedFrameWeight scale pass q • value q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  simp only [graphRecordedFrameMean,graphRecordedFrameWeight,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : pass a
  · simp only [if_pos h,Finset.smul_sum,smul_smul,mul_assoc]
  · simp only [if_neg h,smul_zero,zero_smul,Finset.sum_const_zero]

private theorem graphRecordedFrameMean_eq_guardedSum {U B I A T Y : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (value : U → B → I → A → T → Y) :
    graphRecordedFrameMean scale pass value =
      ∑ q : U × B × I × A × T, graphRecordedFrameWeight scale pass q •
        (if pass q.2.1 then value q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 else 0) := by
  rw [graphRecordedFrameMean_eq_sum]
  exact Finset.sum_congr rfl fun q _ => by
    by_cases h : pass q.2.1
    · rw [if_pos h]
    · simp only [graphRecordedFrameWeight,if_neg h,zero_smul]

/-- Only the admitted original Bell replies are read by the recorded
frame mean. -/
theorem graphRecordedFrameMean_congr {U B I A T Y : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop)
    (left right : U → B → I → A → T → Y)
    (h : ∀ u b i θ τ, pass b → left u b i θ τ = right u b i θ τ) :
    graphRecordedFrameMean scale pass left = graphRecordedFrameMean scale pass right := by
  unfold graphRecordedFrameMean
  apply congrArg (scale • ·)
  apply congrArg ((Fintype.card U : ℝ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : pass b
  · simp only [if_pos ha,h u b _ _ _ ha]
  · simp only [if_neg ha]

/-- Reindex the public angle and terminal correction means on the
same Bell and raw source records. Both original cardinalities agree. -/
theorem graphRecordedFrameMean_reindexPublic {U B I A T A' T' Y : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T] [Fintype A'] [Fintype T']
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (pass' : B → Prop)
    (hPass : ∀ b, pass' b ↔ pass b) (angle : A ≃ A') (correction : T ≃ T')
    (value : U → B → I → A' → T' → Y) :
    graphRecordedFrameMean scale pass' value =
      graphRecordedFrameMean scale pass (fun u b i θ τ => value u b i (angle θ) (correction τ)) := by
  unfold graphRecordedFrameMean
  rw [Fintype.card_congr angle,Fintype.card_congr correction]
  apply congrArg (scale • ·)
  apply congrArg ((Fintype.card U : ℝ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : pass b
  · simp only [if_pos h,if_pos ((hPass b).2 h)]
    refine Finset.sum_congr rfl fun i _ => congrArg ((Fintype.card A' : ℝ)⁻¹ • ·) ?_
    rw [← angle.sum_comp]
    refine Finset.sum_congr rfl fun θ _ => congrArg ((Fintype.card T' : ℝ)⁻¹ • ·) ?_
    exact (correction.sum_comp (value u b i (angle θ))).symm
  · simp only [if_neg h,if_neg (fun h' => h ((hPass b).1 h'))]

/-- Move the complete original ranked roster mean into the common
physical record. The mode profile contributes its exact indicator
while the original full-roster denominator remains in the row. -/
theorem graphRecordedFrameMean_rankedRoster {V U B I A T Y : Type*}
    [Fintype V] [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (profile : V → Prop)
    (value : V → U → B → I → A → T → Y) :
    (Fintype.card V : ℝ)⁻¹ • (∑ v : V, if profile v then graphRecordedFrameMean scale pass (value v) else 0) =
      graphRecordedFrameMean scale pass (fun u a i θ τ =>
        (Fintype.card V : ℝ)⁻¹ • ∑ v : V, if profile v then value v u a i θ τ else 0) := by
  let Record := U × B × I × A × T
  let w (q : Record) := graphRecordedFrameWeight scale pass q
  let val (q : Record) (v : V) := if profile v then value v q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 else 0
  have hGuard (v : V) :
      (if profile v then graphRecordedFrameMean scale pass (value v) else 0) = ∑ q : Record, w q • val q v := by
    by_cases h : profile v
    · rw [if_pos h,graphRecordedFrameMean_eq_sum]
      exact Finset.sum_congr rfl fun q _ => congrArg (w q • ·) (if_pos h).symm
    · simp only [if_neg h,val,smul_zero,Finset.sum_const_zero]
  let d := (Fintype.card V : ℝ)⁻¹
  simp only [hGuard]
  rw [graphRecordedFrameMean_eq_sum]
  change d • (∑ v : V, ∑ q : Record, w q • val q v) = ∑ q : Record, w q • (d • ∑ v : V, val q v)
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum,smul_smul,mul_comm d]

/-- The sum over original source Fourier letters uses the same
unconditional public-angle and terminal-correction means. -/
theorem graphRecordedFrameMean_sumLetters {U B I A T J Y : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T] [Fintype J]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (value : J → U → B → I → A → T → Y) :
    (∑ j : J, graphRecordedFrameMean scale pass (value j)) =
    scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U, ∑ a : B, if pass a then
      ∑ i : I, ∑ j : J, (Fintype.card A : ℝ)⁻¹ • ∑ θ : A, (Fintype.card T : ℝ)⁻¹ • ∑ τ : T, value j u a i θ τ
    else 0) := by
  have hSum : (∑ j : J, graphRecordedFrameMean scale pass (value j)) =
      graphRecordedFrameMean scale pass fun u a i θ τ => ∑ j : J, value j u a i θ τ := by
    simp only [graphRecordedFrameMean_eq_sum,Finset.smul_sum]
    exact Finset.sum_comm
  rw [hSum]
  unfold graphRecordedFrameMean
  apply congrArg (scale • ·)
  apply congrArg ((Fintype.card U : ℝ)⁻¹ • ·)
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => by
    by_cases h : pass a
    · simp only [if_pos h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.smul_sum]
      simp_rw [Finset.sum_comm (s := Finset.univ (α := T)) (t := Finset.univ (α := J))]
      exact Finset.sum_comm
    · simp only [if_neg h]

/-- Apply the fixed public-record signed graph/forest bound before
the actual Bell, raw source and public graph coin means. The two
references keep all their original weights independently. -/
theorem graphRecordedFrameMean_centered_le {U B I A T O : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T] [Fintype O]
    (scale : ℝ) (hScale : 0 ≤ scale) (pass : B → Prop) (target : O → ℂ)
    (output : U → B → I → A → T → O → ℂ) (left right : U → B → I → A → T → ℝ)
    (error : ℝ) (hError : 0 ≤ error)
    (hLeft : ∀ u a i θ τ, pass a → 0 ≤ left u a i θ τ)
    (hRight : ∀ u a i θ τ, pass a → 0 ≤ right u a i θ τ)
    (hCross : ∀ u a i θ τ, pass a →
      acceptedL1 (centerAccepted target (output u a i θ τ)) ≤
        error * Real.sqrt (left u a i θ τ * right u a i θ τ)) :
    acceptedL1 (centerAccepted target (graphRecordedFrameMean scale pass output)) ≤
      error * Real.sqrt (graphRecordedFrameMean scale pass left * graphRecordedFrameMean scale pass right) := by
  let Row := U × B × I × A × T
  let w (q : Row) := graphRecordedFrameWeight scale pass q
  let v (q : Row) := if pass q.2.1 then output q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 else 0
  let l (q : Row) := if pass q.2.1 then left q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 else 0
  let r (q : Row) := if pass q.2.1 then right q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 else 0
  have hw (q : Row) : 0 ≤ w q := by unfold w graphRecordedFrameWeight; split <;> positivity
  have hl (q : Row) : 0 ≤ l q := by
    unfold l
    split
    · exact hLeft _ _ _ _ _ (by assumption)
    · exact le_rfl
  have hr (q : Row) : 0 ≤ r q := by
    unfold r
    split
    · exact hRight _ _ _ _ _ (by assumption)
    · exact le_rfl
  have hv (q : Row) : acceptedL1 (centerAccepted target (v q)) ≤ error * Real.sqrt (l q*r q) := by
    by_cases h : pass q.2.1
    · exact (by simpa only [v,l,r,if_pos h] using hCross _ _ _ _ _ h)
    · simp only [v,l,r,if_neg h,map_zero,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,mul_zero,Real.sqrt_zero,le_refl]
  rw [graphRecordedFrameMean_eq_guardedSum scale pass output,graphRecordedFrameMean_eq_guardedSum scale pass left,
    graphRecordedFrameMean_eq_guardedSum scale pass right]
  have hSmul (c : ℝ) (f : O → ℂ) : (c : ℂ) • f = c • f := by
    ext o
    simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  simpa only [hSmul,smul_eq_mul] using
    graphRecordedWeightedCentered_le target v w l r hw hl hr error hError hv

end QSampVerif.HNTest.NativeMeasurement


