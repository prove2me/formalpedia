-- Prove2me | solution 1 for SYK.MatrixAnalysis.word_schatten_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:44.284641+00:00
-- url     : https://prove2.me/submissions/3d12598c-6e3a-4597-bd64-a03b74bcab54

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_65.hex_bf.Thm_SYK_MatrixAnalysis_normalizedSchattenNorm_mul_le
public import Theorems.hex_04.hex_33.Thm_SYK_MatrixAnalysis_normalizedSchattenNorm_mul_opNorm_le
public import Theorems.hex_e7.hex_e5.Thm_SYK_MatrixAnalysis_normalizedSchattenNorm_opNorm_mul_le
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SYK.MatrixAnalysis.PositiveTrace
open scoped Matrix.Norms.L2Operator
namespace SYK.MatrixAnalysis.ExpAux
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
section
open scoped ComplexOrder
end
end SYK.MatrixAnalysis.ExpAux
namespace SYK.MatrixAnalysis.SVDAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
open Polynomial
private theorem sv_nonneg (T : E →ₗ[𝕜] E) (i : Fin (Module.finrank 𝕜 E)) :
    0 ≤ sv T i := T.singularValues_nonneg i
private theorem singularValues_sum_rpow (T : E →ₗ[𝕜] E) {p : ℝ} (hp : 0 < p) :
    T.singularValues.sum (fun _ s => s ^ p) =
      ∑ i : Fin (Module.finrank 𝕜 E), sv T i ^ p := by
  unfold sv
  have hfin : (∑ i : Fin (Module.finrank 𝕜 E), T.singularValues (i : ℕ) ^ p) =
      ∑ i ∈ Finset.range (Module.finrank 𝕜 E), T.singularValues i ^ p := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hfin]
  refine T.singularValues.sum_of_support_subset
    (s := Finset.range (Module.finrank 𝕜 E)) ?_ (fun _ (s : ℝ) => s ^ p) ?_
  · intro i hi
    by_contra h
    have hz := T.singularValues_of_finrank_le (Nat.le_of_not_gt (Finset.mem_range.not.mp h))
    exact (Finsupp.mem_support_iff.mp hi) hz
  · intro i hi
    simp [Real.zero_rpow hp.ne']
end SYK.MatrixAnalysis.SVDAux
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace Schatten
variable {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end Schatten
namespace SchattenAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SchattenAux
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
private theorem normalizedSchattenNorm_eq_sum {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    normalizedSchattenNorm p A =
      ((∑ i, SVDAux.sv (Matrix.toEuclideanLin A) i ^ p) / (Fintype.card n : ℝ)) ^ (1 / p) := by
  unfold normalizedSchattenNorm Schatten.normalizedNorm Schatten.powerSum
  rw [SVDAux.singularValues_sum_rpow _ hp,
    show (Module.finrank 𝕜 (EuclideanSpace 𝕜 n) : ℝ) = Fintype.card n by
      rw [finrank_euclideanSpace]]
private theorem sum_sv_rpow_nonneg (A : Matrix n n 𝕜) (p : ℝ) :
    0 ≤ ∑ i, SVDAux.sv (Matrix.toEuclideanLin A) i ^ p :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (SVDAux.sv_nonneg _ i) _
section WordBounds
open scoped Nat
private theorem normalizedSchattenNorm_nonneg' {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    0 ≤ normalizedSchattenNorm p A := by
  rw [normalizedSchattenNorm_eq_sum hp]
  exact Real.rpow_nonneg (div_nonneg (sum_sv_rpow_nonneg A p) (Nat.cast_nonneg _)) _
section
open scoped ComplexOrder
end
end WordBounds
end
end SYK.MatrixAnalysis
end
end
end

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
open scoped Nat
namespace SYK.MatrixAnalysis
theorem _root_.solution [Nonempty n] (D : Matrix n n 𝕜) :
    ∀ (N : ℕ) (m : Fin N → Matrix n n 𝕜) (P : Fin N → Prop) [DecidablePred P],
      (∀ i, P i → m i = D) → ∀ (l : ℝ), ((Finset.univ.filter P).card : ℝ) ≤ l →
      ((Finset.univ.filter P).card = 0 →
          ‖(List.ofFn m).prod‖ ≤ ∏ i, if P i then 1 else ‖m i‖) ∧
        (1 ≤ (Finset.univ.filter P).card →
          normalizedSchattenNorm (l / (Finset.univ.filter P).card) (List.ofFn m).prod ≤
            (∏ i, if P i then 1 else ‖m i‖) *
              normalizedSchattenNorm l D ^ (Finset.univ.filter P).card) := by
  intro N
  induction N with
  | zero =>
    intro m P _ _ l _
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    exact le_of_eq (norm_one)
  | succ N ih =>
    intro m P _ hP l hl
    have hcard := Fin.card_filter_univ_succ' P
    obtain ⟨ih1, ih2⟩ := ih (fun i => m i.succ) (fun i => P i.succ) (fun i hi => hP _ hi) l
      (by
        refine le_trans ?_ hl
        rw [hcard]
        exact_mod_cast Nat.le_add_left _ _)
    set c := (Finset.univ.filter fun i : Fin N => P i.succ).card with hc
    set W := (List.ofFn fun i : Fin N => m i.succ).prod with hW
    set wt := ∏ i : Fin N, if P i.succ then 1 else ‖m i.succ‖ with hwt
    have hwt0 : 0 ≤ wt := Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, hcard]
    by_cases h0 : P 0
    · simp only [h0, if_true, one_mul]
      rw [hP 0 h0]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have hl1 : 1 ≤ l := by
        refine le_trans ?_ hl
        rw [hcard]
        simp [h0]
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · simp only [hc0, add_zero, Nat.cast_one, div_one, pow_one]
        calc normalizedSchattenNorm l (D * W) ≤ normalizedSchattenNorm l D * ‖W‖ :=
              normalizedSchattenNorm_mul_opNorm_le hl1 D W
          _ ≤ normalizedSchattenNorm l D * wt :=
              mul_le_mul_of_nonneg_left (ih1 hc0) (normalizedSchattenNorm_nonneg' (by linarith) D)
          _ = wt * normalizedSchattenNorm l D := mul_comm _ _
      · have hcl : (c : ℝ) + 1 ≤ l := by
          have := hl
          rw [hcard] at this
          simpa [h0, add_comm] using this
        have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hcpos
        have hlpos : 0 < l := by linarith
        have hholder := normalizedSchattenNorm_mul_le (p := l) (q := l / c) (r := l / (1 + c))
          hl1 (by rw [le_div_iff₀ (by linarith)]; linarith)
          (by rw [le_div_iff₀ (by linarith)]; linarith)
          (by field_simp) D W
        push_cast
        calc normalizedSchattenNorm (l / (1 + c)) (D * W)
            ≤ normalizedSchattenNorm l D * normalizedSchattenNorm (l / c) W := hholder
          _ ≤ normalizedSchattenNorm l D * (wt * normalizedSchattenNorm l D ^ c) :=
              mul_le_mul_of_nonneg_left (ih2 hcpos) (normalizedSchattenNorm_nonneg' hlpos D)
          _ = wt * normalizedSchattenNorm l D ^ (1 + c) := by ring
    · simp only [h0, if_false, zero_add]
      refine ⟨fun hc0 => ?_, fun hcpos => ?_⟩
      · calc ‖m 0 * W‖ ≤ ‖m 0‖ * ‖W‖ := norm_mul_le _ _
          _ ≤ ‖m 0‖ * wt := mul_le_mul_of_nonneg_left (ih1 hc0) (norm_nonneg _)
      · have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hcpos
        have hcl : (c : ℝ) ≤ l := by
          have := hl
          rw [hcard] at this
          simpa [h0] using this
        calc normalizedSchattenNorm (l / c) (m 0 * W)
            ≤ ‖m 0‖ * normalizedSchattenNorm (l / c) W :=
              normalizedSchattenNorm_opNorm_mul_le
                (by rw [le_div_iff₀ (by linarith)]; linarith) _ _
          _ ≤ ‖m 0‖ * (wt * normalizedSchattenNorm l D ^ c) :=
              mul_le_mul_of_nonneg_left (ih2 hcpos) (norm_nonneg _)
          _ = ‖m 0‖ * wt * normalizedSchattenNorm l D ^ c := by ring
end SYK.MatrixAnalysis
