-- Prove2me | Definitions.hex_12.hex_66.Def_QPCCurvature
-- name    : QPCCurvature
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:43:10.149581+00:00
-- url     : https://prove2.me/theorems/1266175d-d143-59b2-a7fc-e40d1534f1a3
-- title:
--   Uniform control of the integrated comparison
-- statement:
--   The second derivative of entropy is expressed as an integral of resolvents. A rational realization of the matrix words controls the resulting signed integrand uniformly over the memory dimension.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.LogIntegral, Positivity.LogDifference, Positivity.Pencil, Positivity.PencilIntegral, Positivity.Rotated.

import Definitions.hex_ba.hex_81.Def_QPCPencil
import Definitions.hex_ac.hex_8e.Def_QPCEncode
import Definitions.hex_de.hex_8b.Def_QPCSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.PosDef

/- Positivity.LogIntegral -/
section
/-!
# A scalar integral for two different endpoints

Use the compact parameter s = t / (1 + t). The logarithmic divided
difference is the mean reciprocal of the segment from a to b. We
multiply through by the squared displacement, so no convention is
needed at repeated eigenvalues.
-/

noncomputable section
namespace CapacityPositivity.LogIntegral
open MeasureTheory Set

def line (a b s : ℝ) := (1-s)*a + s*b

theorem line_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < line a b s := by
  rcases hs with ⟨h0,h1⟩
  rcases h1.eq_or_lt with h|h
  · simpa [line, h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg h0 hb.le)

theorem continuous_term {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun s => (a-b)^2 / line a b s) (Icc 0 1) := by
  refine continuousOn_const.div ?_ fun _ hs => (line_pos ha hb hs).ne'
  unfold line
  fun_prop

theorem scalar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in (0:ℝ)..1, (a-b)^2 / line a b s) = (a-b)*(Real.log a - Real.log b) := by
  let f (s : ℝ) := (b-a) * Real.log (line a b s)
  have h (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt f ((a-b)^2 / line a b s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hd : HasDerivAt (line a b) (b-a) s := by
      have hh := (((hasDerivAt_id' s).const_sub 1).mul_const a).add
        ((hasDerivAt_id' s).mul_const b)
      rw [show b-a = (-1:ℝ)*a + 1*b by ring]
      exact hh
    have hlog := (hd.log (line_pos ha hb hs).ne').const_mul (b-a)
    rw [show (a-b)^2 / line a b s = (b-a) * ((b-a) / line a b s) by ring]
    exact hlog
  have hc : IntervalIntegrable (fun s => (a-b)^2 / line a b s) volume 0 1 :=
    (continuous_term ha hb).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hc]
  simp only [f, line, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
  ring

variable {I J : Type} [Fintype I] [Fintype J]
  (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
  (w : I → J → ℝ)

def form (s : ℝ) :=
  ∑ i, ∑ j, (a i - b j)^2 / line (a i) (b j) s * w i j

include ha hb in
theorem continuous_form : ContinuousOn (form a b w) (Icc 0 1) := by
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  exact (continuous_term (ha i) (hb j)).mul continuousOn_const

include ha hb in
theorem sum_integral :
    (∫ s in (0:ℝ)..1, form a b w s) =
      ∑ i, ∑ j, (a i - b j)*(Real.log (a i) - Real.log (b j)) * w i j := by
  let g (i : I) (j : J) (s : ℝ) := (a i - b j)^2 / line (a i) (b j) s * w i j
  have c (i : I) (j : J) : ContinuousOn (g i j) (Icc 0 1) :=
    (continuous_term (ha i) (hb j)).mul continuousOn_const
  have c' (i : I) : ContinuousOn (fun s => ∑ j, g i j s) (Icc 0 1) :=
    continuousOn_finsetSum _ fun j _ => c i j
  unfold form
  rw [intervalIntegral.integral_finsetSum (f := fun i s => ∑ j, g i j s)
    (fun i _ => (c' i).intervalIntegrable_of_Icc zero_le_one)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := g i)
    (fun j _ => (c i j).intervalIntegrable_of_Icc zero_le_one)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g, intervalIntegral.integral_mul_const, scalar (ha i) (hb j)]

end CapacityPositivity.LogIntegral
end
end

/- Positivity.LogDifference -/
section
/-!
# The symmetrized logarithmic difference as a pencil integral

The eigenbases of the two endpoints need not agree. Their overlap
matrix is unitary. In the mixed eigenbasis the displacement has
entries (aᵢ − bⱼ) times the corresponding overlap, which accounts
for the weights in the scalar integral.
-/

noncomputable section
namespace CapacityPositivity.LogDifference
open LogSlope LogIntegral
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}

def overlap (ha : A.IsHermitian) (hb : B.IsHermitian) (i j : I) : ℝ :=
  Complex.normSq ((ha.eigenvectorUnitary.valᴴ * hb.eigenvectorUnitary.val) i j)

theorem spectral (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A - B) * (logMatrix A - logMatrix B)).trace.re =
      ∑ i, ∑ j, (ha.eigenvalues i - hb.eigenvalues j) *
        (Real.log (ha.eigenvalues i) - Real.log (hb.eigenvalues j)) * overlap ha hb i j := by
  have aa := trace_cfc_mul ha hb (fun x => x * Real.log x) 1
  have ab := trace_cfc_mul ha hb id Real.log
  have ba := trace_cfc_mul ha hb Real.log id
  have bb := trace_cfc_mul ha hb 1 (fun x => x * Real.log x)
  simp only [cfc_id ℝ A ha.isSelfAdjoint, cfc_id ℝ B hb.isSelfAdjoint,
    cfc_one ℝ A ha.isSelfAdjoint, cfc_one ℝ B hb.isSelfAdjoint, self_log ha, self_log hb,
    id_eq, Pi.one_apply, mul_one, one_mul] at aa ab ba bb
  change (A * logMatrix B).trace.re = _ at ab
  change (logMatrix A * B).trace.re = _ at ba
  rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm B (logMatrix A)]
  simp only [Complex.sub_re, aa, ab, ba, bb, ← Finset.sum_sub_distrib, overlap]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integral (ha : A.PosDef) (hb : B.PosDef) :
    (∫ s in (0:ℝ)..1, form ha.1.eigenvalues hb.1.eigenvalues (overlap ha.1 hb.1) s) =
      ((A - B) * (logMatrix A - logMatrix B)).trace.re := by
  rw [spectral ha.1 hb.1]
  exact sum_integral _ _ ha.eigenvalues_pos hb.eigenvalues_pos _

end CapacityPositivity.LogDifference
end
end

/- Positivity.Pencil -/
section
/-!
# The weighted Sylvester equation in two eigenbases

Left multiplication by A and right multiplication by B are diagonal
in a common matrix basis. Their convex combination has strictly positive
coefficients even at the endpoints. This yields a unique solution for
any rectangular right hand side and a sum formula for its trace pairing.
-/

noncomputable section
namespace CapacityPositivity.Pencil

open LogIntegral
open scoped ComplexOrder Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

section Coordinates
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.PosDef) (hb : B.PosDef)

private theorem unit_left :
    ha.1.eigenvectorUnitary.valᴴ * ha.1.eigenvectorUnitary.val = 1 :=
  ha.1.eigenvectorUnitary.property.1

private theorem unit_right :
    ha.1.eigenvectorUnitary.val * ha.1.eigenvectorUnitary.valᴴ = 1 :=
  ha.1.eigenvectorUnitary.property.2

private theorem left :
    ha.1.eigenvectorUnitary.valᴴ * A =
      Matrix.diagonal (fun i => (ha.1.eigenvalues i : ℂ)) * ha.1.eigenvectorUnitary.valᴴ := by
  let U := ha.1.eigenvectorUnitary.val
  let F := Matrix.diagonal fun i => (ha.1.eigenvalues i : ℂ)
  have he : A = U * F * Uᴴ := ha.1.spectral_theorem
  change Uᴴ * A = F * Uᴴ
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_left ha, Matrix.one_mul]

private theorem right :
    A * ha.1.eigenvectorUnitary.val =
      ha.1.eigenvectorUnitary.val * Matrix.diagonal (fun i => (ha.1.eigenvalues i : ℂ)) := by
  let U := ha.1.eigenvectorUnitary.val
  let F := Matrix.diagonal fun i => (ha.1.eigenvalues i : ℂ)
  have he : A = U * F * Uᴴ := ha.1.spectral_theorem
  change A * U = U * F
  rw [he, Matrix.mul_assoc _ Uᴴ, unit_left ha, Matrix.mul_one]

private def coords (X : Matrix I J ℂ) : Matrix I J ℂ :=
  ha.1.eigenvectorUnitary.valᴴ * X * hb.1.eigenvectorUnitary.val

private def restore (Y : Matrix I J ℂ) : Matrix I J ℂ :=
  ha.1.eigenvectorUnitary.val * Y * hb.1.eigenvectorUnitary.valᴴ

private theorem restored (X : Matrix I J ℂ) : restore ha hb (coords ha hb X) = X := by
  rw [restore, coords, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_right ha, Matrix.one_mul,
    Matrix.mul_assoc, unit_right hb, Matrix.mul_one]

private theorem transformed (Y : Matrix I J ℂ) : coords ha hb (restore ha hb Y) = Y := by
  rw [coords, restore, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_left ha, Matrix.one_mul,
    Matrix.mul_assoc, unit_left hb, Matrix.mul_one]

private theorem coefficient (s : ℝ) (X : Matrix I J ℂ) (i : I) (j : J) :
    coords ha hb ((1-s) • (A * X) + s • (X * B)) i j =
      (line (ha.1.eigenvalues i) (hb.1.eigenvalues j) s : ℂ) * coords ha hb X i j := by
  have hl : coords ha hb (A * X) =
      Matrix.diagonal (fun i => (ha.1.eigenvalues i : ℂ)) * coords ha hb X := by
    rw [coords, ← Matrix.mul_assoc, left ha, coords]
    simp only [Matrix.mul_assoc]
  have hr : coords ha hb (X * B) =
      coords ha hb X * Matrix.diagonal (fun j => (hb.1.eigenvalues j : ℂ)) := by
    rw [coords, Matrix.mul_assoc, Matrix.mul_assoc X, right hb, coords]
    simp only [Matrix.mul_assoc]
  have he : coords ha hb ((1-s) • (A * X) + s • (X * B)) =
      (1-s) • coords ha hb (A * X) + s • coords ha hb (X * B) := by
    rw [coords, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]
    rfl
  rw [he, hl, hr, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul, Complex.real_smul]
  simp only [line, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem equation (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (X D : Matrix I J ℂ) :
    (1-s) • (A * X) + s • (X * B) = D ↔
      ∀ i j, coords ha hb X i j =
        coords ha hb D i j / (line (ha.1.eigenvalues i) (hb.1.eigenvalues j) s : ℂ) := by
  have hinj : Function.Injective (coords ha hb) :=
    Function.LeftInverse.injective (restored ha hb)
  rw [← hinj.eq_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hn := Complex.ofReal_ne_zero.mpr
    (line_pos (ha.eigenvalues_pos i) (hb.eigenvalues_pos j) hs).ne'
  rw [coefficient, eq_div_iff hn, mul_comm]

private theorem trace_coords (X D : Matrix I J ℂ) :
    (Dᴴ * X).trace = (coords ha hb X * (coords ha hb D)ᴴ).trace := by
  simp only [coords, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc _ _ (Dᴴ * _), Matrix.mul_assoc _ hb.1.eigenvectorUnitary.val,
    unit_right hb, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.trace_mul_cycle _ Dᴴ,
    ← Matrix.mul_assoc, unit_right ha, Matrix.one_mul, Matrix.trace_mul_comm]

end Coordinates

/-- Both endpoint equations, as well as every intermediate equation, are invertible. -/
theorem existsUnique (A : Matrix I I ℂ) (B : Matrix J J ℂ) (ha : A.PosDef) (hb : B.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (D : Matrix I J ℂ) :
    ∃! X : Matrix I J ℂ, (1-s) • (A * X) + s • (X * B) = D := by
  let Y := Matrix.of fun i j => coords ha hb D i j /
    (line (ha.1.eigenvalues i) (hb.1.eigenvalues j) s : ℂ)
  refine ⟨restore ha hb Y, ?_, ?_⟩
  · apply (equation ha hb s hs (restore ha hb Y) D).mpr
    rw [transformed]
    exact fun _ _ => rfl
  · intro X hx
    have he : coords ha hb X = Y := Matrix.ext ((equation ha hb s hs X D).mp hx)
    rw [← he, restored]

/-- The trace pairing with the solution is a positive quadratic form. -/
theorem trace_solution (A : Matrix I I ℂ) (B : Matrix J J ℂ) (ha : A.PosDef) (hb : B.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (X D : Matrix I J ℂ)
    (hx : (1-s) • (A * X) + s • (X * B) = D) :
    (Dᴴ * X).trace.re = ∑ i, ∑ j,
      Complex.normSq ((ha.1.eigenvectorUnitary.valᴴ * D * hb.1.eigenvectorUnitary.val) i j) /
        line (ha.1.eigenvalues i) (hb.1.eigenvalues j) s := by
  rw [trace_coords ha hb, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(equation ha hb s hs X D).mp hx, Matrix.conjTranspose_apply, div_mul_eq_mul_div,
    show coords ha hb D i j * star (coords ha hb D i j) =
      (Complex.normSq (coords ha hb D i j) : ℂ) from Complex.mul_conj _,
    ← Complex.ofReal_div, Complex.ofReal_re]
  rfl

/-- For the displacement of the endpoints, the trace pairing is exactly
the scalar form integrated in the logarithmic divided difference. -/
theorem pencil (A B : Matrix I I ℂ) (ha : A.PosDef) (hb : B.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (X : Matrix I I ℂ)
    (hx : (1-s) • (A * X) + s • (X * B) = A - B) :
    ((A - B) * X).trace.re =
      form ha.1.eigenvalues hb.1.eigenvalues
        (fun i j => Complex.normSq ((ha.1.eigenvectorUnitary.valᴴ * hb.1.eigenvectorUnitary.val) i j)) s := by
  have h := trace_solution A B ha hb s hs X (A - B) hx
  rw [Matrix.conjTranspose_sub, ha.1.eq, hb.1.eq] at h
  rw [h, form]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (ha.1.eigenvectorUnitary.valᴴ * (A - B) * hb.1.eigenvectorUnitary.val) i j =
      ((ha.1.eigenvalues i - hb.1.eigenvalues j : ℝ) : ℂ) *
        ((ha.1.eigenvectorUnitary.valᴴ * hb.1.eigenvectorUnitary.val) i j) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, left ha, Matrix.mul_assoc _ B, right hb,
      Matrix.mul_assoc, ← Matrix.mul_assoc ha.1.eigenvectorUnitary.valᴴ,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
    ring
  rw [he, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

end CapacityPositivity.Pencil
end
end

/- Positivity.PencilIntegral -/
section
/-!
# A finite-displacement comparison test

Using two endpoints in place of an infinitesimal displacement allows
the comparison to use the first entropy derivative alone. A violation
yields a strictly positive difference of two pencil forms at one
interior parameter. Conversely a lower bound with positive integral
gives an ensemble witness. Both directions preserve the input type,
including any finite memory.
-/

noncomputable section
namespace CapacityPositivity.PencilIntegral
open Noncomputability Noncomputability.Channel
open Nonadditivity Channels Entropy
open MeasureTheory LogIntegral LogDifference SlopeTest Telescoping
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

variable {I O K B E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype B] [DecidableEq B] [Fintype E]

/-- The variable y parameterizes a line between the two outputs. -/
def Q (ρ σ : DensityMatrix O) (y : ℝ) :=
  form ρ.positive.1.eigenvalues σ.positive.1.eigenvalues
    (overlap ρ.positive.1 σ.positive.1) y

theorem continuous_Q (ρ σ : DensityMatrix O) (hρ : ρ.matrix.PosDef) (hσ : σ.matrix.PosDef) :
    ContinuousOn (Q ρ σ) (Set.Icc 0 1) :=
  continuous_form _ _ hρ.eigenvalues_pos hσ.eigenvalues_pos _

theorem integral_Q (ρ σ : DensityMatrix O) (hρ : ρ.matrix.PosDef) (hσ : σ.matrix.PosDef) :
    (∫ y in (0:ℝ)..1, Q ρ σ y) = jeffreys ρ σ :=
  LogDifference.integral hρ hσ

theorem integral_solution (A B : Matrix I I ℂ) (ha : A.PosDef) (hb : B.PosDef)
    (X : ℝ → Matrix I I ℂ)
    (hX : ∀ y ∈ Set.Ioo (0:ℝ) 1, (1-y) • (A * X y) + y • (X y * B) = A - B) :
    (∫ y in (0:ℝ)..1, ((A - B) * X y).trace.re) =
      ((A - B) * (CFC.log A - CFC.log B)).trace.re := by
  refine Eq.trans (intervalIntegral.integral_congr_Ioo_of_le zero_le_one ?_)
    (LogDifference.integral ha hb)
  exact fun y hy => Pencil.pencil _ _ ha hb y ⟨hy.1.le,hy.2.le⟩ _ (hX y hy)

variable (M : KrausChannel I O K) (N : KrausChannel I B E)

theorem positive_point (hM : Faithful M) (hN : Faithful N)
    (s : Signals I) (h : info N s < info M s) :
    ∃ (ρ σ : DensityMatrix I) (y : ℝ), ρ.matrix.PosDef ∧ σ.matrix.PosDef ∧
      y ∈ Set.Ioo (0:ℝ) 1 ∧ Q (N.output ρ) (N.output σ) y < Q (M.output ρ) (M.output σ) y := by
  obtain ⟨ρ,σ,hρ,hσ,gt⟩ := (slope_iff M N hM hN).mp ⟨s,h⟩
  rw [← integral_Q _ _ (hN ρ hρ) (hN σ hσ), ← integral_Q _ _ (hM ρ hρ) (hM σ hσ)] at gt
  have hm := continuous_Q _ _ (hM ρ hρ) (hM σ hσ)
  have hn := continuous_Q _ _ (hN ρ hρ) (hN σ hσ)
  by_contra! bad
  apply gt.not_ge
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hm.intervalIntegrable_of_Icc zero_le_one) (hn.intervalIntegrable_of_Icc zero_le_one)
  exact fun y hy => bad ρ σ y hρ hσ hy

theorem witness_of_lower (ρ σ : DensityMatrix I)
    (hMρ : (M.output ρ).matrix.PosDef) (hMσ : (M.output σ).matrix.PosDef)
    (hNρ : (N.output ρ).matrix.PosDef) (hNσ : (N.output σ).matrix.PosDef)
    (g : ℝ → ℝ) (hc : ContinuousOn g (Set.Icc 0 1)) (hg : 0 < ∫ y in (0:ℝ)..1, g y)
    (h : ∀ y ∈ Set.Ioo (0:ℝ) 1, g y ≤
      Q (M.output ρ) (M.output σ) y - Q (N.output ρ) (N.output σ) y) :
    ∃ s : Signals I, info N s < info M s := by
  apply witness_of_jeffreys M N ρ σ hMρ hMσ hNρ hNσ
  have hm : IntervalIntegrable (Q (M.output ρ) (M.output σ)) volume 0 1 :=
    (continuous_Q _ _ hMρ hMσ).intervalIntegrable_of_Icc zero_le_one
  have hn : IntervalIntegrable (Q (N.output ρ) (N.output σ)) volume 0 1 :=
    (continuous_Q _ _ hNρ hNσ).intervalIntegrable_of_Icc zero_le_one
  rw [← sub_pos, ← integral_Q _ _ hMρ hMσ, ← integral_Q _ _ hNρ hNσ,
    ← intervalIntegral.integral_sub hm hn]
  exact hg.trans_le (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hc.intervalIntegrable_of_Icc zero_le_one) (hm.sub hn) h)

end CapacityPositivity.PencilIntegral
end
end

/- Positivity.Rotated -/
section
/-!
# The prepared output pencil in the two memory bases

Multiplying the equation by the common output dimension removes the
normalizing factor on every prepared state. The displacement is rotated
on the left and right by different unitaries, preserving its pairing
with the solution.
-/

noncomputable section
namespace CapacityPositivity.Coordinates

open Nonadditivity Entropy Channels Preparation Telescoping PencilIntegral
open Matrix
open scoped ComplexOrder Kronecker

variable {I O L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype L] [DecidableEq L]

def assemble (R : I → Matrix O O ℂ) (X : I → Matrix L L ℂ) :=
  ∑ i, R i ⊗ₖ X i

private def liftBasis (O : Type) [DecidableEq O] (U : unitary (Matrix L L ℂ)) :=
  (1 : Matrix O O ℂ) ⊗ₖ U.val

private theorem lift_right (U : unitary (Matrix L L ℂ)) :
    liftBasis O U * (liftBasis O U)ᴴ = 1 := by
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [liftBasis, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, hu, one_kronecker_one]

omit [DecidableEq I] in
private theorem rotate (R : I → Matrix O O ℂ) (X : I → Matrix L L ℂ)
    (U V : unitary (Matrix L L ℂ)) :
    (liftBasis O U)ᴴ * assemble R X * liftBasis O V =
      assemble R (fun i => U.valᴴ * X i * V.val) := by
  simp only [assemble, Matrix.mul_sum, Matrix.sum_mul, liftBasis, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem scaled (S : I → DensityMatrix O) (R : I → Matrix O O ℂ) (d : ℝ)
    (hR : ∀ i, d • (S i).matrix = R i) (ρ : DensityMatrix (I × L)) :
    d • (((channel S).tensor (keep L)).output ρ).matrix = assemble R (block ρ) := by
  rw [Preparation.output, Finset.smul_sum, assemble]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_kronecker, hR]

private theorem rotate_pencil {A B : Matrix L L ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (U V : Matrix L L ℂ) (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1)
    (d s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ X : Matrix L L ℂ,
      (1-s) • (Uᴴ * (d • A) * U * X) + s • (X * (Vᴴ * (d • B) * V)) =
        Uᴴ * (d • A - d • B) * V ∧
      ((Uᴴ * (d • A - d • B) * V)ᴴ * X).trace.re =
        d * LogIntegral.form ha.1.eigenvalues hb.1.eigenvalues
          (LogDifference.overlap ha.1 hb.1) s := by
  obtain ⟨Y,hY,_⟩ := Pencil.existsUnique A B ha hb s hs (A-B)
  refine ⟨Uᴴ * Y * V,?_,?_⟩
  · have he : (1-s) • ((d • A) * Y) + s • (Y * (d • B)) = d • A - d • B := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm (1-s) d, smul_comm s d, ← smul_add,
        hY, smul_sub]
    rw [← he, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U Uᴴ, hu, Matrix.mul_one, Matrix.mul_assoc _ V Vᴴ, hv, Matrix.mul_one]
  · rw [← smul_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_smul, star_trivial, conjTranspose_sub, ha.1.eq, hb.1.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U Uᴴ, hu, Matrix.mul_one, Matrix.trace_mul_comm _ V,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.smul_mul,
      Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    exact congrArg (d * ·) (Pencil.pencil A B ha hb s hs Y hY)

theorem rotated (C : Coordinates I L) (ρ σ : DensityMatrix (I × L))
    (U V : unitary (Matrix L L ℂ)) (hc : C.Represents ρ σ U V)
    (S : I → DensityMatrix O) (R : I → Matrix O O ℂ) (d : ℝ)
    (hR : ∀ i, d • (S i).matrix = R i)
    (ha : (((channel S).tensor (keep L)).output ρ).matrix.PosDef)
    (hb : (((channel S).tensor (keep L)).output σ).matrix.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ X : Matrix (O × L) (O × L) ℂ,
      (1-s) • (assemble R C.row.part * X) + s • (X * assemble R C.col.part) =
        assemble R C.diff ∧
      ((assemble R C.diff)ᴴ * X).trace.re =
        d * Q (((channel S).tensor (keep L)).output ρ)
          (((channel S).tensor (keep L)).output σ) s := by
  have he : assemble R (block ρ) - assemble R (block σ) =
      assemble R (fun i => block ρ i - block σ i) := by
    rw [assemble, assemble, assemble, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ext ⟨a,b⟩ ⟨u,w⟩ : 1
    rw [Matrix.sub_apply, kronecker_apply, kronecker_apply, kronecker_apply, Matrix.sub_apply,
      mul_sub]
  have h := rotate_pencil ha hb (liftBasis O U) (liftBasis O V)
    (lift_right U) (lift_right V) d s hs
  rw [scaled S R d hR ρ, scaled S R d hR σ, he, rotate, rotate, rotate, ← funext hc.1,
    ← funext hc.2.1, ← funext hc.2.2] at h
  exact h

end CapacityPositivity.Coordinates
end
end

/- Positivity.Conjugate -/
section
/-!
# Conjugating the output pencil

The same diagonal weight is applied to every output block. Conjugation
turns the two weighted multiplications into the action of the normalized
row and column effects. These identities apply to arbitrary prepared
matrices before separating the identity from each perturbation.
-/

noncomputable section
namespace CapacityPositivity.Coordinates

open Matrix CapacityPositivity.Bundle FilterVector
open scoped ComplexOrder Kronecker

variable {I O L : Type} [Fintype I] [Fintype O] [DecidableEq O] [Fintype L] [DecidableEq L]

def weight (C : Coordinates I L) (s : ℝ) (O : Type) [DecidableEq O] :=
  (1 : Matrix (O × O) (O × O) ℂ) ⊗ₖ C.W s

variable (C : Coordinates I L) {s : ℝ}

omit [Fintype O] [Fintype L] in
theorem weight_star (s : ℝ) :
    (C.weight s O)ᴴ = C.weight s O := by
  rw [weight, conjTranspose_kronecker, conjTranspose_one, C.W_star]

theorem preimage (hs : s ∈ Set.Ioo (0:ℝ) 1) (x : (O × O) × L × L → ℂ) :
    ∃ y, C.weight s O *ᵥ y = x := by
  let P := FilterVector.diag (fun p => Real.sqrt (C.den s p))
  have hinv : C.W s * P = 1 := by
    unfold P
    rw [W, FilterVector.diag_mul]
    have he (p : L × L) : (Real.sqrt (C.den s p))⁻¹ * Real.sqrt (C.den s p) = 1 :=
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (C.den_pos hs p)).ne'
    simp only [he, FilterVector.diag, Complex.ofReal_one, diagonal_one]
  refine ⟨((1 : Matrix (O × O) (O × O) ℂ) ⊗ₖ P) *ᵥ x, ?_⟩
  rw [mulVec_mulVec, weight, ← mul_kronecker_mul, hinv, Matrix.one_mul, one_kronecker_one,
    one_mulVec]

theorem weight_rhs (s : ℝ) (R : I → Matrix O O ℂ) :
    C.weight s O *ᵥ group (assemble R C.diff) = C.rhs s R := by
  simp only [weight, assemble, group_sum, group_kron, Matrix.mulVec_sum, one_pure, rhs, raw]
  rfl

private theorem one_weight {M : Type} [Fintype M] [DecidableEq M]
    (W X : Matrix M M ℂ) (D : Matrix (O × O) (O × O) ℂ) (c : ℝ) (y : (O × O) × M → ℂ) :
    ((1 : Matrix (O × O) (O × O) ℂ) ⊗ₖ W) *ᵥ
      (c • ((D ⊗ₖ X) *ᵥ (((1 : Matrix (O × O) (O × O) ℂ) ⊗ₖ W) *ᵥ y))) =
    (D ⊗ₖ (W * (c • X) * W)) *ᵥ y := by
  rw [← Matrix.smul_mulVec, ← kronecker_smul, mulVec_mulVec, mulVec_mulVec,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc W]

theorem conjugate_eq (s : ℝ) (R : I → Matrix O O ℂ) (X : Matrix (O × L) (O × L) ℂ)
    (y : (O × O) × L × L → ℂ) (hy : C.weight s O *ᵥ y = group X) :
    C.weight s O *ᵥ group ((1-s) • (assemble R C.row.part * X) +
      s • (X * assemble R C.col.part)) = C.U s R *ᵥ y := by
  simp only [assemble, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, group_add, group_sum,
    group_smul, group_left, group_right, ← hy, weight, Matrix.mulVec_add, Matrix.mulVec_sum,
    one_weight, U, Matrix.sum_mulVec, add_mulVec, Finset.sum_add_distrib]
  rfl

omit [Fintype O] in
theorem U_add (s : ℝ) (D E : I → Matrix O O ℂ) :
    C.U s (fun i => D i + E i) = C.U s D + C.U s E := by
  rw [U, U, U, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [left, right, transpose_add, add_kronecker, kronecker_add]
  abel

omit [Fintype O] in
theorem U_one (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    C.U s (fun _ => (1 : Matrix O O ℂ)) = 1 := by
  simp only [U, left, right, transpose_one, one_kronecker_one, ← kronecker_add]
  conv => rhs; rw [← one_kronecker_one (m := O × O) (n := L × L), ← C.sum_AB hs]
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  rw [Matrix.sum_apply]
  simp only [kronecker_apply, Finset.mul_sum, Matrix.sum_apply]

end CapacityPositivity.Coordinates
end
end

/- Positivity.Resolvent -/
section
/-!
# Exact finite-displacement resolvent identity

The first term is independent of the preparation channel. It disappears
under any signed combination of prepared channels of total weight zero.
The exact equation for the remainder is convenient for finite Neumann
expansions with a dimension-independent error bound.
-/

noncomputable section
namespace CapacityPositivity.Coordinates

open Nonadditivity Entropy Channels Preparation Telescoping PencilIntegral
open Matrix CapacityPositivity.Bundle FilterVector
open scoped ComplexOrder Kronecker

variable {I O L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype L] [DecidableEq L]

theorem resolvent (C : Coordinates I L) (ρ σ : DensityMatrix (I × L))
    (U V : unitary (Matrix L L ℂ)) (hc : C.Represents ρ σ U V)
    (S : I → DensityMatrix O) (D : I → Matrix O O ℂ)
    (hD : ∀ i, (Fintype.card O : ℝ) • (S i).matrix = 1 + D i)
    (ht : ∀ i, (D i).trace = 0)
    (ha : (((channel S).tensor (keep L)).output ρ).matrix.PosDef)
    (hb : (((channel S).tensor (keep L)).output σ).matrix.PosDef)
    (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∃ r : (O × O) × L × L → ℂ, (1 + C.U s D) *ᵥ r = C.z s D ∧
      (Fintype.card O : ℝ) * Q (((channel S).tensor (keep L)).output ρ)
        (((channel S).tensor (keep L)).output σ) s =
      (Fintype.card O : ℝ) * length (C.total s) ^ 2 + pair (C.z s D) r := by
  let R := fun i => 1 + D i
  have hd (i : I) : (D i).IsHermitian := by
    have he := congrArg Matrix.conjTranspose (hD i)
    rw [conjTranspose_smul, star_trivial, (S i).positive.1.eq, hD i, conjTranspose_add,
      conjTranspose_one] at he
    exact (add_left_cancel he).symm
  obtain ⟨X,hX,hQ⟩ := C.rotated ρ σ U V hc S R _ hD ha hb s ⟨hs.1.le,hs.2.le⟩
  obtain ⟨y,hy⟩ := C.preimage hs (group X)
  have he := (C.conjugate_eq s R X y hy).symm
  rw [hX, C.weight_rhs] at he
  have hop : C.U s R = 1 + C.U s D := by
    rw [show R = (fun i => (1 : Matrix O O ℂ) + D i) from rfl,
      C.U_add s (fun _ => 1) D, C.U_one hs]
  rw [hop] at he
  obtain ⟨r,hr,hform⟩ := C.remove_base D hs hd ht y he
  refine ⟨r,hr,?_⟩
  rw [← hQ, ← hform]
  change _ = pair (C.rhs s R) y
  rw [pair, ← C.weight_rhs, star_mulVec, C.weight_star, ← dotProduct_mulVec, hy, group_dot]

end CapacityPositivity.Coordinates
end
end

/- Positivity.CyclePrepare -/
section
/-!
# Evaluating the cycle through a physical preparation channel

We regroup each perturbation by edges instead of by letters, so a
zero label uses the sum of all letters. Subtracting the maximally
mixed preparation removes the constant term in the resolvent.
-/

noncomputable section
namespace CapacityPositivity.Cycle

open Nonadditivity Entropy Channels Preparation Telescoping PencilIntegral
open Matrix CapacityPositivity.Bundle FilterVector
open scoped ComplexOrder Kronecker

variable {n o d : ℕ} [NeZero n] {L : Type} [Fintype L] [DecidableEq L]
  (hd : n ≤ o) (hn : 2 ≤ n) (label : Fin n → ℕ) (h : ℝ) (hh : |h| * n ≤ 1/2)
  (S : Finset (Fin n)) (C : Coordinates (Fin d) L) (s : ℝ)

theorem z_cycle : C.z s (cycleD label h S) =
    h • ∑ e ∈ S, tensor (adj e) (pick (C.v s) (label e)) := by
  funext x
  simp only [Coordinates.z, tensor, flat, cycleD, pick, Finset.sum_filter, Finset.sum_apply,
    Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : label e = 0 ∨ label e = i.val+1 <;> simp [hi]
  ring

theorem U_cycle : C.U s (cycleD label h S) =
    h • ∑ e ∈ S, factor (fun e => pick (C.A s) (label e)) (fun e => pick (C.B s) (label e)) e := by
  ext i j : 1
  simp only [Coordinates.U, left, right, factor, cycleD, pick, Finset.sum_filter, Matrix.sum_apply,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Complex.real_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : label e = 0 ∨ label e = a.val+1 <;> simp [ha]
  ring

variable (ρ σ : DensityMatrix (Fin d × L)) (U V : unitary (Matrix L L ℂ))
  (hc : C.Represents ρ σ U V)
  (hρ : ∃ i, (block ρ i).PosDef) (hσ : ∃ j, (block σ j).PosDef)

include hc hρ hσ in
theorem mixed_value (ho : 0 < o) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (o:ℝ) * Q (((channel (fun _ : Fin d => Signed.mixed ho)).tensor (keep L)).output ρ)
      (((channel (fun _ : Fin d => Signed.mixed ho)).tensor (keep L)).output σ) t =
    (o:ℝ) * length (C.total t)^2 := by
  obtain ⟨i,hi⟩ := hρ
  obtain ⟨j,hj⟩ := hσ
  have hD (_a : Fin d) : (Fintype.card (Fin o) : ℝ) • (Signed.mixed ho).matrix =
      1 + (0 : Matrix (Fin o) (Fin o) ℂ) := by
    rw [Fintype.card_fin, Signed.mixed]
    simp only [smul_smul, mul_inv_cancel₀ (by positivity : (o:ℝ) ≠ 0), one_smul, add_zero]
  obtain ⟨r,_,hr⟩ := C.resolvent ρ σ U V hc (fun _ => Signed.mixed ho) (fun _ => 0)
    hD (fun _ => Matrix.trace_zero _ _)
    (output_pd _ ρ i (Signed.mixed_pd ho) hi)
    (output_pd _ σ j (Signed.mixed_pd ho) hj) t ht
  have hz : C.z t (fun _ => (0 : Matrix (Fin o) (Fin o) ℂ)) = 0 := by
    funext x
    simp [Coordinates.z, Finset.sum_apply, tensor, flat]
  simpa only [hz, Fintype.card_fin, pair, star_zero, zero_dotProduct, Complex.zero_re, add_zero]
    using hr

include hc hρ hσ in
/-- Subtract the common preparation and restrict the resulting equation to
the active vertices. The equations use the memory dimension of the input. -/
theorem evaluates (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Evaluates (factor (fun e => pick (C.A t) (label e)) (fun e => pick (C.B t) (label e)))
      (fun e => tensor (adj e) (pick (C.v t) (label e))) h
      (fun S => (o:ℝ) * (Q (((channel (states hd hn label h hh S)).tensor (keep L)).output ρ)
        (((channel (states hd hn label h hh S)).tensor (keep L)).output σ) t -
        Q (((channel (fun _ : Fin d => Signed.mixed (o:=o) (by omega))).tensor (keep L)).output ρ)
          (((channel (fun _ : Fin d => Signed.mixed (o:=o) (by omega))).tensor (keep L)).output σ) t)) := by
  have ho : 0 < o := by omega
  have hbase := mixed_value C ρ σ U V hc hρ hσ ho t ht
  obtain ⟨i,hi⟩ := hρ
  obtain ⟨j,hj⟩ := hσ
  intro T
  have htr (a : Fin d) : (pad hd (cycleD label h T a)).trace = 0 := by
    rw [pad_trace, cycleD, perturbation_trace hn]
  obtain ⟨r,he,hq⟩ := C.resolvent ρ σ U V hc (states hd hn label h hh T)
    (fun a => pad hd (cycleD label h T a)) (states_scaled hd hn label h hh T) htr
    (output_pd _ ρ i (states_pd hd hn label h hh T i) hi)
    (output_pd _ σ j (states_pd hd hn label h hh T j) hj) t ht
  obtain ⟨u,hu,hr⟩ := restrict_solution hd C t (cycleD label h T) r he
  rw [Fintype.card_fin, hr] at hq
  rw [U_cycle, z_cycle] at hu
  refine ⟨u,hu,?_⟩
  dsimp only
  rw [mul_sub, hq, hbase, z_cycle, add_sub_cancel_left]

end CapacityPositivity.Cycle
end
end

/- Positivity.SignedValue -/
section
/-! # Pencil values of signed batches -/

noncomputable section
namespace CapacityPositivity.Signed

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels Telescoping
open scoped ComplexOrder

variable {d o n : ℕ}

def component (T : Fin d → DensityMatrix (Fin o))
    (ρ σ : DensityMatrix (Fin d × Fin n)) (s : ℝ) : ℝ :=
  PencilIntegral.Q (((Preparation.channel T).tensor (keep (Fin n))).output ρ)
    (((Preparation.channel T).tensor (keep (Fin n))).output σ) s

variable (ho : 0 < o) (b : Batch) (S : Family b d o)

def value (ρ σ : DensityMatrix (Fin d × Fin n)) (s : ℝ) : ℝ :=
  ∑ u : Fin b.length, (coeff b u).val *
    (component (S u) ρ σ s - component (fun _ => mixed ho) ρ σ s)

end CapacityPositivity.Signed
end
end

/- Positivity.SignedRealize -/
section
/-!
# Addition and reindexing of signed batches

A single family of strictly positive preparations must work in every
memory dimension and on every pair of inputs. Appending two batches
retains their preparations and adds the two functionals pointwise.
-/

noncomputable section
namespace CapacityPositivity.Signed

open Noncomputability
open Nonadditivity Entropy
open scoped ComplexOrder

abbrev Functional (d : ℕ) :=
  ∀ n : ℕ, DensityMatrix (Fin d × Fin n) → DensityMatrix (Fin d × Fin n) → ℝ → ℝ

def Realizes {d o : ℕ} (ho : 0 < o) (b : Batch) (F : Functional d) : Prop :=
  ∃ S : Family b d o, Positive b S ∧ Reads b S ∧
    ∀ n ρ σ s, value ho b S ρ σ s = F n ρ σ s

namespace Realizes

variable {d o : ℕ} {ho : 0 < o} {b c : Batch} {F G : Functional d}

theorem congr (h : Realizes ho b F) (he : ∀ n ρ σ s, F n ρ σ s = G n ρ σ s) :
    Realizes ho b G := by
  rw [← show F = G from funext fun n => funext fun ρ => funext fun σ => funext (he n ρ σ)]
  exact h

theorem nil (ho : 0 < o) : Realizes (d := d) ho [] (fun _ _ _ _ => 0) := by
  refine ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u, fun u => Fin.elim0 u, ?_⟩
  intro n ρ σ s
  simp [value]

theorem of_equiv {α : Type} [Fintype α] (ho : 0 < o) (b : Batch)
    (e : Fin b.length ≃ α) (w : α → ℝ) (S : α → Fin d → DensityMatrix (Fin o))
    (hw : ∀ u : Fin b.length, (coeff b u).val = w (e u))
    (hS : ∀ a i, (S a i).matrix.PosDef) (hr : Reads b (fun u => S (e u))) :
    Realizes ho b (fun _ ρ σ s =>
      ∑ a, w a * (component (S a) ρ σ s - component (fun _ => mixed ho) ρ σ s)) := by
  refine ⟨_, fun u i => hS (e u) i, hr, ?_⟩
  intro n ρ σ s
  simp only [value, hw]
  exact e.sum_comp (fun a => w a *
    (component (S a) ρ σ s - component (fun _ => mixed ho) ρ σ s))

private def splice (b c : Batch) :
    Fin b.length ⊕ Fin c.length ≃ Fin (b ++ c).length :=
  finSumFinEquiv.trans (finCongr List.length_append.symm)

private theorem splice_get (b c : Batch) (u : Fin b.length ⊕ Fin c.length) :
    (b ++ c).get (splice b c u) = Sum.elim b.get c.get u := by
  cases u with
  | inl i =>
    change (b ++ c)[i.val]'(by simp; omega) = b[i.val]
    rw [List.getElem_append_left i.isLt]
  | inr j =>
    change (b ++ c)[b.length+j.val]'(by simp) = c[j.val]
    rw [List.getElem_append_right (by omega)]
    simp

private theorem coeff_get (b : Batch) (u : Fin b.length) :
    coeff b u = (b.get u).1 := by
  simp [coeff, List.getD_eq_getElem?_getD, u.isLt]

private theorem state_get (b : Batch) (u : Fin b.length) (i x y : ℕ) :
    FlagCode.state (b.map Prod.snd) u i x y =
      ((((b.get u).2.getD i []).getD x []).getD y (0,0,0)) := by
  simp [FlagCode.state, List.getD_eq_getElem?_getD, u.isLt]

theorem append (hb : Realizes ho b F) (hc : Realizes ho c G) :
    Realizes ho (b ++ c) (fun n ρ σ s => F n ρ σ s + G n ρ σ s) := by
  obtain ⟨S,hS,hR,hF⟩ := hb
  obtain ⟨T,hT,hU,hG⟩ := hc
  let w := Sum.elim (fun i : Fin b.length => (coeff b i).val)
    (fun j : Fin c.length => (coeff c j).val)
  refine (of_equiv ho (b ++ c) (splice b c).symm w (Sum.elim S T) ?_ ?_ ?_).congr ?_
  · intro u
    obtain ⟨p,rfl⟩ := (splice b c).surjective u
    rw [Equiv.symm_apply_apply, coeff_get, splice_get]
    cases p <;> simp only [w, Sum.elim_inl, Sum.elim_inr, coeff_get]
  · rintro (i | j)
    · exact hS i
    · exact hT j
  · intro u i x y
    obtain ⟨p,rfl⟩ := (splice b c).surjective u
    simp only [Equiv.symm_apply_apply, state_get, splice_get]
    cases p with
    | inl j => simpa only [state_get, Sum.elim_inl] using hR j i x y
    | inr j => simpa only [state_get, Sum.elim_inr] using hU j i x y
  · intro n ρ σ s
    rw [Fintype.sum_sum_type, ← hF, ← hG]
    rfl

theorem flatMap {α : Type*} (l : List α) (b : α → Batch) (F : α → Functional d)
    (h : ∀ x ∈ l, Realizes ho (b x) (F x)) :
    Realizes ho (l.flatMap b) (fun n ρ σ s => (l.map fun x => F x n ρ σ s).sum) := by
  induction l with
  | nil => exact nil ho
  | cons x l ih =>
    exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem range (a : ℕ) (b : ℕ → Batch) (F : ℕ → Functional d)
    (h : ∀ i < a, Realizes ho (b i) (F i)) :
    Realizes ho ((List.range a).flatMap b)
      (fun n ρ σ s => ∑ i : Fin a, F i.val n ρ σ s) := by
  refine (flatMap (List.range a) b F (fun i hi => h i (List.mem_range.mp hi))).congr ?_
  intro n ρ σ s
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]

theorem rangeFin (a : ℕ) (b : ℕ → Batch) (F : Fin a → Functional d)
    (h : ∀ i : Fin a, Realizes ho (b i.val) (F i)) :
    Realizes ho ((List.range a).flatMap b)
      (fun n ρ σ s => ∑ i : Fin a, F i n ρ σ s) := by
  let G : ℕ → Functional d := fun i => if hi : i < a then F ⟨i,hi⟩ else fun _ _ _ _ => 0
  have hg (i : ℕ) (hi : i < a) : G i = F ⟨i,hi⟩ := dif_pos hi
  refine (range a b G (fun i hi => by rw [hg i hi]; exact h ⟨i,hi⟩)).congr ?_
  intro n ρ σ s
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg i i.isLt]

theorem flatMapMem {α : Type*} (l : List α) (b : α → Batch)
    (F : ∀ x, x ∈ l → Functional d) (h : ∀ x hx, Realizes ho (b x) (F x hx)) :
    Realizes ho (l.flatMap b) (fun n ρ σ s =>
      ∑ i : Fin l.length, F (l.get i) (List.get_mem _ _) n ρ σ s) := by
  classical
  let G : α → Functional d := fun x => if hx : x ∈ l then F x hx else fun _ _ _ _ => 0
  have hg (x : α) (hx : x ∈ l) : G x = F x hx := dif_pos hx
  refine (flatMap l b G (fun x hx => by rw [hg x hx]; exact h x hx)).congr ?_
  intro n ρ σ s
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < l.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem]
    rw [hg l[i] (List.getElem_mem hi')]

theorem tabulate (ho : 0 < o) (a H : ℕ) (l : List ℕ) (c : Fraction) [NeZero l.length]
    (hn : 2 ≤ l.length) (hd : l.length ≤ o) (hH : 0 < H)
    (hh : |(H:ℝ)⁻¹| * l.length ≤ 1/2) :
    Realizes (d := a+2) ho (Tabulate.batch a o H l c) (fun _ ρ σ s =>
      ∑ S : Finset (Fin l.length),
        c.val * o * (-1) ^ (l.length - 2) * (H:ℝ) ^ l.length * (-1) ^ (l.length - S.card) *
        (component (Cycle.states hd hn l.get (H:ℝ)⁻¹ hh S) ρ σ s -
          component (fun _ => mixed ho) ρ σ s)) := by
  refine of_equiv ho _ (Tabulate.subset a o H l c)
    (fun S => c.val * o * (-1) ^ (l.length - 2) * (H:ℝ) ^ l.length * (-1) ^ (l.length - S.card))
    (Cycle.states hd hn l.get (H:ℝ)⁻¹ hh)
    (Tabulate.coeff_val a o H l c) (Cycle.states_pd hd hn l.get (H:ℝ)⁻¹ hh) ?_
  intro u i x y
  rw [Cycle.states_matrix, one_div, Tabulate.entry_val a o H l c hn hd hH]

end Realizes
end CapacityPositivity.Signed
end
end

/- Positivity.Realization -/
section
/-!
# Exact implementation of the finite-difference functionals

The common output dimension cancels in the signed weights. Each term
therefore contributes precisely the scaled finite difference of the
resolvent remainder, including its Neumann sign.
-/

noncomputable section
namespace CapacityPositivity.Readout

open Nonadditivity Entropy Noncomputability Preparation FilterVector
open CapacityPositivity.Cycle Signed
open scoped Matrix ComplexOrder

variable (a : ℕ) (e : Words.Expr)

theorem width_pos : 0 < width a e := lt_of_lt_of_le (by decide : 0 < 2) (width_ge _ _)

theorem step_small {n : ℕ} (hn : n ≤ width a e) :
    |step a e| * n ≤ 1/2 := by
  rw [abs_of_pos (step_pos a e)]
  exact (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α := ℝ) n)] :
    (n:ℝ) ≤ 2*n) (step_pos a e).le).trans (step_size a e hn)

abbrev State (a n : ℕ) := DensityMatrix (Fin (a+2) × Fin n)

variable {a} {n : ℕ}

def Regular (ρ σ : State a n) (C : Coordinates (Fin (a+2)) (Fin n)) : Prop :=
  (∃ U V, C.Represents ρ σ U V) ∧
  (∃ i, (block ρ i).PosDef) ∧ ∃ i, (block σ i).PosDef

variable (a)

def sample (l : List ℕ) [NeZero l.length] (hn : 2 ≤ l.length)
    (hd : l.length ≤ width a e) (ρ σ : State a n) (s : ℝ) (S : Finset (Fin l.length)) :=
  (width a e : ℝ) * (component (states hd hn l.get (step a e) (step_small a e hd) S) ρ σ s -
    component (fun _ => mixed (width_pos a e)) ρ σ s)

theorem sample_spec (l : List ℕ) [NeZero l.length] (hn : 2 ≤ l.length)
    (hd : l.length ≤ width a e) (ρ σ : State a n) (C : Coordinates (Fin (a+2)) (Fin n))
    (hc : Regular ρ σ C) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    Evaluates (factorAt C s l.get) (endpoint C s l.get) (step a e) (sample a e l hn hd ρ σ s) := by
  obtain ⟨⟨U,V,hr⟩,hρ,hσ⟩ := hc
  exact evaluates hd hn l.get (step a e) (step_small a e hd) C ρ σ U V hr hρ hσ s hs

theorem sample_realized (l : List ℕ) [NeZero l.length] (hn : 2 ≤ l.length)
    (hd : l.length ≤ width a e) (c : Fraction) :
    Realizes (d := a+2) (width_pos a e) (Tabulate.batch a (width a e) (denom a e) l c)
      (fun _ ρ σ s => c.val * Cycle.estimate (step a e) (sample a e l hn hd ρ σ s)) := by
  refine (Realizes.tabulate (width_pos a e) a _ l c hn hd (denom_pos a e)
    (step_small a e hd)).congr ?_
  intro n ρ σ s
  simp only [Cycle.estimate, difference, step, inv_pow, div_inv_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  unfold sample step
  ring

def single (p : Term) (hp : p ∈ e) : Functional (a+2) :=
  have : NeZero (labels a p.2).length := ⟨(lt_of_lt_of_le (by decide : 0 < 2)
    (labels_length a _)).ne'⟩
  fun _ ρ σ s => (coefficient p).val * Cycle.estimate (step a e)
    (sample a e (labels a p.2) (labels_length a _) (width_bound a e p hp) ρ σ s)

def correction (i : Fin a) : Functional (a+2) :=
  fun _ ρ σ s => (Fraction.val (0,fine (mass a e),3)) * Cycle.estimate (step a e)
    (sample a e [i.val+1,i.val+1] le_rfl (width_ge a e) ρ σ s)

def combined : Functional (a+2) :=
  fun n ρ σ s => (∑ i : Fin e.length, single a e (e.get i) (List.get_mem _ _) n ρ σ s) +
    ∑ i : Fin a, correction a e i n ρ σ s

theorem combined_realized :
    Realizes (width_pos a e) (batch a e) (combined a e) := by
  refine Realizes.append (F := fun n ρ σ s =>
    ∑ i : Fin e.length, single a e (e.get i) (List.get_mem _ _) n ρ σ s)
    (G := fun n ρ σ s => ∑ i : Fin a, correction a e i n ρ σ s) (b := e.flatMap (test a e)) (c := (List.range a).flatMap (normTest a e)) ?_ ?_
  · apply Realizes.flatMapMem e (test a e) (single a e)
    intro p hp
    have : NeZero (labels a p.2).length :=
      ⟨(lt_of_lt_of_le (by decide : 0 < 2) (labels_length a _)).ne'⟩
    exact sample_realized a e _ (labels_length a _) (width_bound a e p hp) (coefficient p)
  · apply Realizes.rangeFin a (normTest a e) (correction a e)
    intro i
    exact sample_realized a e [i.val+1,i.val+1] le_rfl (width_ge a e) (0,fine (mass a e),3)

end CapacityPositivity.Readout
end
end

/- Positivity.Uniform -/
section
/-!
# Uniform realization of the score by rational preparations

First sum the one-cycle estimates with absolute weights. The two-edge
tests subtract at least half the chosen penalty for the ordinary
letter displacements. When those displacements vanish, their entire
contribution vanishes and we retain a two-sided estimate.
-/

noncomputable section
namespace CapacityPositivity.Readout

open FilterVector CapacityPositivity.Cycle Noncomputability

variable {a n : ℕ} (e : Words.Expr)
    (ρ σ : State a n) (C : Coordinates (Fin (a+2)) (Fin n)) {s : ℝ}

def termValue (p : Term) : ℝ :=
  p.1.val * Words.atom (A C s) (B C s) (C.v s (plus a)) p.2

theorem single_error (hc : Regular ρ σ C) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (p : Term) (hp : p ∈ e) :
    |single a e p hp n ρ σ s - termValue C (s := s) p| ≤
      (charge a p : ℝ) * remainder (step a e) (V C s) (R C s) := by
  have : NeZero (labels a p.2).length :=
    ⟨(lt_of_lt_of_le (by decide : 0 < 2) (labels_length a _)).ne'⟩
  have h := atom_bound C hs p.2 (step_pos a e) (step_size a e (width_bound a e p hp))
    (sample_spec a e _ (labels_length a _) (width_bound a e p hp) ρ σ C hc hs)
  unfold single termValue
  rw [coefficient_val, div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, abs_mul,
    charge, Nat.cast_mul, mul_assoc]
  exact mul_le_mul (magnitude_bound _) h (abs_nonneg _) (Nat.cast_nonneg _)

private theorem sum_get {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  change _ = List.ofFn (f ∘ l.get)
  rw [← List.map_ofFn, List.ofFn_get]

theorem main_error (hc : Regular ρ σ C) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    |(∑ i : Fin e.length, single a e (e.get i) (List.get_mem _ _) n ρ σ s) -
        Words.eval (A C s) (B C s) (C.v s (plus a)) e| ≤
      (mass a e : ℝ) * remainder (step a e) (V C s) (R C s) := by
  rw [Words.eval, sum_get, ← Finset.sum_sub_distrib, mass, sum_get, Nat.cast_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => single_error e ρ σ C hc hs (e.get i) (List.get_mem _ _))

private theorem scale_correction (p : ℕ) (y z b h : ℝ) (he : |y / 4 - z^2| ≤ b * (h * z^2))
    (hb : b*h ≤ 1/2) :
    -2 * p * z^2 ≤ Fraction.val (0,p,3) * y ∧
      Fraction.val (0,p,3) * y ≤ -(p:ℝ) * (z^2 / 2) := by
  have ht := mul_le_mul_of_nonneg_right hb (sq_nonneg z)
  rw [mul_assoc] at ht
  have h' := abs_le.mp (he.trans ht)
  have h₁ := mul_le_mul_of_nonneg_left h'.1 (Nat.cast_nonneg (α := ℝ) p)
  have h₂ := mul_le_mul_of_nonneg_left h'.2 (Nat.cast_nonneg (α := ℝ) p)
  have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg z)
  have hf : Fraction.val (0,p,3) = -(p:ℝ) / 4 := by norm_num [Fraction.val_eq]
  rw [hf]
  constructor <;> linarith only [h₁,h₂,h₃]

theorem correction_bounds (hc : Regular ρ σ C) (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : Fin a) :
    -2 * fine (mass a e) * length (C.v s (ordinary i)) ^ 2 ≤ correction a e i n ρ σ s ∧
    correction a e i n ρ σ s ≤ -(fine (mass a e) : ℝ) * (length (C.v s (ordinary i)) ^ 2 / 2) := by
  have hsamp := sample_spec a e [i.val+1,i.val+1] le_rfl (width_ge a e) ρ σ C hc hs
  have hl : ([i.val+1,i.val+1] : List ℕ).get = (fun _ : Fin 2 => i.val+1) := by
    funext u
    change Fin 2 at u
    fin_cases u <;> rfl
  have hsamp' := (congrArg (fun l : Fin 2 → ℕ =>
    Evaluates (factorAt C s l) (endpoint C s l) (step a e)
      (sample a e [i.val+1,i.val+1] le_rfl (width_ge a e) ρ σ s)) hl).mp hsamp
  have h := norm_bound C hs i (step_pos a e) (by simpa using step_size a e (width_ge a e))
    (f := sample a e [i.val+1,i.val+1] le_rfl (width_ge a e) ρ σ s) hsamp'
  exact scale_correction (fine (mass a e)) _ _ _ _ h (step_cost a e)

theorem correction_sum (hc : Regular ρ σ C) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    -2 * fine (mass a e) * R C s ^ 2 ≤ ∑ i : Fin a, correction a e i n ρ σ s ∧
    (∑ i : Fin a, correction a e i n ρ σ s) ≤ -(fine (mass a e) : ℝ) * (R C s ^ 2 / 2) := by
  rw [R_sq, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (correction_bounds e ρ σ C hc hs i).1,
    Finset.sum_le_sum fun i _ => (correction_bounds e ρ σ C hc hs i).2⟩

theorem combined_upper (hc : Regular ρ σ C) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    combined a e n ρ σ s ≤
      Words.eval (A C s) (B C s) (C.v s (plus a)) e + V C s ^ 2 / 1000 := by
  have h := (abs_le.mp (main_error e ρ σ C hc hs)).2
  have h' := (correction_sum e ρ σ C hc hs).2
  unfold combined
  linarith only [h,h',uniform_upper (step_mass a e) (V := V C s) (R := R C s)]

theorem combined_exact (hc : Regular ρ σ C) (hs : s ∈ Set.Ioo (0:ℝ) 1) (hr : R C s = 0) :
    |combined a e n ρ σ s - Words.eval (A C s) (B C s) (C.v s (plus a)) e| ≤
      V C s ^ 2 / 1000 := by
  have h := main_error e ρ σ C hc hs
  have h' := correction_sum e ρ σ C hc hs
  rw [hr] at h h'
  have h0 : ∑ i : Fin a, correction a e i n ρ σ s = 0 := by
    exact le_antisymm (by simpa using h'.2) (by simpa using h'.1)
  simp only [combined, h0, add_zero]
  apply h.trans
  simp only [remainder, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, zero_add]
  linarith only [mul_le_mul_of_nonneg_right (step_mass a e) (sq_nonneg (V C s)),
    sq_nonneg (V C s)]

end CapacityPositivity.Readout
end
end


