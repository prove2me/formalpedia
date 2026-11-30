-- Prove2me | Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
-- name    : SYK_Probability_GaussianChaos_HermiteIBP
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:56:57.03818+00:00
-- url     : https://prove2.me/theorems/f7829840-d3c5-5f9e-a150-786fcd6b8c31
-- title:
--   Hermite IBP
-- statement:
--   Definitions and structural lemmas for Hermite IBP, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
@[expose] noncomputable def coordDeriv (i : ι) (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  fun g => deriv (fun x => f (Function.update g i x)) (g i)
@[expose] noncomputable def partialList :
    List ι → ((ι → ℝ) → ℝ) → (ι → ℝ) → ℝ
  | [], f => f
  | i :: l, f => partialList l (coordDeriv i f)
@[expose] noncomputable def creation (i : ι) (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  fun g => g i * f g - coordDeriv i f g
noncomputable def hermiteList : List ι → (ι → ℝ) → ℝ
  | [] => fun _ => 1
  | i :: l => creation i (hermiteList l)
@[expose] noncomputable def multiIndexList (α : ι → ℕ) : List ι := by
  classical
  exact Finset.univ.toList.flatMap (fun i => List.replicate (α i) i)
@[expose] noncomputable def partialMulti (α : ι → ℕ)
    (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  partialList (multiIndexList α) f
def ExpIBPChain : List ι → ((ι → ℝ) → ℝ) → Prop
  | [], _ => True
  | i :: l, f =>
      ∃ C c : ℝ, 0 ≤ c ∧ 0 ≤ C ∧
          (∀ g, |hermiteList l g * f g| ≤
            C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) ∧
          (∀ g, |coordDeriv i (hermiteList l) g * f g| ≤
            C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) ∧
          (∀ g, |hermiteList l g * coordDeriv i f g| ≤
            C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) ∧
          ExpIBPChain l (coordDeriv i f)
def UpdateInvariant (i : ι) (f : (ι → ℝ) → ℝ) : Prop := by
  classical
  exact ∀ g x, f (Function.update g i x) = f g
def ExpBound (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ g,
    |f g| ≤ C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)
omit [DecidableEq ι] in
theorem ExpBound.const (a : ℝ) : ExpBound (fun _ : ι → ℝ => a) := by
  exact ⟨|a|, 0, abs_nonneg _, le_rfl, by simp⟩
omit [DecidableEq ι] in
theorem ExpBound.mul {f h : (ι → ℝ) → ℝ}
    (hf : ExpBound f) (hh : ExpBound h) : ExpBound (fun g => f g * h g) := by
  obtain ⟨C, c, hC, hc, hf⟩ := hf
  obtain ⟨D, d, hD, hd, hh⟩ := hh
  refine ⟨C * D, c + d, by positivity, by positivity, ?_⟩
  intro g
  rw [abs_mul]
  calc
    |f g| * |h g| ≤ (C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) *
        (D * Real.exp (d * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :=
      mul_le_mul (hf g) (hh g) (abs_nonneg _) (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring
omit [DecidableEq ι] in
theorem ExpBound.sub {f h : (ι → ℝ) → ℝ}
    (hf : ExpBound f) (hh : ExpBound h) : ExpBound (fun g => f g - h g) := by
  obtain ⟨C, c, hC, hc, hf⟩ := hf
  obtain ⟨D, d, hD, hd, hh⟩ := hh
  refine ⟨C + D, max c d, by positivity, by positivity, ?_⟩
  intro g
  have hfc := (hf g).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left c d) (norm_nonneg _))) hC)
  have hhd := (hh g).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right c d) (norm_nonneg _))) hD)
  exact (abs_sub _ _).trans (by nlinarith)
inductive PolyFunction : ((ι → ℝ) → ℝ) → Prop
  | const (a : ℝ) : PolyFunction (fun _ => a)
  | coord (i : ι) : PolyFunction (fun g => g i)
  | sub {f h} : PolyFunction f → PolyFunction h → PolyFunction (fun g => f g - h g)
  | mul {f h} : PolyFunction f → PolyFunction h → PolyFunction (fun g => f g * h g)
end SYK.GaussianChaos


