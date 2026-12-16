-- Prove2me | Definitions.hex_fc.hex_1c.Def_Chemotaxis_Paper3_StaticWANeumann
-- name    : Chemotaxis_Paper3_StaticWANeumann
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:57:07.292369+00:00
-- url     : https://prove2.me/theorems/fc1c6083-370f-5e1c-b985-6012ce044f10
-- title:
--   Mean-zero Neumann Wiener spaces and the first cosine complement
-- statement:
--   For every $r\in\mathbb N$, taking the real part of any Fourier coefficient defines a continuous real-linear functional on the weighted Wiener space of real even coefficients and on its mean-zero subspace. Writing $E_r$ for the real even space, the collection defines the nested spaces and the first cosine profile $e$ by
--   $$
--   E_r^0=\{a\in E_r\mid a_0=0\},\qquad F_r=\{a\in E_r^0\mid a_1=0\},\qquad e(x)=\cos(\pi x).
--   $$
--   Both spaces are closed in their respective ambient spaces and are complete. The bilateral coefficients of $e$ are $1/2$ at $n=\pm1$ and zero elsewhere, so $e$ belongs to $E_r^0$ at every order. The coefficients of every element of $E_r^0$ satisfy $a_{-n}=a_n\in\mathbb R$, while every element of $F_r$ has $a_0=a_1=a_{-1}=0$.
--
--   At order two, $E_2^0$ is the branch space and $F_2$ is its complement to the first cosine line. The two vanishing-coefficient conditions remove the constant mode and then the first nonconstant Neumann mode.
-- source:
--   Chemotaxis/Paper3/StaticWANeumann.lean, lines 23-179, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_a4.Def_Chemotaxis_Paper3_StaticWAEvenReal
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
/-- The real part of coefficient `n` on the even-real subspace. -/
def evenRealCoeffCLM (r : ℕ) (n : ℤ) : EvenRealWA r →L[ℝ] ℝ :=
  (realCoeffCLM r n).comp (evenRealSubmodule r).subtypeL
/-- Even-real profiles with zero Fourier mode. -/
def meanZeroEvenRealSubmodule (r : ℕ) : Submodule ℝ (EvenRealWA r) :=
  (evenRealCoeffCLM r 0).ker
/-- The mean-zero even-real static Wiener space. -/
abbrev MeanZeroEvenRealWA (r : ℕ) := meanZeroEvenRealSubmodule r
theorem mem_meanZeroEvenRealSubmodule_iff (r : ℕ) (a : EvenRealWA r) :
    a ∈ meanZeroEvenRealSubmodule r ↔ (a.1.toFun 0).re = 0 := by
  rw [meanZeroEvenRealSubmodule, LinearMap.mem_ker]
  rfl
theorem isClosed_meanZeroEvenRealSubmodule (r : ℕ) :
    IsClosed (meanZeroEvenRealSubmodule r : Set (EvenRealWA r)) :=
  (evenRealCoeffCLM r 0).isClosed_ker
noncomputable instance meanZeroEvenRealWACompleteSpace (r : ℕ) :
    CompleteSpace (MeanZeroEvenRealWA r) :=
  (isClosed_meanZeroEvenRealSubmodule r).completeSpace_coe
/-- Coefficient `n` on the mean-zero even-real subspace. -/
def meanZeroCoeffCLM (r : ℕ) (n : ℤ) : MeanZeroEvenRealWA r →L[ℝ] ℝ :=
  (evenRealCoeffCLM r n).comp (meanZeroEvenRealSubmodule r).subtypeL
/-- The complement of the first cosine line inside the mean-zero space. -/
def firstComplementSubmodule (r : ℕ) : Submodule ℝ (MeanZeroEvenRealWA r) :=
  (meanZeroCoeffCLM r 1).ker
/-- Mean-zero even-real profiles with zero first coefficient. -/
abbrev FirstComplementWA (r : ℕ) := firstComplementSubmodule r
theorem mem_firstComplementSubmodule_iff (r : ℕ) (a : MeanZeroEvenRealWA r) :
    a ∈ firstComplementSubmodule r ↔ (a.1.1.toFun 1).re = 0 := by
  rw [firstComplementSubmodule, LinearMap.mem_ker]
  rfl
theorem isClosed_firstComplementSubmodule (r : ℕ) :
    IsClosed (firstComplementSubmodule r : Set (MeanZeroEvenRealWA r)) :=
  (meanZeroCoeffCLM r 1).isClosed_ker
noncomputable instance firstComplementWACompleteSpace (r : ℕ) :
    CompleteSpace (FirstComplementWA r) :=
  (isClosed_firstComplementSubmodule r).completeSpace_coe
/-- Bilateral coefficients of `cos (π x)`: `1 / 2` at `±1`, zero elsewhere. -/
def firstModeSeq (n : ℤ) : ℂ :=
  if n = 1 ∨ n = -1 then (1 / 2 : ℂ) else 0
theorem memW_firstModeSeq (r : ℕ) : MemW r firstModeSeq := by
  rw [MemW]
  refine summable_of_hasFiniteSupport ?_
  refine (Set.finite_singleton (-1 : ℤ)).insert (1 : ℤ) |>.subset ?_
  intro n hn
  simp only [Function.mem_support, Set.mem_insert_iff, Set.mem_singleton_iff] at *
  by_contra h
  apply hn
  simp [firstModeSeq, h]
/-- `cos (π x)` as an element of `WA r`. -/
def firstModeWA (r : ℕ) : WA r :=
  ⟨firstModeSeq, memW_firstModeSeq r⟩
@[simp]
theorem firstModeSeq_zero : firstModeSeq 0 = 0 := by
  norm_num [firstModeSeq]
@[simp]
theorem firstModeSeq_one : firstModeSeq 1 = (1 / 2 : ℂ) := by
  norm_num [firstModeSeq]
@[simp]
theorem firstModeSeq_neg_one : firstModeSeq (-1) = (1 / 2 : ℂ) := by
  norm_num [firstModeSeq]
theorem firstModeSeq_neg (n : ℤ) :
    firstModeSeq (-n) = firstModeSeq n := by
  simp only [firstModeSeq]
  by_cases h : n = 1 ∨ n = -1
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
theorem firstModeSeq_im (n : ℤ) :
    (firstModeSeq n).im = 0 := by
  by_cases h : n = 1 ∨ n = -1 <;> simp [firstModeSeq, h]
/-- The normalized first cosine mode in the even-real subspace. -/
def firstModeEvenReal (r : ℕ) : EvenRealWA r :=
  ⟨firstModeWA r, (mem_evenRealSubmodule_iff r (firstModeWA r)).mpr
    ⟨firstModeSeq_im, firstModeSeq_neg⟩⟩
/-- The normalized first cosine mode in the mean-zero ambient space. -/
def firstModeMeanZero (r : ℕ) : MeanZeroEvenRealWA r :=
  ⟨firstModeEvenReal r, by
    rw [mem_meanZeroEvenRealSubmodule_iff]
    norm_num [firstModeEvenReal, firstModeWA]⟩
@[simp]
theorem firstModeMeanZero_coeff_one_re (r : ℕ) :
    ((firstModeMeanZero r).1.1.toFun 1).re = 1 / 2 := by
  norm_num [firstModeMeanZero, firstModeEvenReal, firstModeWA]
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
namespace MeanZeroEvenRealWA
theorem coeff_zero {r : ℕ} (a : MeanZeroEvenRealWA r) :
    a.1.1.toFun 0 = 0 := by
  apply Complex.ext
  · exact (mem_meanZeroEvenRealSubmodule_iff r a.1).mp a.2
  · exact EvenRealWA.coeff_im_eq_zero a.1 0
theorem coeff_neg {r : ℕ} (a : MeanZeroEvenRealWA r) (n : ℤ) :
    a.1.1.toFun (-n) = a.1.1.toFun n :=
  EvenRealWA.coeff_neg a.1 n
theorem coeff_im_eq_zero {r : ℕ} (a : MeanZeroEvenRealWA r) (n : ℤ) :
    (a.1.1.toFun n).im = 0 :=
  EvenRealWA.coeff_im_eq_zero a.1 n
end MeanZeroEvenRealWA
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
namespace FirstComplementWA
theorem coeff_one {r : ℕ} (a : FirstComplementWA r) :
    a.1.1.1.toFun 1 = 0 := by
  apply Complex.ext
  · exact (mem_firstComplementSubmodule_iff r a.1).mp a.2
  · exact MeanZeroEvenRealWA.coeff_im_eq_zero a.1 1
theorem coeff_neg_one {r : ℕ} (a : FirstComplementWA r) :
    a.1.1.1.toFun (-1) = 0 := by
  rw [MeanZeroEvenRealWA.coeff_neg a.1 1, coeff_one]
theorem coeff_zero {r : ℕ} (a : FirstComplementWA r) :
    a.1.1.1.toFun 0 = 0 :=
  MeanZeroEvenRealWA.coeff_zero a.1
end FirstComplementWA
end Chemotaxis.M3Counterexample
end
end

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
/-- Ambient even-real, mean-zero Wiener space at regularity weight `2`. -/
abbrev BranchSpace := MeanZeroEvenRealWA 2
/-- Complement of the first cosine line in `BranchSpace`. -/
abbrev BranchComplement := FirstComplementWA 2
end Chemotaxis.M3Counterexample
end
end


