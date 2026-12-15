-- Prove2me | Definitions.hex_a9.hex_8f.Def_BrownOzawa_BrownOzawa337
-- name    : BrownOzawa_BrownOzawa337
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:27.071536+00:00
-- url     : https://prove2.me/theorems/a98f2044-9f7f-5281-9375-a02762d427c9
-- title:
--   Maximal tensor product completion
-- statement:
--   Let $A, B, C, D$ be (possibly non-unital) C\*-algebras in one universe, and let $j : A \odot B \to D$ be a \*-homomorphism from the algebraic tensor product. `values x` is the set of norms $\|\rho(x)\|$ over all \*-homomorphisms $\rho$ from $A \odot B$ into C\*-algebras. `IsMaxCompletion j` means: $j$ has dense range, and for every $x \in A \odot B$, $\|j(x)\|$ is the least upper bound of $\{\|\rho(x)\|\}$ over all \*-homomorphisms $\rho$ from $A \odot B$ into C\*-algebras (of the same universe), i.e. $\|j(x)\|$ is the maximal C\*-norm $\|x\|_{\max}$ and $D$ is $A \otimes_{\max} B$.
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 3.3.7 (universal property of the maximal tensor product). Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Proposition 3.3.7

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
namespace BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
universe u

variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]

def values (x : A ⊗[ℂ] B) : Set ℝ :=
  {r | ∃ (E : Type u) (_ : NonUnitalCStarAlgebra E)
    (ρ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] E), r = ‖ρ x‖}

structure IsMaxCompletion (j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) : Prop where
  dense : DenseRange j
  norm_lub : ∀ x, IsLUB (values x) ‖j x‖

variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h

end BrownOzawa337


