-- Prove2me | Definitions.hex_4b.hex_00.Def_BrownOzawa_NuclearConstructions
-- name    : BrownOzawa_NuclearConstructions
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T12:01:09.012675+00:00
-- url     : https://prove2.me/theorems/4b002fdc-627d-51d9-bc86-c060f47afe3e
-- title:
--   Block-diagonal embeddings, corners and products of completely positive maps
-- statement:
--   Let $A,B,X$ be C$^*$-algebras and $k,l\in\mathbb N$.
--
--   1. `ProdSum.join n` is the $*$-homomorphism $M_n(A)\oplus M_n(B)\to M_n(A\oplus B)$, $(P,Q)\mapsto[(P_{ij},Q_{ij})]$.
--   2. `ProdSum.prodCP f g` is, for completely positive maps $f\colon X\to A$ and $g\colon X\to B$, the completely positive map $x\mapsto(f(x),g(x))$ into $A\oplus B$.
--   3. `ProdSum.blk k l` (with underlying function `ProdSum.blkF`) is the block-diagonal $*$-homomorphism $M_k(\mathbb C)\oplus M_l(\mathbb C)\to M_{k+l}(\mathbb C)$, $(S,T)\mapsto\begin{pmatrix}S&0\\0&T\end{pmatrix}$, with rows and columns indexed by $\{1,\dots,k\}\sqcup\{1,\dots,l\}$.
--   4. `ProdSum.cor₁ k l` and `ProdSum.cor₂ k l` are the corner maps $T\mapsto T_{11}$ and $T\mapsto T_{22}$ from $M_{k+l}(\mathbb C)$ to $M_k(\mathbb C)$ and $M_l(\mathbb C)$.
--
--   **Formalization Note** $A\oplus B$ is the product `A × B` with the max norm and componentwise order. Matrices over $\mathbb C$ indexed by `Fin k ⊕ Fin l` are `CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Chapter 2, nuclear maps and the completely positive approximation property (direct sums). Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Definitions.hex_6f.hex_87.Def_BrownOzawa_IntoMatrices
import Mathlib

/-!
# Constructions of nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

* `BrownOzawa.IsNuclear.of_starAlgEquiv`: nuclearity is invariant under ⋆-isomorphism.
* `BrownOzawa.isNuclear_of_comm`: commutative unital C⋆-algebras are nuclear (Proposition 2.4.2),
  from `C(X)` nuclear and Gelfand duality `A ≅ C(Â)`.
* `BrownOzawa.IsNuclear.prod`: the direct sum `A ⊕ B` of nuclear C⋆-algebras is nuclear.

For the direct sum, approximations `A → Mₖ(ℂ) → A` and `B → Mₗ(ℂ) → B` are put side by side:
`(a, b) ↦ diag(φ₁(a), φ₂(b)) ∈ M_{k+l}(ℂ)` and `T ↦ (ψ₁(T₁₁), ψ₂(T₂₂))`, where `T₁₁, T₂₂` are the
diagonal corners. Complete positivity into `A ⊕ B` is checked through the injective
⋆-homomorphism `Mₙ(A ⊕ B) → Mₙ(A) ⊕ Mₙ(B)`, and the corners are contractions since
`diag(T₁₁, 0) = P T P` with `P = diag(1, 0)`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]



end



/-! ### Direct sums -/

namespace ProdSum

section

variable {A B X : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra X] [PartialOrder X] [StarOrderedRing X]

/-- `Mₙ(A) ⊕ Mₙ(B) → Mₙ(A ⊕ B)`. -/
def join (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) A × CStarMatrix (Fin n) (Fin n) B →⋆ₙₐ[ℂ]
      CStarMatrix (Fin n) (Fin n) (A × B) where
  toFun P := CStarMatrix.ofMatrix fun i j => (P.1 i j, P.2 i j)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' P Q := CStarMatrix.ext fun i j => Prod.ext
    (by simp [CStarMatrix.mul_apply, Prod.fst_sum]; rfl) (by simp [CStarMatrix.mul_apply, Prod.snd_sum]; rfl)
  map_star' P := CStarMatrix.ext fun i j => Prod.ext
    (by simp [CStarMatrix.star_apply]; rfl) (by simp [CStarMatrix.star_apply]; rfl)

/-- Two completely positive maps into `A` and `B` give one into `A ⊕ B`. -/
def prodCP (f : X →CP A) (g : X →CP B) : X →CP A × B where
  toLinearMap := f.toLinearMap.prod g.toLinearMap
  map_cstarMatrix_nonneg' n M hM :=
    map_nonneg (join (A := A) (B := B) n)
      (show (0 : CStarMatrix (Fin n) (Fin n) A × CStarMatrix (Fin n) (Fin n) B) ≤
          (M.map f, M.map g) from
        Prod.le_def.mpr ⟨f.map_cstarMatrix_nonneg' n M hM, g.map_cstarMatrix_nonneg' n M hM⟩)



end

section

variable {k l : ℕ}

/-- The block-diagonal embedding `Mₖ(ℂ) ⊕ Mₗ(ℂ) → M_{k ⊔ l}(ℂ)`, as a function. -/
def blkF (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ) :
    CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm p.1) 0 0 (CStarMatrix.ofMatrix.symm p.2))

section

variable (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ)

@[simp] lemma blkF_ll (i j : Fin k) : blkF p (.inl i) (.inl j) = p.1 i j := rfl
@[simp] lemma blkF_lr (i : Fin k) (j : Fin l) : blkF p (.inl i) (.inr j) = 0 := rfl
@[simp] lemma blkF_rl (i : Fin l) (j : Fin k) : blkF p (.inr i) (.inl j) = 0 := rfl
@[simp] lemma blkF_rr (i j : Fin l) : blkF p (.inr i) (.inr j) = p.2 i j := rfl

end

/-- The block-diagonal embedding `Mₖ(ℂ) ⊕ Mₗ(ℂ) → M_{k ⊔ l}(ℂ)`. -/
def blk (k l : ℕ) : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ →⋆ₙₐ[ℂ]
    CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ where
  toFun := blkF
  map_smul' c p := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr]
  map_zero' := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr]
  map_add' p q := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;> simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr]
  map_mul' p q := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr, CStarMatrix.mul_apply, Fintype.sum_sum_type]
  map_star' p := CStarMatrix.ext fun i j => by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [blkF_ll, blkF_lr, blkF_rl, blkF_rr, CStarMatrix.star_apply]





/-- The upper left corner `T ↦ T₁₁`. -/
def cor₁ (k l : ℕ) : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ →ₗ[ℂ]
    CStarMatrix (Fin k) (Fin k) ℂ where
  toFun T := CStarMatrix.ofMatrix fun i j => T (.inl i) (.inl j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



/-- The lower right corner `T ↦ T₂₂`. -/
def cor₂ (k l : ℕ) : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ →ₗ[ℂ]
    CStarMatrix (Fin l) (Fin l) ℂ where
  toFun T := CStarMatrix.ofMatrix fun i j => T (.inr i) (.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



















end

end ProdSum



end BrownOzawa


