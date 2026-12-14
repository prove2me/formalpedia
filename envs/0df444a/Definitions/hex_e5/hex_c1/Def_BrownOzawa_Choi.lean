-- Prove2me | Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
-- name    : BrownOzawa_Choi
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T21:58:18.780619+00:00
-- url     : https://prove2.me/theorems/e5c102dd-7cc8-59ea-a21d-eb17be387dc5
-- title:
--   Choi matrices of linear maps $M_n(\mathbb C)\to A$
-- statement:
--   Let $A$ be a (possibly non-unital) C$^*$-algebra and $n$ a finite index type, and let $e_{ij}\in M_n(\mathbb C)$ be the matrix units.
--
--   1. `matrixUnit i j` is $e_{ij}$, and `matrixUnits` is the matrix $[e_{ij}]_{i,j}\in M_n(M_n(\mathbb C))$.
--   2. `choi φ` is the Choi matrix $[\varphi(e_{ij})]_{i,j}\in M_n(A)$ of a linear map $\varphi\colon M_n(\mathbb C)\to A$.
--   3. `ofChoi a` is the linear map $M_n(\mathbb C)\to A$ with Choi matrix $a$, namely $T\mapsto\sum_{i,j}T_{ij}\,a_{ij}$.
--   4. `IsCompletelyPositive φ` says that for every $k$ the inflation $\varphi_k\colon M_k(M_n(\mathbb C))\to M_k(A)$ maps positive elements to positive elements.
--   5. `rankOne c` is the matrix $[c_p^*c_q]_{p,q}$, which is positive.
--   6. `ofChoiCP a ha` is the completely positive map with a given positive Choi matrix $a\ge0$.
--
--   To build `ofChoiCP`, the bundle proves the “if” direction of Proposition 1.5.12: if $a\ge0$ in $M_n(A)$ then $T\mapsto\sum_{i,j}T_{ij}a_{ij}$ is completely positive.
--
--   These are the objects in the Lean statements of Proposition 1.5.12 and Example 1.5.13.
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.5.12 and Example 1.5.13, pp. 14–15. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Mathlib

/-!
# Completely positive maps on matrix algebras (Brown–Ozawa, Proposition 1.5.12)

A linear map `φ : Mₙ(ℂ) → A` into a C⋆-algebra is completely positive if and only if its Choi
matrix `[φ(e i j)]` is positive in `Mₙ(A)`. Equivalently, `φ ↦ [φ(e i j)]` is a bijection between
completely positive maps `Mₙ(ℂ) → A` and positive elements of `Mₙ(A)` (`BrownOzawa.choiEquiv`).
Example 1.5.13 is `BrownOzawa.isCompletelyPositive_ofChoi_mul_star`.

## Proof

The book takes a square root `[bᵢⱼ]` of the Choi matrix and a faithful representation of `A`,
and writes `φ` as a Stinespring dilation. Here the proof is algebraic and needs no representation.
The positive cones of `Mₙ(A)` and `Mₖ(Mₙ(ℂ))` are generated, as additive monoids, by the elements
`b⋆b` and `s⋆s`. For such generators,

  `φₖ(s⋆s) = ∑_{l,r,m} [c_{lrm}(p)⋆ c_{lrm}(q)]_{p,q}`, with `c_{lrm}(p) = ∑ᵢ (s_{lp})_{ri} b_{mi}`,

a sum of matrices `[c(p)⋆c(q)]`, each of which is `R⋆R` for a matrix `R` with one nonzero row.
-/

open scoped CStarAlgebra ComplexOrder

noncomputable section

namespace BrownOzawa

/-! ### Generalities on `CStarMatrix` -/

lemma CStarMatrix.sum_apply' {ι m B : Type*} [AddCommMonoid B] (s : Finset ι)
    (f : ι → CStarMatrix m m B) (p q : m) : (∑ x ∈ s, f x) p q = ∑ x ∈ s, f x p q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- The matrix `[c(p)⋆ c(q)]`. -/
def rankOne {ι B : Type*} [Star B] [Mul B] (c : ι → B) : CStarMatrix ι ι B :=
  CStarMatrix.ofMatrix fun p q => star (c p) * c q

lemma rankOne_apply {ι B : Type*} [Star B] [Mul B] (c : ι → B) (p q : ι) :
    rankOne c p q = star (c p) * c q := rfl

/-- A matrix of the form `[c(p)⋆ c(q)]` is positive. -/
lemma rankOne_nonneg {ι B : Type*} [Fintype ι] [DecidableEq ι] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (c : ι → B) : 0 ≤ rankOne c := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : rankOne c = 0 := CStarMatrix.ext fun i => (IsEmpty.false i).elim
    rw [this]
  let R : CStarMatrix ι ι B := fun k j => if k = i₀ then c j else 0
  have : rankOne c = star R * R := by
    ext i j
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply]
    simp [R, rankOne_apply]
  rw [this]
  exact star_mul_self_nonneg R

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Matrix units and the Choi matrix -/

/-- The matrix unit `e i j ∈ Mₙ(ℂ)`. -/
def matrixUnit (i j : n) : CStarMatrix n n ℂ := CStarMatrix.ofMatrix (Matrix.single i j 1)





/-- The Choi matrix `[φ(e i j)] ∈ Mₙ(A)`. -/
def choi (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : CStarMatrix n n A := fun i j => φ (matrixUnit i j)

/-- The linear map with Choi matrix `a`: `T ↦ ∑ᵢⱼ Tᵢⱼ aᵢⱼ`. -/
def ofChoi (a : CStarMatrix n n A) : CStarMatrix n n ℂ →ₗ[ℂ] A where
  toFun T := ∑ i, ∑ j, T i j • a i j
  map_add' S T := by
    simp only [← Finset.sum_add_distrib, ← add_smul]
    rfl
  map_smul' c T := by
    simp only [Finset.smul_sum, smul_smul, RingHom.id_apply]
    rfl

lemma ofChoi_apply (a : CStarMatrix n n A) (T : CStarMatrix n n ℂ) :
    ofChoi a T = ∑ i, ∑ j, T i j • a i j := rfl





lemma ofChoi_add (a b : CStarMatrix n n A) : ofChoi (a + b) = ofChoi a + ofChoi b := by
  refine LinearMap.ext fun T => ?_
  simp only [ofChoi_apply, LinearMap.add_apply, ← Finset.sum_add_distrib, ← smul_add]
  rfl

/-! ### Complete positivity -/

/-- `φ` is completely positive: `φₖ` is positive for every `k`. -/
def IsCompletelyPositive (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map φ

/-- The main computation: `φₖ(s⋆s)` for `φ` with Choi matrix `b⋆b`. -/
lemma map_ofChoi_star_mul_self_eq {ι : Type*} [Fintype ι] (b : CStarMatrix n n A)
    (s : CStarMatrix ι ι (CStarMatrix n n ℂ)) :
    (star s * s).map (ofChoi (star b * b)) =
      ∑ l : ι, ∑ r : n, ∑ m : n, rankOne (fun p => ∑ i, s l p r i • b m i) := by
  ext p q
  simp only [CStarMatrix.sum_apply', rankOne_apply, CStarMatrix.map_apply, ofChoi_apply, CStarMatrix.mul_apply,
    CStarMatrix.star_apply, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, Finset.sum_smul, Finset.smul_sum]
  simp only [← Fintype.sum_prod_type']
  let e : n × n × n × ι × n ≃ ι × n × n × n × n :=
    { toFun := fun x => (x.2.2.2.1, x.2.2.2.2, x.2.2.1, x.2.1, x.1)
      invFun := fun y => (y.2.2.2.2, y.2.2.2.1, y.2.2.1, y.1, y.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma isCompletelyPositive_ofChoi_of_nonneg {a : CStarMatrix n n A} (ha : 0 ≤ a) :
    IsCompletelyPositive (ofChoi a) := by
  rw [StarOrderedRing.nonneg_iff] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    intro k M hM
    rw [StarOrderedRing.nonneg_iff] at hM
    induction hM using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      rw [map_ofChoi_star_mul_self_eq]
      exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun r _ =>
        Finset.sum_nonneg fun m _ => rankOne_nonneg _
    | zero =>
      have : (0 : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)).map (ofChoi (star b * b)) = 0 :=
        CStarMatrix.ext fun i j => by
          change ofChoi (star b * b) 0 = 0
          exact map_zero _
      rw [this]
    | add y z _ _ hy hz =>
      have : (y + z).map (ofChoi (star b * b)) =
          y.map (ofChoi (star b * b)) + z.map (ofChoi (star b * b)) :=
        CStarMatrix.ext fun i j => by
          change ofChoi (star b * b) (y i j + z i j) = ofChoi _ (y i j) + ofChoi _ (z i j)
          exact map_add _ _ _
      rw [this]
      exact add_nonneg hy hz
  | zero =>
    intro k M _
    have : M.map (ofChoi (0 : CStarMatrix n n A)) = 0 :=
      CStarMatrix.ext fun i j => by simp [ofChoi_apply]
    rw [this]
  | add x y _ _ hx hy =>
    intro k M hM
    have : M.map (ofChoi (x + y)) = M.map (ofChoi x) + M.map (ofChoi y) :=
      CStarMatrix.ext fun i j => by rw [ofChoi_add]; rfl
    rw [this]
    exact add_nonneg (hx k M hM) (hy k M hM)

/-- The matrix `[e i j]ᵢⱼ ∈ Mₙ(Mₙ(ℂ))` is positive. -/
def matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ) := CStarMatrix.ofMatrix fun i j => matrixUnit i j



/-- The completely positive map with a given positive Choi matrix. -/
def ofChoiCP (a : CStarMatrix n n A) (ha : 0 ≤ a) : CStarMatrix n n ℂ →CP A where
  toLinearMap := ofChoi a
  map_cstarMatrix_nonneg' := isCompletelyPositive_ofChoi_of_nonneg ha









end BrownOzawa


