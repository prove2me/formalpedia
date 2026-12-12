-- Prove2me | Definitions.hex_f7.hex_aa.Def_ECQit04
-- name    : ECQit04
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:46.611007+00:00
-- url     : https://prove2.me/theorems/f7aae5d6-f7fc-5186-b7e2-8158a9b729a9
-- title:
--   Quantum entropy and classical flags
-- statement:
--   Von Neumann entropy is the Shannon entropy of the spectrum in bits. For a bipartite state, $S(A|B)=S(AB)-S(B)$. The Holevo information is the entropy of the average minus the average entropy. Appending a classical flag gives the identity
--   $$S\left(\sum_x p_x |x\rangle\langle x|\otimes\rho_x\right)=H(p)+\sum_x p_x S(\rho_x).$$
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/EntropyTensorPower.lean

import Definitions.hex_95.hex_7c.Def_ECQit01
/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

/- QIT.Information.Entropy.Entropy -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- log base 2. -/
def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- x log_2 x with the 0 log 0 := 0 convention. -/
def xlog2 (x : ℝ) : ℝ := if x = 0 then 0 else x * log2 x

section Log2OrderTransport

open Set

end Log2OrderTransport

/-- The eigenvalues of a Hermitian matrix, packaged as a real multiset
(indexed by the underlying finite label type, multiplicities included). -/
def eigenvalueMultiset {n : Type u} [Fintype n] [DecidableEq n]
    {M : CMatrix n} (hM : M.IsHermitian) : Multiset ℝ :=
  Multiset.map hM.eigenvalues Finset.univ.val

namespace State

/-- Von Neumann entropy S(ρ) = -Σ λᵢ log₂ λᵢ over the eigenvalues of ρ,
with 0 log 0 := 0. -/
def vonNeumann (ρ : State a) : ℝ :=
  -(Finset.univ.sum fun i => xlog2 ((ρ.pos.isHermitian).eigenvalues i))

/-- The von Neumann entropy, rewritten as a multiset sum over the
eigenvalue multiset: `S(ρ) = -∑_{λ ∈ spec(ρ)} xlog2 λ`. -/
lemma vonNeumann_eq_neg_sum_eigenvalueMultiset (ρ : State a) :
    vonNeumann ρ = -((eigenvalueMultiset ρ.pos.isHermitian).map xlog2).sum := by
  show -(Finset.univ.sum fun i => xlog2 (ρ.pos.isHermitian.eigenvalues i)) = _
  rw [eigenvalueMultiset, Finset.sum_eq_multiset_sum, Multiset.map_map]
  rfl

/-- The natural log of a positive-definite matrix via continuous functional
calculus. Requires `PosDef` (invertible, strictly positive spectrum) so that
`Real.log` is continuous on the spectrum. -/
def psdLog (M : CMatrix a) (_hM : M.PosDef) : CMatrix a :=
  cfc Real.log M

variable {b : Type v} [Fintype b] [DecidableEq b]

/-- Conditional von Neumann entropy `H(A|B)_ρ = H(AB)_ρ - H(B)_ρ`. -/
def conditionalEntropy (ρ : State (Prod a b)) : ℝ :=
  vonNeumann ρ - vonNeumann ρ.marginalB

@[simp]
theorem conditionalEntropy_eq (ρ : State (Prod a b)) :
    ρ.conditionalEntropy = vonNeumann ρ - vonNeumann ρ.marginalB := rfl

variable {c : Type w} [Fintype c] [DecidableEq c]

/-- Conditional mutual information
`I(A:C|B)_ρ = H(AB)_ρ + H(BC)_ρ - H(B)_ρ - H(ABC)_ρ`
for a left-associated tripartite state `ρ : State ((A × B) × C)`. -/
def condMutualInfo (ρ : State (Prod (Prod a b) c)) : ℝ :=
  vonNeumann ρ.marginalAB + vonNeumann ρ.marginalBC
    - vonNeumann ρ.marginalBOfABC - vonNeumann ρ

@[simp]
theorem condMutualInfo_eq (ρ : State (Prod (Prod a b) c)) :
    ρ.condMutualInfo =
      vonNeumann ρ.marginalAB + vonNeumann ρ.marginalBC
        - vonNeumann ρ.marginalBOfABC - vonNeumann ρ := rfl

end State

/-- Quantum mutual information I(X;B) of a bipartite state. -/
def mutualInformation {ι : Type u} {α : Type v} [Fintype ι] [Fintype α]
    [DecidableEq α] [DecidableEq ι] (ρ : State (Prod ι α)) : ℝ :=
  State.vonNeumann ρ.marginalA + State.vonNeumann ρ.marginalB
    - State.vonNeumann ρ

namespace State

end State

end

end QIT
end

/- QIT.Information.Entropy.Log2Lemmas -/
section
namespace QIT

noncomputable section

/-- Product rule for the base-two logarithm away from zero. -/
theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx hy]
  ring

end
end QIT
end

/- QIT.Information.Entropy.Holevo -/
section
namespace QIT

universe u v w

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a] [DecidableEq a]

namespace Ensemble

/-- The Holevo information chi(E) of an ensemble. -/
def holevoInformation (E : Ensemble ι a) : ℝ :=
  State.vonNeumann E.averageState
    - ∑ i, (E.probs i).toReal * State.vonNeumann (E.states i)

/-- The Holevo information is the entropy of the average state minus the
average entropy. -/
theorem holevoInformation_def (E : Ensemble ι a) :
    E.holevoInformation =
      State.vonNeumann E.averageState
        - ∑ i, (E.probs i).toReal * State.vonNeumann (E.states i) := by
  rfl

end Ensemble

end

end QIT
end

/- QIT.Information.Entropy.EntropyTensorPower -/
section
open scoped ComplexOrder MatrixOrder

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The eigenvalue multiset is invariant under a propositional matrix equality
and under the choice of `IsHermitian` proof (the latter by proof irrelevance,
since `Matrix.IsHermitian` is a `Prop`). This transports a spectral statement
across an equation `M₁ = M₂` so that, e.g., the diagonal-spectrum lemma can be
applied to a state whose matrix is propositionally — not definitionally —
diagonal. -/
lemma eigenvalueMultiset_eq_of_eq {n : Type u} [Fintype n] [DecidableEq n]
    {M₁ M₂ : CMatrix n} (heq : M₁ = M₂)
    (hH : M₁.IsHermitian) (hH' : M₂.IsHermitian) :
    eigenvalueMultiset hH = eigenvalueMultiset hH' := by
  subst heq
  rfl

/-- The eigenvalue multiset is invariant under a finite basis relabeling. -/
theorem eigenvalueMultiset_reindex {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : CMatrix α) (hM : M.IsHermitian) (e : α ≃ β) :
    eigenvalueMultiset (hM.submatrix e.symm) = eigenvalueMultiset hM := by
  have hchar :
      (M.submatrix e.symm e.symm).charpoly = M.charpoly := by
    simpa [Matrix.reindex] using Matrix.charpoly_reindex e M
  apply Multiset.map_injective (f := RCLike.ofReal (K := ℂ))
    (RCLike.ofReal_injective (K := ℂ))
  unfold eigenvalueMultiset
  rw [Multiset.map_map, Multiset.map_map]
  rw [← (hM.submatrix e.symm).roots_charpoly_eq_eigenvalues,
    ← hM.roots_charpoly_eq_eigenvalues, hchar]

/-- Characteristic polynomial of a unitary conjugate equals that of the
original matrix (similarity invariance of the characteristic polynomial). -/
lemma charpoly_conjStarAlgAut (M : CMatrix a) (u : Matrix.unitaryGroup a ℂ) :
    (Unitary.conjStarAlgAut ℂ _ u M).charpoly = M.charpoly := by
  rw [Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]

/-- The eigenvalues of a real diagonal matrix, as a multiset, are the diagonal
entries (with multiplicity). -/
theorem eigenvalueMultiset_diagonal_ofReal (f : a → ℝ)
    (hD : (Matrix.diagonal fun i => (f i : ℂ)).IsHermitian) :
    eigenvalueMultiset hD = Multiset.map f Finset.univ.val := by
  -- Recover the eigenvalue multiset from the characteristic-polynomial roots.
  have hCpoly_roots := hD.roots_charpoly_eq_eigenvalues
  have hCpoly_diag : (Matrix.diagonal fun i => (f i : ℂ)).charpoly =
      ∏ i : a, (X - C ((f i : ℂ))) := charpoly_diagonal _
  have hCpoly_roots_diag :
      (Matrix.diagonal fun i => (f i : ℂ)).charpoly.roots =
        Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
    rw [hCpoly_diag, roots_prod]
    · simp only [roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hRootsEq :
      (Multiset.map (RCLike.ofReal ∘ hD.eigenvalues) Finset.univ.val :
        Multiset ℂ) =
        Multiset.map (fun i => (f i : ℂ)) Finset.univ.val := by
    rw [← hCpoly_roots, hCpoly_roots_diag]
  have hRHSReal :
      Multiset.map (fun i => (f i : ℂ)) Finset.univ.val =
        Multiset.map (RCLike.ofReal ∘ f) Finset.univ.val := by rfl
  rw [hRHSReal] at hRootsEq
  rw [← Multiset.map_map, ← Multiset.map_map] at hRootsEq
  exact Multiset.map_injective RCLike.ofReal_injective hRootsEq

/-- Characteristic polynomial of a homogeneous block-diagonal matrix. -/
theorem charpoly_blockDiagonal {ι : Type v} [Fintype ι] [DecidableEq ι]
    (M : ι → CMatrix a) :
    (Matrix.blockDiagonal M).charpoly = ∏ x : ι, (M x).charpoly := by
  rw [Matrix.charpoly]
  have hCharm :
      (Matrix.blockDiagonal M).charmatrix =
        Matrix.blockDiagonal fun x => (M x).charmatrix := by
    ext i j n
    rcases i with ⟨ia, xi⟩
    rcases j with ⟨ja, xj⟩
    by_cases hξ : xi = xj
    · subst hξ
      by_cases hia : ia = ja
      · subst hia
        simp [Matrix.blockDiagonal_apply]
      · simp [Matrix.blockDiagonal_apply, hia]
    · have hpair : (ia, xi) ≠ (ja, xj) := by
        intro h
        exact hξ (Prod.mk.inj h).2
      simp [Matrix.blockDiagonal_apply, hξ, hpair]
  rw [hCharm, Matrix.det_blockDiagonal]
  rfl

omit [Fintype a] [DecidableEq a] in
/-- A block-diagonal matrix with Hermitian blocks is Hermitian. -/
theorem blockDiagonal_isHermitian {ι : Type v} [Fintype ι] [DecidableEq ι]
    (M : ι → CMatrix a) (hM : ∀ x, (M x).IsHermitian) :
    (Matrix.blockDiagonal M).IsHermitian := by
  show (Matrix.blockDiagonal M)ᴴ = Matrix.blockDiagonal M
  rw [Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext fun x => (hM x).eq)

/-- Eigenvalues of a homogeneous block-diagonal Hermitian matrix are the union
of the eigenvalues of the blocks, with multiplicities. -/
theorem eigenvalueMultiset_blockDiagonal {ι : Type v} [Fintype ι] [DecidableEq ι]
    (M : ι → CMatrix a) (hM : ∀ x, (M x).IsHermitian) :
    eigenvalueMultiset (blockDiagonal_isHermitian M hM) =
      Finset.univ.val.bind fun x => eigenvalueMultiset (hM x) := by
  apply Multiset.map_injective (f := RCLike.ofReal (K := ℂ))
    (RCLike.ofReal_injective (K := ℂ))
  unfold eigenvalueMultiset
  rw [Multiset.map_map]
  have hRoots :
      (Matrix.blockDiagonal M).charpoly.roots =
        Finset.univ.val.bind fun x => (M x).charpoly.roots := by
    rw [charpoly_blockDiagonal M]
    exact Polynomial.roots_prod (fun x : ι => (M x).charpoly) Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun x _ => (Matrix.charpoly_monic (M x)).ne_zero)
  rw [← (blockDiagonal_isHermitian M hM).roots_charpoly_eq_eigenvalues, hRoots]
  simp_rw [(hM _).roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_bind, Multiset.map_map, Function.comp_def]

omit [Fintype a] [DecidableEq a] in
/-- Real scalar multiples of Hermitian matrices are Hermitian. -/
theorem smul_isHermitian_ofReal (c : ℝ) (A : CMatrix a) (hA : A.IsHermitian) :
    ((c : ℂ) • A).IsHermitian :=
  hA.smul (by
    show star ((c : ℂ)) = (c : ℂ)
    simp)

/-- Scaling a Hermitian matrix by a real scalar scales its eigenvalue multiset. -/
theorem eigenvalueMultiset_smul_ofReal (c : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) :
    eigenvalueMultiset (smul_isHermitian_ofReal c A hA) =
      Multiset.map (fun (x : ℝ) => c * x) (eigenvalueMultiset hA) := by
  let U : Matrix.unitaryGroup a ℂ := hA.eigenvectorUnitary
  let α : a → ℝ := hA.eigenvalues
  let dscaled : a → ℝ := fun i => c * α i
  have hA_spec : A = Unitary.conjStarAlgAut ℂ _
      U (Matrix.diagonal fun i => (α i : ℂ)) := by
    simpa [U, α, Function.comp_def] using hA.spectral_theorem
  have hScaled_spec : (c : ℂ) • A = Unitary.conjStarAlgAut ℂ _
      U (Matrix.diagonal fun i => (dscaled i : ℂ)) := by
    rw [hA_spec]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [← Matrix.smul_mul (c : ℂ) ((U : CMatrix a) *
      Matrix.diagonal (fun i => (α i : ℂ))) (star (U : CMatrix a))]
    rw [← Matrix.mul_smul (U : CMatrix a) (c : ℂ)
      (Matrix.diagonal (fun i => (α i : ℂ)))]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [dscaled]
    · simp [hij]
  have hD_self : IsSelfAdjoint fun i : a => (dscaled i : ℂ) := by
    show star ((fun i : a => (dscaled i : ℂ))) = (fun i => (dscaled i : ℂ))
    funext i
    exact Complex.conj_ofReal _
  have hDiag : (Matrix.diagonal fun i => (dscaled i : ℂ)).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ hD_self
  have hChar :
      ((c : ℂ) • A).charpoly =
        (Matrix.diagonal fun i => (dscaled i : ℂ)).charpoly := by
    rw [hScaled_spec, charpoly_conjStarAlgAut]
  have hEigEq :
      (smul_isHermitian_ofReal c A hA).eigenvalues = hDiag.eigenvalues :=
    (smul_isHermitian_ofReal c A hA).eigenvalues_eq_eigenvalues_iff hDiag |>.mpr hChar
  show Multiset.map (smul_isHermitian_ofReal c A hA).eigenvalues Finset.univ.val = _
  rw [hEigEq]
  show eigenvalueMultiset hDiag = _
  rw [eigenvalueMultiset_diagonal_ofReal dscaled hDiag]
  simp [eigenvalueMultiset, dscaled, α]

namespace State

end State

/-- `Multiset.sum (s.bind f) = (s.map (Multiset.sum ∘ f)).sum`. Standard
sum-over-disjoint-union identity for multisets (mathlib does not name it
for the additive fold). -/
lemma multiset_sum_bind {α : Type*} {β : Type*} [AddCommMonoid β]
    (s : Multiset α) (f : α → Multiset β) :
    (s.bind f).sum = (s.map fun a => (f a).sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.sum_add, ih,
        Multiset.map_cons, Multiset.sum_cons]

/-- `(s.map (· * c)).sum = s.sum * c` for a non-unital semiring. mathlib's
`Multiset.sum_mul` exists only for the additive monoid of multisets, not as
this pointwise-scaling identity, so we name it here. -/
lemma multiset_sum_mul_const {α : Type*} {R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Multiset α) (f : α → R) (c : R) :
    (s.map fun a => f a * c).sum = (s.map f).sum * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih, show (f a + (Multiset.map f s).sum) * c =
        f a * c + (Multiset.map f s).sum * c from add_mul _ _ _]

/-- `(s.map (f + g)).sum = (s.map f).sum + (s.map g).sum`. The Multiset
analogue of `Finset.sum_add_distrib`. -/
lemma multiset_sum_add_distrib {α : Type*} {R : Type*} [AddCommMonoid R]
    (s : Multiset α) (f g : α → R) :
    (s.map fun a => f a + g a).sum = (s.map f).sum + (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih, add_add_add_comm]

namespace State

/-- Von Neumann entropy is invariant under a finite basis relabeling. -/
theorem vonNeumann_reindex {β : Type v} [Fintype β] [DecidableEq β]
    (ρ : State a) (e : a ≃ β) :
    vonNeumann (ρ.reindex e) = vonNeumann ρ := by
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset,
    vonNeumann_eq_neg_sum_eigenvalueMultiset]
  exact congrArg (fun s : Multiset ℝ => -((s.map xlog2).sum))
    (by simpa [State.reindex] using
      eigenvalueMultiset_reindex ρ.matrix ρ.pos.isHermitian e)

/-- The eigenvalue multiset of a density state sums to 1 (trace-1). -/
lemma eigenvalueMultiset_sum (ρ : State a) :
    (eigenvalueMultiset ρ.pos.isHermitian).sum = 1 := by
  have hc : ∑ i, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ) = 1 :=
    ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
  have hreal : ∑ i, ρ.pos.isHermitian.eigenvalues i = 1 :=
    Complex.ofReal_injective (by simpa using hc)
  show (Multiset.map ρ.pos.isHermitian.eigenvalues Finset.univ.val).sum = 1
  exact (Finset.sum_eq_multiset_sum (s := Finset.univ)
            (f := ρ.pos.isHermitian.eigenvalues)).symm.trans hreal

/-- All eigenvalues of a density state are nonneg. -/
lemma eigenvalueMultiset_nonneg (ρ : State a) :
    ∀ x ∈ eigenvalueMultiset ρ.pos.isHermitian, 0 ≤ x := by
  rw [eigenvalueMultiset]
  simp only [Multiset.mem_map, Finset.mem_val]
  rintro x ⟨i, _, rfl⟩
  exact ρ.pos.eigenvalues_nonneg i

/-- `xlog2 x * Real.log 2 = x * Real.log x` for `0 ≤ x`. -/
private lemma xlog2_mul_log2_self {x : ℝ} (hx : 0 ≤ x) :
    xlog2 x * Real.log 2 = x * Real.log x := by
  by_cases hzx : x = 0
  · simp [xlog2, hzx, Real.log_zero]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    simp only [xlog2, if_neg (ne_of_gt hxp), log2]
    field_simp

/-- For nonneg `x, y`, the entropy-split identity (each side times
`Real.log 2`):
`xlog2 (x * y) · log 2 = y · (xlog2 x · log 2) + x · (xlog2 y · log 2)`. -/
private lemma xlog2_mul_split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    xlog2 (x * y) * Real.log 2 =
      y * (xlog2 x * Real.log 2) + x * (xlog2 y * Real.log 2) := by
  rw [xlog2_mul_log2_self (mul_nonneg hx hy), xlog2_mul_log2_self hx,
      xlog2_mul_log2_self hy]
  by_cases hzx : x = 0 <;> by_cases hzy : y = 0
  · simp [hzx, hzy, Real.log_zero]
  · simp only [hzx, zero_mul, Real.log_zero, mul_zero]; ring
  · simp only [hzy, mul_zero, Real.log_zero, mul_zero]; ring
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hzy)
    rw [Real.log_mul (ne_of_gt hxp) (ne_of_gt hyp)]
    ring

/-- Inner sum: `∑_{y ∈ t} xlog2 (x * y) · log 2 =
x · (∑_t xlog2 · log 2) + (∑_t y) · (xlog2 x · log 2)`. -/
private lemma xlog2_sum_inner (t : Multiset ℝ) (x : ℝ)
    (hx : 0 ≤ x) (ht : ∀ y ∈ t, 0 ≤ y) :
    (t.map (fun y => xlog2 (x * y))).sum * Real.log 2 =
      x * ((t.map xlog2).sum * Real.log 2) +
        t.sum * (xlog2 x * Real.log 2) := by
  -- (1) Pull the `· Real.log 2` inside the sum.
  rw [← multiset_sum_mul_const]
  -- (2) Per-element congruence via the product-split identity.
  rw [Multiset.map_congr rfl (fun y hy => xlog2_mul_split hx (ht y hy))]
  -- (3) Distribute over `+`, then factor each summand by a constant.
  rw [multiset_sum_add_distrib]
  · -- First summand: Σ_y y * (xlog2 x * log 2) = (Σ_y y) * (xlog2 x * log 2)
    rw [multiset_sum_mul_const, Multiset.map_id']
    -- Second summand: reorder x * (xlog2 y * log 2) into xlog2 y * (x * log 2),
    -- then factor out (x * log 2) via `multiset_sum_mul_const`.
    rw [Multiset.map_congr rfl (fun y _ =>
        (by ring : x * (xlog2 y * Real.log 2) = xlog2 y * (x * Real.log 2)))]
    rw [multiset_sum_mul_const]
    ring

/-- Entropy summand for a scaled state spectrum:
`Σ_λ xlog₂ (pλ) = p Σ_λ xlog₂ λ + xlog₂ p` for a trace-one spectrum. -/
private lemma xlog2_sum_scaled_state_spectrum (p : ℝ) (ρ : State a) (hp : 0 ≤ p) :
    (Multiset.map (fun (x : ℝ) => xlog2 (p * x))
        (eigenvalueMultiset ρ.pos.isHermitian)).sum =
      p * (Multiset.map xlog2 (eigenvalueMultiset ρ.pos.isHermitian)).sum +
        xlog2 p := by
  let s : Multiset ℝ := eigenvalueMultiset ρ.pos.isHermitian
  have hLog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hScaled :
      (Multiset.map (fun (x : ℝ) => xlog2 (p * x)) s).sum * Real.log 2 =
        (p * (Multiset.map xlog2 s).sum + xlog2 p) * Real.log 2 := by
    have hInner := xlog2_sum_inner s p hp (by
      intro y hy
      exact State.eigenvalueMultiset_nonneg ρ y (by simpa [s] using hy))
    rw [show s.sum = 1 by simpa [s] using State.eigenvalueMultiset_sum ρ] at hInner
    simpa [s, add_mul, mul_assoc] using hInner
  exact mul_right_cancel₀ hLog2 hScaled

/-- Sum of `xlog₂` over a cq block spectrum, written as a finite sum over
classical labels. -/
private lemma xlog2_sum_cq_block_spectrum {ι : Type v}
    [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (σ : ι → State a)
    (hp : ∀ x, 0 ≤ p x) :
    (Multiset.map xlog2
        (Finset.univ.val.bind fun x =>
          Multiset.map (fun (y : ℝ) => p x * y)
            (eigenvalueMultiset (σ x).pos.isHermitian))).sum =
      ∑ x, (p x *
          (Multiset.map xlog2 (eigenvalueMultiset (σ x).pos.isHermitian)).sum +
        xlog2 (p x)) := by
  rw [Multiset.map_bind, multiset_sum_bind]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ =>
    xlog2_sum_scaled_state_spectrum (p x) (σ x) (hp x))

/-- Entropy of a finite classical-quantum block diagonal state:
`S(Σ_x p_x |x⟩⟨x| ⊗ σ_x) = H(p) + Σ_x p_x S(σ_x)`.

This form is stated for `Matrix.blockDiagonal` on the product index
`Prod a ι`; a cq state on `Prod ι a` can use `State.vonNeumann_reindex` and
the swap equivalence to put the quantum index first. -/
theorem vonNeumann_eq_shannon_add_average_of_blockDiagonal {ι : Type v}
    [Fintype ι] [DecidableEq ι]
    (ρ : State (Prod a ι)) (p : ι → ℝ) (σ : ι → State a)
    (hp : ∀ x, 0 ≤ p x)
    (hρ : ρ.matrix = Matrix.blockDiagonal fun x => (p x : ℂ) • (σ x).matrix) :
    ρ.vonNeumann = -(∑ x, xlog2 (p x)) + ∑ x, p x * (σ x).vonNeumann := by
  let blocks : ι → CMatrix a := fun x => (p x : ℂ) • (σ x).matrix
  let hBlocks : ∀ x, (blocks x).IsHermitian :=
    fun x => smul_isHermitian_ofReal (p x) (σ x).matrix (σ x).pos.isHermitian
  have hBD : (Matrix.blockDiagonal blocks).IsHermitian :=
    blockDiagonal_isHermitian blocks hBlocks
  have hSpec :
      eigenvalueMultiset ρ.pos.isHermitian =
        Finset.univ.val.bind fun x =>
          Multiset.map (fun (y : ℝ) => p x * y)
            (eigenvalueMultiset (σ x).pos.isHermitian) := by
    rw [eigenvalueMultiset_eq_of_eq hρ ρ.pos.isHermitian hBD]
    rw [eigenvalueMultiset_blockDiagonal blocks hBlocks]
    exact Multiset.bind_congr fun x _ => by
      simpa [blocks, hBlocks] using
        eigenvalueMultiset_smul_ofReal (p x) (σ x).matrix (σ x).pos.isHermitian
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset, hSpec]
  rw [xlog2_sum_cq_block_spectrum p σ hp]
  simp_rw [vonNeumann_eq_neg_sum_eigenvalueMultiset]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_neg]
  rw [Finset.sum_neg_distrib]
  ring_nf

/-- Reindexing a cq state by swapping the product factors gives the standard
homogeneous `Matrix.blockDiagonal` form over the classical label. -/
theorem cqState_reindex_prodComm_matrix {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    (E.cqState.reindex (Equiv.prodComm ι a)).matrix =
      Matrix.blockDiagonal fun x => ((E.probs x : ℝ) : ℂ) • (E.states x).matrix := by
  ext i j
  rcases i with ⟨i, x⟩
  rcases j with ⟨j, y⟩
  by_cases hxy : x = y
  · subst hxy
    have hblock := Classical.cqState_block_self E x
    have hentry := congrFun (congrFun hblock i) j
    simpa [State.reindex_matrix, Classical.block, Matrix.blockDiagonal_apply] using hentry
  · have hblock := Classical.cqState_block_ne (E := E) hxy
    have hentry := congrFun (congrFun hblock i) j
    simpa [State.reindex_matrix, Classical.block, Matrix.blockDiagonal_apply, hxy] using hentry

/-- Entropy of an ensemble cq state:
`S(Σ_x p_x |x⟩⟨x| ⊗ ρ_x) = H(p) + Σ_x p_x S(ρ_x)`. -/
theorem cqState_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState =
      -(∑ x, xlog2 ((E.probs x : ℝ))) +
        ∑ x, (E.probs x : ℝ) * State.vonNeumann (E.states x) := by
  have hswap := State.vonNeumann_reindex E.cqState (Equiv.prodComm ι a)
  rw [← hswap]
  exact State.vonNeumann_eq_shannon_add_average_of_blockDiagonal
    (E.cqState.reindex (Equiv.prodComm ι a))
    (fun x => (E.probs x : ℝ)) E.states
    (fun x => NNReal.coe_nonneg (E.probs x))
    (cqState_reindex_prodComm_matrix E)

end State

/-- Top-level alias for the entropy expansion of an ensemble cq state. -/
theorem cqState_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState =
      -(∑ x, xlog2 ((E.probs x : ℝ))) +
        ∑ x, (E.probs x : ℝ) * State.vonNeumann (E.states x) :=
  State.cqState_vonNeumann E

end

end QIT
end


