-- Prove2me | Definitions.hex_79.hex_9e.Def_LanglandsArtin
-- name    : LanglandsArtin
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T00:52:43.75025+00:00
-- url     : https://prove2.me/theorems/799e2055-420a-583e-83ac-a4c5ab3294e0
-- title:
--   Artin coefficients of a finite Galois representation
-- statement:
--   Let $L/\mathbb{Q}$ be a finite Galois extension and $\rho\colon\mathrm{Gal}(L/\mathbb{Q})\to\mathrm{GL}_n(\mathbb{C})$. For each rational prime $p$, a prime $\mathfrak{Q}$ of $\mathcal{O}_L$ above $p$ and an arithmetic Frobenius at $\mathfrak{Q}$ are chosen. On the subspace of $\mathbb{C}^n$ fixed by the inertia group at $\mathfrak{Q}$, that Frobenius has a matrix $A$ in a finite basis, and the local coefficients of $p^k$ are the coefficients of $\det(I-TA)^{-1}$. For $m\ge 1$, $a_m$ is the product of these local coefficients over the prime powers in $m$; $a_0=0$. Irreducibility means that the only subspaces of $\mathbb{C}^n$ stable under every $\rho(\sigma)$ are $0$ and $\mathbb{C}^n$.
-- source:
--   E. Artin, Über eine neue Art von L-Reihen, Abh. Math. Sem. Univ. Hamburg 3 (1924), 89–108, https://doi.org/10.1007/BF02954618

import Mathlib

open scoped Pointwise NumberField

noncomputable section

namespace LanglandsArtin

variable {n : ℕ}

/-- The ℂ-linear action of a matrix in `GL_n(ℂ)` on column vectors. -/
def galRepLin (g : GL (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ :=
  Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)

lemma galRepLin_mul (g h : GL (Fin n) ℂ) :
    galRepLin (g * h) = (galRepLin g).comp (galRepLin h) := by
  simp [galRepLin, Units.val_mul]

lemma galRepLin_apply_mul (g h : GL (Fin n) ℂ) (v : Fin n → ℂ) :
    galRepLin (g * h) v = galRepLin g (galRepLin h v) := by
  rw [galRepLin_mul, LinearMap.comp_apply]

instance galMulSemiringAction (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    MulSemiringAction Gal(L/ℚ) (𝓞 L) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)

instance galIsInvariant (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    Algebra.IsInvariant ℤ (𝓞 L) Gal(L/ℚ) := by
  let _ := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  exact Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)

set_option linter.style.haveILetI false in
/-- A prime of `𝓞 L` lying over `p`. -/
theorem exists_primeAbove (L : Type*) [Field L] [NumberField L] (p : ℕ) (hp : Nat.Prime p) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (Ideal.span {(p : ℤ)})

noncomputable def primeAbove (L : Type*) [Field L] [NumberField L] (p : ℕ) (hp : Nat.Prime p) :
    Ideal (𝓞 L) :=
  (exists_primeAbove L p hp).choose

lemma primeAbove_isMaximal (L : Type*) [Field L] [NumberField L] (p : ℕ) (hp : Nat.Prime p) :
    (primeAbove L p hp).IsMaximal :=
  (exists_primeAbove L p hp).choose_spec.1

instance primeAboveIsMaximal (L : Type*) [Field L] [NumberField L] (p : ℕ) (hp : Nat.Prime p) :
    (primeAbove L p hp).IsMaximal :=
  primeAbove_isMaximal L p hp

/-- Vectors fixed by the inertia subgroup at `Q`. -/
def inertiaInvariants (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) (Q : Ideal (𝓞 L)) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ τ : Q.inertia Gal(L/ℚ), LinearMap.ker (galRepLin (ρ τ.1) - LinearMap.id)

lemma mem_inertiaInvariants (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) (Q : Ideal (𝓞 L)) (v : Fin n → ℂ) :
    v ∈ inertiaInvariants L ρ Q ↔
      ∀ τ : Q.inertia Gal(L/ℚ), galRepLin (ρ τ.1) v = v := by
  simp [inertiaInvariants, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Conjugation by an arithmetic Frobenius preserves the inertia subgroup at `Q`. -/
lemma arithFrob_conj_mem_inertia (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (τ : Gal(L/ℚ)) (hτ : τ ∈ Q.inertia Gal(L/ℚ)) :
    (arithFrobAt ℤ Gal(L/ℚ) Q)⁻¹ * τ * arithFrobAt ℤ Gal(L/ℚ) Q ∈ Q.inertia Gal(L/ℚ) := by
  set φ := arithFrobAt ℤ Gal(L/ℚ) Q
  let S := MulAction.stabilizer Gal(L/ℚ) Q
  have hφ : φ ∈ S := IsArithFrobAt.arithFrobAt_mem_stabilizer ℤ Gal(L/ℚ) Q
  have hτS : τ ∈ S := Ideal.inertia_le_stabilizer Q hτ
  let φS : S := ⟨φ, hφ⟩
  let τS : S := ⟨τ, hτS⟩
  have hτI : τS ∈ Q.inertia S := (Ideal.coe_mem_inertia (I := Q)).mp hτ
  have hconj : φS⁻¹ * τS * φS ∈ Q.inertia S :=
    Subgroup.Normal.conj_mem' inferInstance τS hτI φS
  have hcoe : ↑(φS⁻¹ * τS * φS) ∈ Q.inertia Gal(L/ℚ) :=
    (Ideal.coe_mem_inertia (I := Q)).mpr hconj
  simpa [φS, τS, Subgroup.coe_mul, Subgroup.coe_inv] using hcoe

/-- Arithmetic Frobenius preserves the inertia invariants. -/
lemma frob_preserves_invariants (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (v : Fin n → ℂ) (hv : v ∈ inertiaInvariants L ρ Q) :
    galRepLin (ρ (arithFrobAt ℤ Gal(L/ℚ) Q)) v ∈ inertiaInvariants L ρ Q := by
  rw [mem_inertiaInvariants] at hv ⊢
  intro τ
  set φ := arithFrobAt ℤ Gal(L/ℚ) Q
  have hσ : φ⁻¹ * τ.1 * φ ∈ Q.inertia Gal(L/ℚ) :=
    arithFrob_conj_mem_inertia L Q τ.1 τ.2
  have hvσ : galRepLin (ρ (φ⁻¹ * τ.1 * φ)) v = v := hv ⟨φ⁻¹ * τ.1 * φ, hσ⟩
  have hcomm : τ.1 * φ = φ * (φ⁻¹ * τ.1 * φ) := by
    symm
    calc
      φ * (φ⁻¹ * τ.1 * φ) = φ * ((φ⁻¹ * τ.1) * φ) := rfl
      _ = (φ * (φ⁻¹ * τ.1)) * φ := by rw [← mul_assoc]
      _ = ((φ * φ⁻¹) * τ.1) * φ := by rw [← mul_assoc]
      _ = (1 * τ.1) * φ := by rw [mul_inv_cancel]
      _ = τ.1 * φ := by rw [one_mul]
  calc
    galRepLin (ρ τ.1) (galRepLin (ρ φ) v)
        = galRepLin (ρ τ.1 * ρ φ) v := by rw [galRepLin_apply_mul]
    _ = galRepLin (ρ (τ.1 * φ)) v := by rw [← map_mul]
    _ = galRepLin (ρ (φ * (φ⁻¹ * τ.1 * φ))) v := by rw [hcomm]
    _ = galRepLin (ρ φ * ρ (φ⁻¹ * τ.1 * φ)) v := by rw [map_mul]
    _ = galRepLin (ρ φ) (galRepLin (ρ (φ⁻¹ * τ.1 * φ)) v) := by rw [galRepLin_apply_mul]
    _ = galRepLin (ρ φ) v := by rw [hvσ]

/-- Frobenius acting on the inertia invariants. -/
def frobOnInvariants (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    inertiaInvariants L ρ Q →ₗ[ℂ] inertiaInvariants L ρ Q :=
  (galRepLin (ρ (arithFrobAt ℤ Gal(L/ℚ) Q))).restrict (frob_preserves_invariants L ρ Q)

/-- Matrix of Frobenius on inertia invariants, in a chosen finite basis. -/
def frobMatrix (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    Matrix (Fin (Module.finrank ℂ (inertiaInvariants L ρ Q)))
      (Fin (Module.finrank ℂ (inertiaInvariants L ρ Q))) ℂ :=
  LinearMap.toMatrix (Module.finBasis ℂ (inertiaInvariants L ρ Q))
    (Module.finBasis ℂ (inertiaInvariants L ρ Q)) (frobOnInvariants L ρ Q)

/-- The polynomial `det(I - X A)`. -/
def detOneSub {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Polynomial ℂ :=
  (Matrix.of fun i j =>
    ((if i = j then (1 : Polynomial ℂ) else 0) - Polynomial.C (A i j) * Polynomial.X)).det

/-- Coefficients of `1 / det(I - X A) = ∑ a_k X^k`, via the recurrence from `c_0 = 1`. -/
def seriesInvCoeff (c : ℕ → ℂ) : ℕ → ℂ :=
  Nat.strongRec fun m ih =>
    if hm : m = 0 then 1
    else -∑ j ∈ Finset.range m,
      c (j + 1) * ih (m - (j + 1))
        (Nat.sub_lt (Nat.pos_of_ne_zero hm) (Nat.succ_pos j))

/-- Coefficient of `p^k` in the Euler factor at `p`. For `p` not prime the value is unused. -/
def localCoeff (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) (p k : ℕ) : ℂ :=
  if hp : Nat.Prime p then
    seriesInvCoeff (detOneSub (frobMatrix L ρ (primeAbove L p hp))).coeff k
  else
    1

/-- Dirichlet coefficients of the Artin `L`-series of `ρ`. -/
def artinCoeff (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0
  else ∏ p ∈ Nat.primeFactors m, localCoeff L ρ p (m.factorization p)

/-- `ρ` has no nontrivial invariant subspace. -/
def IsIrreducible (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : Gal(L/ℚ) →* GL (Fin n) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ σ : Gal(L/ℚ), ∀ v ∈ W, galRepLin (ρ σ) v ∈ W) → W = ⊥ ∨ W = ⊤

end LanglandsArtin


