-- Prove2me | Definitions.hex_d9.hex_1d.Def_RPLib_FX_Degen_002
-- name    : RPLib_FX_Degen_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T16:41:20.545487+00:00
-- url     : https://prove2.me/theorems/d91de5ea-6456-51be-b3f7-94785cd5ddd0
-- title:
--   Katz's degeneration lemma and positivity of traces, library file 002
-- statement:
--   File 002 of the library for Katz's degeneration lemma and the positivity of traces: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
--   * `S4.Def_RP_Coeffs_Tower`: S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)
--   * `S4.Def_RP_Degeneration_K8b`: S4-Degeneration, K8b: positive traces of `G ⊗ G^∨` (Katz p.22)
--   * `S4.Def_RP_Degeneration_K8bT`: S4-Degeneration, K8b G7a: K8a and conjugate traces from the finite levels of a coefficient tower to `ℂ`
--   * `S4.Def_RP_Degeneration_K8bG`: S4-Degeneration, K8b G7b: conjugate traces from geometric (inverse) Frobenius powers
--   * `S4.Def_RP_Degeneration_K8bF`: S4-Degeneration, K8b G7f (generic assembly): positive traces from level-wise trace-formula sums
--   * `S4.Def_RP_Degeneration_K8bM`: S4-Degeneration, K8b G7f (linear-map level over a tower)
--
--   **Formalization note.** One file of a library formalizing Katz's degeneration lemma for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over the algebraic closure $K$ of a finite field $\mathbb F_q$: for a lisse sheaf $F$ on $\mathbb A^1_K$ and $N \ge 1$, the sheaf $H = R^1 \mathrm{pr}_{s!}(\mathcal L_\psi(sT^N) \otimes \mathrm{pr}_T^* F)$ on the $s$-line has $H^0_c = 0$ (`hcZero_Hdeg`), is lisse on every open $U$ of the $s$-line inside $\mathbb G_m$ when its fibres over $s \ne 0$ are free of constant rank (`HdegU_isLisse`), and its specialization map at a closed point of $\mathbb P^1$ into the inertia invariants of the generic stalk is injective (`k7_spP1_injective`); together with the linear algebra of the positivity step (`k8b_lin_tower_q`: the traces of the powers of $A \otimes (A^{-1})^T$ for a matrix $A$ over a coefficient tower with self-dual reductions are nonnegative reals). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf and auxiliary sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988), and N. M. Katz, On the monodromy groups attached to certain families of exponential sums, Duke Math. J. 54 (1987); P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.8; SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_0a.hex_3f.Def_RPLib_FX_Lisse2D_018

/-!
# Katz's degeneration lemma and positive traces of G tensor its dual, library file 002

Declarations of the formalization of Katz's degeneration lemma (K7) for the sheaf
H = R^1 pr_! (L_psi(s T^N) tensor pr^* F) on the s-line over the algebraic closure of a finite field:
H^0_c(A^1, H) = 0 (hcZero_Hdeg), H is lisse on the open part (HdegU_isLisse) and the specialization map
from the stalk at a closed point to the inertia invariants of the generic stalk is injective
(k7_spP1_injective), and of the linear-algebra part of the positivity step (K8b: traces of the powers
of A tensor (A^-1)^T are nonnegative reals, k8b_lin_tower_q), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Artin-Schreier
sheaf and auxiliary sheaf libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*,
RPLib_FX_EtLpsi_*, RPLib_FX_EtFinite_*, RPLib_FX_EtOrth_*, RPLib_FX_Lisse2D_* and RPLib_FX_AuxSheaf_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CP4a_Newton`: S4-CP4a, part b: Newton's identity for matrices over any commutative ring
* `S4.Def_RP_Coeffs_Tower`: S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)
* `S4.Def_RP_Degeneration_K8b`: S4-Degeneration, K8b: positive traces of `G ⊗ G^∨` (Katz p.22)
* `S4.Def_RP_Degeneration_K8bT`: S4-Degeneration, K8b G7a: K8a and conjugate traces from the finite levels of a coefficient tower to `ℂ`
* `S4.Def_RP_Degeneration_K8bG`: S4-Degeneration, K8b G7b: conjugate traces from geometric (inverse) Frobenius powers
* `S4.Def_RP_Degeneration_K8bF`: S4-Degeneration, K8b G7f (generic assembly): positive traces from level-wise trace-formula sums
* `S4.Def_RP_Degeneration_K8bM`: S4-Degeneration, K8b G7f (linear-map level over a tower)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CP4a_Newton =====
section

/-!
# S4-CP4a, part b: Newton's identity for matrices over any commutative ring

For a square matrix `A` over a commutative ring `R`, with `C = charpolyRev A = det (1 - X A)`:
* `coe_derivative_charpolyRev`: `C' = - C · Σ_k tr(A^(k+1)) X^k` in `R⟦X⟧` (log-derivative / Jacobi at all points;
  proof: `det (1 - (t + X) A) = det (1 - t A) det (1 + X M')` over `R⟦t⟧[X]`, `M' = -(1 - t A)⁻¹ A`).
* `coe_derivative_prod_one_sub`: the same for `Π_i (1 - c_i X)` and the power sums `Σ_i c_i^(k+1)`.
* `trace_pow_eq_of_charpolyRev_eq`: equal `charpolyRev` gives equal traces of all positive powers.
* `exists_trace_pow_eq_sum_pow`: if `charpolyRev A = L` and `Π (1 - c_i X) = L` for one integer polynomial `L`,
  then `tr(A^(k+1))` and `Σ c_i^(k+1)` are the images of one integer `s k`.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace RamanujanPetersson.CP4a

section Mat

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Traces of powers are determined by `charpolyRev`.** -/
theorem trace_pow_eq_of_charpolyRev_eq {n' : Type*} [Fintype n'] [DecidableEq n'] (A : Matrix n n R)
    (B : Matrix n' n' R) (h : A.charpolyRev = B.charpolyRev) (k : ℕ) :
    trace (A ^ (k + 1)) = trace (B ^ (k + 1)) := by
  have hS := logDeriv_unique (P := A.charpolyRev) (by rw [Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev])
    (coe_derivative_charpolyRev A) (by rw [h]; exact coe_derivative_charpolyRev B)
  simpa using congrArg (PowerSeries.coeff k) hS

end Mat

section Transfer

end Transfer

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_Coeffs_Tower =====
section

/-!
# S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)

* `CoeffTower O`: an inverse system of rings `Λ n` (transition maps `t n : Λ (n+1) → Λ n`) together with
  projections `π n : O → Λ n` exhibiting `O` as its inverse limit (`ext` + `exists_lim`). This replaces
  `compatSeq l → ℤ_[l]` of `Def_RP_Lisse`.
* `lim`, `limHom`: the limit of a compatible sequence.
* instances: `zl l` (`ℤ/l^n → ℤ_[l]`, literally `compatSeq`/`toZl`), `adic I` for `[IsAdicComplete I O]`
  (`O ⧸ I^n → O`), `localField K` (`𝒪[K] ⧸ 𝓂[K]^n → 𝒪[K]` for any non-archimedean local field `K`, e.g. a finite
  extension `E_λ` of `ℚ_l`).
* completeness transfer: `isAdicComplete_of_basis` (finite free algebras over a complete ring), the cofinality lemma
  `isAdicComplete_of_le_of_pow_le`, and `isAdicComplete_maximalIdeal` for DVRs.
-/

set_option autoImplicit false

namespace RamanujanPetersson

/-- A coefficient tower: rings `Λ n` with transition maps `t n : Λ (n+1) →+* Λ n` and compatible projections
`π n : O →+* Λ n` identifying `O` with the inverse limit. -/
structure CoeffTower (O : Type) [CommRing O] where
  Λ : ℕ → Type
  [ring : ∀ n, CommRing (Λ n)]
  t : ∀ n, Λ (n + 1) →+* Λ n
  π : ∀ n, O →+* Λ n
  t_π : ∀ n (x : O), t n (π (n + 1) x) = π n x
  ext : ∀ x y : O, (∀ n, π n x = π n y) → x = y
  exists_lim : ∀ s : ∀ n, Λ n, (∀ n, t n (s (n + 1)) = s n) → ∃ x : O, ∀ n, π n x = s n

attribute [instance] CoeffTower.ring

namespace CoeffTower

end CoeffTower

/-! ## The `ℤ_[l]` tower (the old `compatSeq → ℤ_[l]` of `Def_RP_Lisse`) -/

/-! ## Adic towers -/

section Adic

end Adic

/-! ## Non-archimedean local fields: `O_λ = 𝒪[E_λ]`, `λ = 𝓂[E_λ]` -/

end RamanujanPetersson


end

-- ===== S4.Def_RP_Degeneration_K8b =====
section

/-!
# S4-Degeneration, K8b: positive traces of `G ⊗ G^∨` (Katz p.22)

Pointwise (multiset/matrix) form. Let `M` be the Frobenius of `G = G_{F,ψ,f}` at a closed point of degree `d`
(after `ι`, a complex matrix), `M'` the Frobenius of `G_{F,ψ̄,f}` there and `Q = q^d`. K8a gives
`charpoly M' = charpoly (Q • M⁻¹)` (`G_ψ̄ ≅ G_ψ(1)^∨`) and the conjugate-trace identity
`tr M'^k = conj (tr M^k)`. Then the Frobenius `M ⊗ (M⁻¹)ᵀ` of `G ⊗ G^∨` has power sums
`|tr M^k|² / Q^k`: real and `≥ 0` (**`k8b_hreal`**, the `hreal` hypothesis of `Rankin.rankin_stalk`), and its trace
is `|tr M|² / Q` (**`trace_kron_dual`**).
-/

set_option autoImplicit false

open Polynomial Matrix ComplexConjugate

namespace RamanujanPetersson
namespace Degeneration

section K8b

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Power sums of the eigenvalues are traces of powers. -/
theorem trace_pow_eq_sum_roots (A : Matrix n n ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  set l := A.charpoly.roots.toList with hl
  set D : Matrix (Fin l.length) (Fin l.length) ℂ := Matrix.diagonal fun i => l[i.1] with hD
  have hprod : (l.map fun a => X - C a).prod = (A.charpoly.roots.map fun a => X - C a).prod := by
    conv_rhs => rw [← Multiset.coe_toList A.charpoly.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hchar : A.charpoly = D.charpoly := by
    rw [hD, Matrix.charpoly_diagonal,
      show (∏ i : Fin l.length, (X - C (l[i.1]))) = (l.map fun a => X - C a).prod from
        Fin.prod_univ_fun_getElem l (fun a => X - C a), hprod,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A) IsAlgClosed.card_roots_eq_natDegree]
  have hrev : A.charpolyRev = D.charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hchar]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [CP4a.trace_pow_eq_of_charpolyRev_eq A D hrev k, hD, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply]
  rw [show (∑ i : Fin l.length, l[i.1] ^ (k + 1)) = (l.map fun a => a ^ (k + 1)).sum from
    Fin.sum_univ_fun_getElem l (fun a => a ^ (k + 1)), hl]
  conv_rhs => rw [← Multiset.coe_toList A.charpoly.roots]
  rw [Multiset.map_coe, Multiset.sum_coe]

theorem kronecker_pow {R : Type*} [CommRing R] (A : Matrix n n R) (B : Matrix m m R) (k : ℕ) :
    kroneckerMap (· * ·) A B ^ k = kroneckerMap (· * ·) (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact (one_kronecker_one).symm
  | succ k ih => rw [pow_succ, ih, pow_succ, pow_succ]; exact (mul_kronecker_mul _ _ _ _).symm

/-- Equal characteristic polynomials give equal traces of powers. -/
theorem trace_pow_eq_of_charpoly_eq {R : Type*} [CommRing R] (A B : Matrix n n R) (h : A.charpoly = B.charpoly)
    (k : ℕ) (hk : 1 ≤ k) : (A ^ k).trace = (B ^ k).trace := by
  have hrev : A.charpolyRev = B.charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact CP4a.trace_pow_eq_of_charpolyRev_eq A B hrev k

/-- Power sums of the eigenvalues of `A ⊗ B` are products of power sums. -/
theorem sum_roots_kron (A : Matrix n n ℂ) (B : Matrix m m ℂ) (k : ℕ) (hk : 1 ≤ k) :
    ((kroneckerMap (· * ·) A B).charpoly.roots.map (· ^ k)).sum = (A ^ k).trace * (B ^ k).trace := by
  rw [← trace_pow_eq_sum_roots _ k hk, kronecker_pow, trace_kronecker]

/-- **K8b, abstract**: if `tr B^k = conj (tr A^k) · c^k` with `c ≥ 0` real, the eigenvalues of `A ⊗ B` have real
power sums `|tr A^k|² c^k ≥ 0`. -/
theorem k8b_of_conj (A : Matrix n n ℂ) (B : Matrix m m ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hconj : ∀ k, 1 ≤ k → (B ^ k).trace = conj ((A ^ k).trace) * (c : ℂ) ^ k) (k : ℕ) (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 ≤ r ∧ ((kroneckerMap (· * ·) A B).charpoly.roots.map (· ^ k)).sum = (r : ℂ) := by
  refine ⟨Complex.normSq ((A ^ k).trace) * c ^ k, mul_nonneg (Complex.normSq_nonneg _) (pow_nonneg hc k), ?_⟩
  rw [sum_roots_kron A B k hk, hconj k hk, ← mul_assoc, Complex.mul_conj]
  push_cast
  ring

/-- Traces of powers of the contragredient `(M⁻¹)ᵀ` from K8a: `charpoly M' = charpoly (Q • M⁻¹)` and
`tr M'^k = conj (tr M^k)` give `tr ((M⁻¹)ᵀ)^k = conj (tr M^k) · (Q⁻¹)^k`. -/
theorem trace_dual_pow (M M' : Matrix n n ℂ) {Q : ℝ} (hQ : Q ≠ 0)
    (hdual : M'.charpoly = ((Q : ℂ) • M⁻¹).charpoly)
    (hconj : ∀ k, 1 ≤ k → (M' ^ k).trace = conj ((M ^ k).trace)) (k : ℕ) (hk : 1 ≤ k) :
    ((M⁻¹)ᵀ ^ k).trace = conj ((M ^ k).trace) * ((Q⁻¹ : ℝ) : ℂ) ^ k := by
  have h1 := trace_pow_eq_of_charpoly_eq M' _ hdual k hk
  rw [hconj k hk, _root_.smul_pow, trace_smul, smul_eq_mul] at h1
  have hQc : (Q : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hQ)
  rw [← transpose_pow, trace_transpose, h1, Complex.ofReal_inv, inv_pow, mul_comm ((Q : ℂ) ^ k), mul_assoc,
    mul_inv_cancel₀ hQc, mul_one]

/-- **K8b (Katz p.22)**: the Frobenius `M ⊗ (M⁻¹)ᵀ` of `G ⊗ G^∨` at a point (with K8a's `M'`, `Q = q^d > 0`) has
power sums `|tr M^k|² / Q^k`, real and `≥ 0`. -/
theorem k8b_nonneg (M M' : Matrix n n ℂ) {Q : ℝ} (hQ : 0 < Q)
    (hdual : M'.charpoly = ((Q : ℂ) • M⁻¹).charpoly)
    (hconj : ∀ k, 1 ≤ k → (M' ^ k).trace = conj ((M ^ k).trace)) (k : ℕ) (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 ≤ r ∧ ((kroneckerMap (· * ·) M (M⁻¹)ᵀ).charpoly.roots.map (· ^ k)).sum = (r : ℂ) :=
  k8b_of_conj M _ (inv_nonneg.2 hQ.le) (trace_dual_pow M M' hQ.ne' hdual hconj) k hk

end K8b

end Degeneration
end RamanujanPetersson


end

-- ===== S4.Def_RP_Degeneration_K8bT =====
section

/-!
# S4-Degeneration, K8b G7a: K8a and conjugate traces from the finite levels of a coefficient tower to `ℂ`

For a coefficient tower `T` (`O = lim Λ_n`, `CoeffTower`):
* `isUnit_of_tower`: `x` is a unit if every `π_n x` is; `exists_mat_lim`: a compatible family of matrices over the
  `Λ_n` has a limit over `O`; `poly_eq_of_tower`, `charpoly_eq_of_tower`: equality is detected on all levels;
* `map_nonsing_inv`: `(M⁻¹).map f = (M.map f)⁻¹` for `IsUnit M.det`;
* **`charpoly_dual_tower`**: K8a on every level (`charpoly B_n = charpoly (c_n • A_n⁻¹)`) gives it over `O`;
  `charpoly_dual_map`: it passes along any ring map (to `ℂ`);
* `charpoly_mat_of_lin`: K8aU's linear-map form in bases (matrix form, `A` invertible);
* `trace_pow_map`, **`conj_trace_of_sum`**: conjugate traces over `ℂ` from trace-formula sums `Σ a_t u_t`,
  `Σ a_t v_t` with `ι a_t` real and `ι v_t = conj (ι u_t)`;
* **`k8b_tower`**: K8b (`k8b_nonneg`) for the limit matrices mapped to `ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.Degeneration

open Polynomial Matrix ComplexConjugate

section Tower

variable {O : Type} [CommRing O] (T : CoeffTower O)

/-- **A unit on every level is a unit** (`O = lim Λ_n`). -/
theorem isUnit_of_tower (x : O) (h : ∀ n, IsUnit (T.π n x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := T.exists_lim (fun n => (↑((h n).unit⁻¹) : T.Λ n)) (fun n => by
    apply Units.eq_inv_of_mul_eq_one_left
    rw [IsUnit.unit_spec, ← T.t_π n x, ← map_mul, IsUnit.mul_val_inv, map_one])
  refine IsUnit.of_mul_eq_one y (T.ext _ _ fun n => ?_)
  rw [map_mul, hy n, map_one]
  exact (h n).mul_val_inv

/-- **Limit of a compatible family of matrices.** -/
theorem exists_mat_lim {ι : Type} (A : ∀ n, Matrix ι ι (T.Λ n))
    (hA : ∀ n, (A (n + 1)).map (T.t n) = A n) : ∃ M : Matrix ι ι O, ∀ n, M.map (T.π n) = A n := by
  have h : ∀ i j, ∃ x : O, ∀ n, T.π n x = A n i j := fun i j =>
    T.exists_lim (fun n => A n i j) (fun n => congrFun (congrFun (hA n) i) j)
  choose M hM using h
  exact ⟨M, fun n => Matrix.ext fun i j => hM i j n⟩

/-- **Polynomials over `O` agreeing on every level are equal.** -/
theorem poly_eq_of_tower {P Q : O[X]} (h : ∀ n, P.map (T.π n) = Q.map (T.π n)) : P = Q :=
  Polynomial.ext fun k => T.ext _ _ fun n => by
    have := congrArg (fun R => Polynomial.coeff R k) (h n)
    simpa only [Polynomial.coeff_map] using this

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The inverse commutes with ring maps** for an invertible determinant. -/
theorem map_nonsing_inv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix ι ι R) (hM : IsUnit M.det) : (M⁻¹).map f = (M.map f)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hM, Matrix.map_one _ f.map_zero f.map_one]

/-- **K8a over `O` from K8a on every level**: `charpoly B = charpoly (c • A⁻¹)` and `A` invertible. -/
theorem charpoly_dual_tower (A B : Matrix ι ι O) (c : O) (hA : ∀ n, IsUnit (A.map (T.π n)).det)
    (h : ∀ n, (B.map (T.π n)).charpoly = ((T.π n c) • (A.map (T.π n))⁻¹).charpoly) :
    IsUnit A.det ∧ B.charpoly = (c • A⁻¹).charpoly := by
  have hu : IsUnit A.det := isUnit_of_tower T _ fun n => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact hA n
  refine ⟨hu, poly_eq_of_tower T fun n => ?_⟩
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, h n, Matrix.map_smul' (T.π n) c (A⁻¹) (map_mul _),
    map_nonsing_inv (T.π n) A hu]

/-- **K8a along a ring map** (e.g. `O → ℂ`). -/
theorem charpoly_dual_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : Matrix ι ι R) (c : R) (hu : IsUnit A.det) (h : B.charpoly = (c • A⁻¹).charpoly) :
    (B.map f).charpoly = (f c • (A.map f)⁻¹).charpoly := by
  rw [Matrix.charpoly_map, h, ← Matrix.charpoly_map, Matrix.map_smul' f c (A⁻¹) (map_mul f),
    map_nonsing_inv f A hu]

/-- **Traces of powers along a ring map.** -/
theorem trace_pow_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R)
    (k : ℕ) : ((A.map f) ^ k).trace = f ((A ^ k).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow f.mapMatrix A k, RingHom.mapMatrix_apply,
    ← AddMonoidHom.map_trace f]

/-- **Conjugate traces from trace-formula sums**: `x = Σ a_t u_t`, `y = Σ a_t v_t` with `ι a_t` real and
`ι v_t = conj (ι u_t)` give `ι y = conj (ι x)`. -/
theorem conj_trace_of_sum {α : Type} (s : Finset α) (ιC : O →+* ℂ) (a u v : α → O)
    (ha : ∀ t, conj (ιC (a t)) = ιC (a t)) (huv : ∀ t, ιC (v t) = conj (ιC (u t))) {x y : O}
    (hx : x = ∑ t ∈ s, a t * u t) (hy : y = ∑ t ∈ s, a t * v t) : ιC y = conj (ιC x) := by
  subst hx hy
  simp only [map_sum, map_mul, huv, ha]

/-- **K8a in matrix form**: from `charpoly F' = charpoly (c • F⁻¹)` (K8aU's shape), in bases `b`, `b'`:
`A = [F]_b` is invertible and `charpoly [F']_b' = charpoly (c • A⁻¹)`. -/
theorem charpoly_mat_of_lin {R V V' : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V']
    [Module R V'] [Module.Free R V] [Module.Finite R V] [Module.Free R V'] [Module.Finite R V']
    (b : Module.Basis ι R V) (b' : Module.Basis ι R V') (F : V ≃ₗ[R] V) (F' : V' →ₗ[R] V') (c : R)
    (h : LinearMap.charpoly F' = LinearMap.charpoly (c • (F.symm : V →ₗ[R] V))) :
    IsUnit (LinearMap.toMatrix b b (F : V →ₗ[R] V)).det ∧
      (LinearMap.toMatrix b' b' F').charpoly = (c • (LinearMap.toMatrix b b (F : V →ₗ[R] V))⁻¹).charpoly := by
  have hmul : LinearMap.toMatrix b b (F : V →ₗ[R] V) * LinearMap.toMatrix b b (F.symm : V →ₗ[R] V) = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    ext x
    simp
  refine ⟨Matrix.isUnit_det_of_right_inverse hmul, ?_⟩
  rw [Matrix.inv_eq_right_inv hmul, ← map_smul (LinearMap.toMatrix b b) c (F.symm : V →ₗ[R] V),
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, h]

/-- **K8b from the levels of a tower**: if `A`, `B` over `O` satisfy K8a on every level with scalars `π_n c`, `ι c`
is a positive real `Q`, and the traces of the powers of `B` are conjugate to those of `A` under `ι`, then the traces of
`k`-th powers of `ι A ⊗ (ι A)⁻ᵀ` (Frobenius on `G ⊗ G^∨`) are nonnegative reals. -/
theorem k8b_tower (A B : Matrix ι ι O) (c : O) (ιC : O →+* ℂ) {Q : ℝ} (hQ : 0 < Q) (hc : ιC c = Q)
    (hA : ∀ n, IsUnit (A.map (T.π n)).det)
    (h : ∀ n, (B.map (T.π n)).charpoly = ((T.π n c) • (A.map (T.π n))⁻¹).charpoly)
    (hconj : ∀ k, 1 ≤ k → ιC ((B ^ k).trace) = conj (ιC ((A ^ k).trace))) (k : ℕ) (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((kroneckerMap (· * ·) (A.map ιC) ((A.map ιC)⁻¹)ᵀ).charpoly.roots.map (· ^ k)).sum = (r : ℂ) := by
  obtain ⟨hu, hd⟩ := charpoly_dual_tower T A B c hA h
  have hdual := charpoly_dual_map ιC A B c hu hd
  rw [hc] at hdual
  exact k8b_nonneg (A.map ιC) (B.map ιC) hQ hdual
    (fun k hk => by rw [trace_pow_map, trace_pow_map]; exact hconj k hk) k hk

end Tower

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_Degeneration_K8bG =====
section

/-!
# S4-Degeneration, K8b G7b: conjugate traces from geometric (inverse) Frobenius powers

The trace formula (S4-EtArith-C2 `trace_formula_A1_h1c`) computes traces of powers of the *geometric* Frobenius
`F⁻¹`. This file turns conjugacy of those traces into K8b's `hconj` (traces of powers of `F`):
* `charpoly_inv_eq`: equal characteristic polynomials of invertible matrices give equal ones of the inverses;
* `smul_inv_mul_inv_smul`: `(Q • M⁻¹) * (Q⁻¹ • M) = 1` over a field;
* **`conj_trace_of_inv`**: over `ℂ`, from K8a's `charpoly M' = charpoly (Q • M⁻¹)` (`Q` real, nonzero) and
  `tr (M'⁻¹)^k = conj (tr (M⁻¹)^k)` for `k ≥ 1`, get `tr M'^k = conj (tr M^k)` for `k ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.Degeneration

open Polynomial Matrix ComplexConjugate

section Geo

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Inverses of matrices with equal characteristic polynomials** have equal characteristic polynomials. -/
theorem charpoly_inv_eq {R : Type} [CommRing R] (X Y : Matrix ι ι R) (hX : IsUnit X.det) (hY : IsUnit Y.det)
    (h : X.charpoly = Y.charpoly) : X⁻¹.charpoly = Y⁻¹.charpoly := by
  have hd : X.det = Y.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, h, ← Matrix.det_eq_sign_charpoly_coeff]
  rw [Matrix.charpoly_inv X ((Matrix.isUnit_iff_isUnit_det X).2 hX),
    Matrix.charpoly_inv Y ((Matrix.isUnit_iff_isUnit_det Y).2 hY), ← Matrix.reverse_charpoly,
    ← Matrix.reverse_charpoly, h, hd]

/-- `(Q • M⁻¹) * (Q⁻¹ • M) = 1` over a field, for `Q ≠ 0` and `M` invertible. -/
theorem smul_inv_mul_inv_smul {K : Type} [Field K] (M : Matrix ι ι K) (hM : IsUnit M.det) {Q : K} (hQ : Q ≠ 0) :
    (Q • M⁻¹) * (Q⁻¹ • M) = 1 := by
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hQ, Matrix.nonsing_inv_mul M hM, one_smul]

/-- **Conjugate traces of powers from conjugate traces of inverse powers** (K8a duality, `Q` real). -/
theorem conj_trace_of_inv (M M' : Matrix ι ι ℂ) (hM : IsUnit M.det) {Q : ℝ} (hQ : Q ≠ 0)
    (hdual : M'.charpoly = ((Q : ℂ) • M⁻¹).charpoly)
    (hconj : ∀ k, 1 ≤ k → ((M'⁻¹) ^ k).trace = conj (((M⁻¹) ^ k).trace)) (k : ℕ) (hk : 1 ≤ k) :
    (M' ^ k).trace = conj ((M ^ k).trace) := by
  have hQc : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hQ
  have hmul := smul_inv_mul_inv_smul M hM hQc
  have hu : IsUnit ((Q : ℂ) • M⁻¹).det := Matrix.isUnit_det_of_right_inverse hmul
  have hd : M'.det = ((Q : ℂ) • M⁻¹).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hdual, ← Matrix.det_eq_sign_charpoly_coeff]
  have hM' : IsUnit M'.det := hd ▸ hu
  have hinv : (M'⁻¹).charpoly = (((Q : ℂ)⁻¹) • M).charpoly := by
    rw [charpoly_inv_eq M' _ hM' hu hdual, Matrix.inv_eq_right_inv hmul]
  have h1 : (M' ^ k).trace = (Q : ℂ) ^ k * ((M⁻¹) ^ k).trace := by
    rw [trace_pow_eq_of_charpoly_eq M' _ hdual k hk, _root_.smul_pow, trace_smul, smul_eq_mul]
  have h2 : ((M'⁻¹) ^ k).trace = ((Q : ℂ)⁻¹) ^ k * (M ^ k).trace := by
    rw [trace_pow_eq_of_charpoly_eq _ _ hinv k hk, _root_.smul_pow, trace_smul, smul_eq_mul]
  have h3 : (M ^ k).trace = (Q : ℂ) ^ k * conj (((M⁻¹) ^ k).trace) := by
    rw [← hconj k hk, h2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hQc, one_pow, one_mul]
  rw [h1, h3, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]

end Geo

end RamanujanPetersson.Degeneration

end

end

-- ===== S4.Def_RP_Degeneration_K8bF =====
section

/-!
# S4-Degeneration, K8b G7f (generic assembly): positive traces from level-wise trace-formula sums

Over a coefficient tower `T` (`O = lim Λ_n`, with `ιC : O →+* ℂ`):
* `trace_inv_pow_tower`: `Tr((A⁻¹)^k) = x` in `O` from the level identities `Tr(((A mod π_n)⁻¹)^k) = π_n x`;
* **`k8b_of_sums`**: if `A`, `B` (the Frobenius matrices of `G_ψ`, `G_ψ̄` at a point) satisfy K8a on every level
  (`charpoly B_n = charpoly (c_n • A_n⁻¹)`, `ιC c = Q > 0`), and on every level the inverse traces are the
  trace-formula sums `Tr((A_n⁻¹)^k) = π_n (-Σ_a t_a u_a)`, `Tr((B_n⁻¹)^k) = π_n (-Σ_a t_a v_a)` with `ιC t_a` real
  and `ιC v_a = conj (ιC u_a)`, then the power sums of the eigenvalues of `A ⊗ (A⁻¹)ᵀ` are real `≥ 0` (K8b).
-/

set_option autoImplicit false

namespace RamanujanPetersson.Degeneration

open Polynomial Matrix ComplexConjugate

section Tower

variable {O : Type} [CommRing O] (T : CoeffTower O)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isUnit_det_of_tower (A : Matrix ι ι O) (hA : ∀ n, IsUnit (A.map (T.π n)).det) : IsUnit A.det :=
  isUnit_of_tower T _ fun n => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact hA n

/-- **Inverse traces in `O` from the levels.** -/
theorem trace_inv_pow_tower (A : Matrix ι ι O) (hA : ∀ n, IsUnit (A.map (T.π n)).det) (k : ℕ) (x : O)
    (hx : ∀ n, (((A.map (T.π n))⁻¹) ^ k).trace = T.π n x) : ((A⁻¹) ^ k).trace = x :=
  T.ext _ _ fun n => by
    rw [← trace_pow_map (T.π n) (A⁻¹) k, map_nonsing_inv (T.π n) A (isUnit_det_of_tower T A hA)]
    exact hx n

theorem det_map_isUnit {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R)
    (hA : IsUnit A.det) : IsUnit (A.map f).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hA.map f

/-- **K8b from level-wise K8a and trace-formula sums.** -/
theorem k8b_of_sums (A B : Matrix ι ι O) (c : O) (ιC : O →+* ℂ) {Q : ℝ} (hQ : 0 < Q) (hc : ιC c = Q)
    (hA : ∀ n, IsUnit (A.map (T.π n)).det) (hB : ∀ n, IsUnit (B.map (T.π n)).det)
    (h : ∀ n, (B.map (T.π n)).charpoly = ((T.π n c) • (A.map (T.π n))⁻¹).charpoly)
    {α : Type} (S : ℕ → Finset α) (t u v : ℕ → α → O)
    (ht : ∀ k a, conj (ιC (t k a)) = ιC (t k a)) (huv : ∀ k a, ιC (v k a) = conj (ιC (u k a)))
    (hx : ∀ k, 1 ≤ k → ∀ n, (((A.map (T.π n))⁻¹) ^ k).trace = T.π n (-∑ a ∈ S k, t k a * u k a))
    (hy : ∀ k, 1 ≤ k → ∀ n, (((B.map (T.π n))⁻¹) ^ k).trace = T.π n (-∑ a ∈ S k, t k a * v k a))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((kroneckerMap (· * ·) (A.map ιC) ((A.map ιC)⁻¹)ᵀ).charpoly.roots.map (· ^ k)).sum = (r : ℂ) := by
  obtain ⟨hu, hd⟩ := charpoly_dual_tower T A B c hA h
  have huB : IsUnit B.det := isUnit_det_of_tower T B hB
  refine k8b_tower T A B c ιC hQ hc hA h (fun j hj => ?_) k hk
  have hdual : (B.map ιC).charpoly = ((Q : ℂ) • (A.map ιC)⁻¹).charpoly := by
    rw [← hc]
    exact charpoly_dual_map ιC A B c hu hd
  have hinv : ∀ l, 1 ≤ l → (((B.map ιC)⁻¹) ^ l).trace = conj ((((A.map ιC)⁻¹) ^ l).trace) := by
    intro l hl
    rw [← map_nonsing_inv ιC A hu, ← map_nonsing_inv ιC B huB, trace_pow_map, trace_pow_map]
    refine conj_trace_of_sum (S l) ιC (t l) (fun a => -u l a) (fun a => -v l a) (ht l)
      (fun a => by rw [map_neg, map_neg, huv, map_neg]) ?_ ?_
    · exact (trace_inv_pow_tower T A hA l _ (hx l hl)).trans
        (by simp only [mul_neg, Finset.sum_neg_distrib])
    · exact (trace_inv_pow_tower T B hB l _ (hy l hl)).trans
        (by simp only [mul_neg, Finset.sum_neg_distrib])
  have hc' := conj_trace_of_inv (A.map ιC) (B.map ιC) (det_map_isUnit ιC A hu) hQ.ne' hdual hinv j hj
  rw [trace_pow_map, trace_pow_map] at hc'
  exact hc'

end Tower

end RamanujanPetersson.Degeneration


end

-- ===== S4.Def_RP_Degeneration_K8bM =====
section

/-!
# S4-Degeneration, K8b G7f (linear-map level over a tower)

* `trace_inv_pow_toMatrix`: `Tr(((toMatrix b b F)⁻¹)^k) = Tr((F⁻¹)^k)` for a linear automorphism `F`;
* **`k8b_lin_tower`**: for compatible level automorphisms `F₁ n`, `F₂ n` (the arithmetic Frobenius of `G_ψ`,
  `G_ψ̄` at a point, in compatible bases) with K8a on every level (`charpoly F₂ n = charpoly (c_n • F₁ n⁻¹)`,
  K8aU) and the trace-formula sums on every level (`Tr((F₁ n⁻¹)^k) = π_n (-Σ_a u_a t_a)`,
  `Tr((F₂ n⁻¹)^k) = π_n (-Σ_a v_a t_a)`, K8bL), the limit matrix `A` over `O` has real non-negative power sums
  of the eigenvalues of `A ⊗ (A⁻¹)ᵀ` (K8b).
-/

set_option autoImplicit false

namespace RamanujanPetersson.Degeneration

open Polynomial Matrix ComplexConjugate

section Lin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem toMatrix_mul_symm {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (b : Module.Basis ι R V)
    (F : V ≃ₗ[R] V) :
    LinearMap.toMatrix b b (F : V →ₗ[R] V) * LinearMap.toMatrix b b (F.symm : V →ₗ[R] V) = 1 := by
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]
  congr 1
  ext v
  simp

/-- **Inverse traces of a matrix of a linear automorphism.** -/
theorem trace_inv_pow_toMatrix {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V] (b : Module.Basis ι R V) (F : V ≃ₗ[R] V) (k : ℕ) :
    (((LinearMap.toMatrix b b (F : V →ₗ[R] V))⁻¹) ^ k).trace =
      LinearMap.trace R V ((F.symm : V →ₗ[R] V) ^ k) := by
  rw [Matrix.inv_eq_right_inv (toMatrix_mul_symm b F), LinearMap.toMatrix_pow,
    LinearMap.trace_eq_matrix_trace R b]

end Lin

section Tower

variable {O : Type} [CommRing O] (T : CoeffTower O)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **K8b over a tower at the linear-map level.** -/
theorem k8b_lin_tower (V₁ V₂ : ℕ → Type) [∀ n, AddCommGroup (V₁ n)] [∀ n, Module (T.Λ n) (V₁ n)]
    [∀ n, Module.Free (T.Λ n) (V₁ n)] [∀ n, Module.Finite (T.Λ n) (V₁ n)] [∀ n, AddCommGroup (V₂ n)]
    [∀ n, Module (T.Λ n) (V₂ n)] [∀ n, Module.Free (T.Λ n) (V₂ n)] [∀ n, Module.Finite (T.Λ n) (V₂ n)]
    (F₁ : ∀ n, V₁ n ≃ₗ[T.Λ n] V₁ n) (F₂ : ∀ n, V₂ n ≃ₗ[T.Λ n] V₂ n)
    (b₁ : ∀ n, Module.Basis ι (T.Λ n) (V₁ n)) (b₂ : ∀ n, Module.Basis ι (T.Λ n) (V₂ n))
    (h₁ : ∀ n, (LinearMap.toMatrix (b₁ (n + 1)) (b₁ (n + 1)) (F₁ (n + 1) : V₁ (n + 1) →ₗ[T.Λ (n + 1)] V₁ (n + 1))).map
      (T.t n) = LinearMap.toMatrix (b₁ n) (b₁ n) (F₁ n : V₁ n →ₗ[T.Λ n] V₁ n))
    (h₂ : ∀ n, (LinearMap.toMatrix (b₂ (n + 1)) (b₂ (n + 1)) (F₂ (n + 1) : V₂ (n + 1) →ₗ[T.Λ (n + 1)] V₂ (n + 1))).map
      (T.t n) = LinearMap.toMatrix (b₂ n) (b₂ n) (F₂ n : V₂ n →ₗ[T.Λ n] V₂ n))
    (c : O) (ιC : O →+* ℂ) {Q : ℝ} (hQ : 0 < Q) (hc : ιC c = Q)
    (hdual : ∀ n, LinearMap.charpoly (F₂ n : V₂ n →ₗ[T.Λ n] V₂ n) =
      LinearMap.charpoly (T.π n c • ((F₁ n).symm : V₁ n →ₗ[T.Λ n] V₁ n)))
    {α : Type} (S : ℕ → Finset α) (t u v : ℕ → α → O)
    (ht : ∀ k a, conj (ιC (t k a)) = ιC (t k a)) (huv : ∀ k a, ιC (v k a) = conj (ιC (u k a)))
    (hx : ∀ k, 1 ≤ k → ∀ n, LinearMap.trace (T.Λ n) (V₁ n) (((F₁ n).symm : V₁ n →ₗ[T.Λ n] V₁ n) ^ k) =
      T.π n (-∑ a ∈ S k, u k a * t k a))
    (hy : ∀ k, 1 ≤ k → ∀ n, LinearMap.trace (T.Λ n) (V₂ n) (((F₂ n).symm : V₂ n →ₗ[T.Λ n] V₂ n) ^ k) =
      T.π n (-∑ a ∈ S k, v k a * t k a)) :
    ∃ A : Matrix ι ι O, (∀ n, A.map (T.π n) = LinearMap.toMatrix (b₁ n) (b₁ n) (F₁ n : V₁ n →ₗ[T.Λ n] V₁ n)) ∧
      ∀ k, 1 ≤ k → ∃ r : ℝ, 0 ≤ r ∧
        ((kroneckerMap (· * ·) (A.map ιC) ((A.map ιC)⁻¹)ᵀ).charpoly.roots.map (· ^ k)).sum = (r : ℂ) := by
  obtain ⟨A, hA⟩ := exists_mat_lim T (fun n => LinearMap.toMatrix (b₁ n) (b₁ n) (F₁ n : V₁ n →ₗ[T.Λ n] V₁ n)) h₁
  obtain ⟨B, hB⟩ := exists_mat_lim T (fun n => LinearMap.toMatrix (b₂ n) (b₂ n) (F₂ n : V₂ n →ₗ[T.Λ n] V₂ n)) h₂
  refine ⟨A, hA, fun k hk => ?_⟩
  have hlev := fun n => charpoly_mat_of_lin (b₁ n) (b₂ n) (F₁ n) (F₂ n : V₂ n →ₗ[T.Λ n] V₂ n) (T.π n c) (hdual n)
  have hsw : ∀ (k : ℕ) (w : ℕ → α → O), ∑ a ∈ S k, w k a * t k a = ∑ a ∈ S k, t k a * w k a :=
    fun k w => Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine k8b_of_sums T A B c ιC hQ hc (fun n => by rw [hA n]; exact (hlev n).1)
    (fun n => by rw [hB n]; exact Matrix.isUnit_det_of_right_inverse (toMatrix_mul_symm (b₂ n) (F₂ n)))
    (fun n => by rw [hA n, hB n]; exact (hlev n).2) S t u v ht huv
    (fun j hj n => by rw [hA n, trace_inv_pow_toMatrix, hx j hj n, hsw])
    (fun j hj n => by rw [hB n, trace_inv_pow_toMatrix, hy j hj n, hsw]) k hk

/-- **K8b over a tower in K8aU's form**: the level constants `c'` with `q · c' = π_n c0` (`q` invertible). -/
theorem k8b_lin_tower_q (V₁ V₂ : ℕ → Type) [∀ n, AddCommGroup (V₁ n)] [∀ n, Module (T.Λ n) (V₁ n)]
    [∀ n, Module.Free (T.Λ n) (V₁ n)] [∀ n, Module.Finite (T.Λ n) (V₁ n)] [∀ n, AddCommGroup (V₂ n)]
    [∀ n, Module (T.Λ n) (V₂ n)] [∀ n, Module.Free (T.Λ n) (V₂ n)] [∀ n, Module.Finite (T.Λ n) (V₂ n)]
    (F₁ : ∀ n, V₁ n ≃ₗ[T.Λ n] V₁ n) (F₂ : ∀ n, V₂ n ≃ₗ[T.Λ n] V₂ n)
    (b₁ : ∀ n, Module.Basis ι (T.Λ n) (V₁ n)) (b₂ : ∀ n, Module.Basis ι (T.Λ n) (V₂ n))
    (h₁ : ∀ n, (LinearMap.toMatrix (b₁ (n + 1)) (b₁ (n + 1)) (F₁ (n + 1) : V₁ (n + 1) →ₗ[T.Λ (n + 1)] V₁ (n + 1))).map
      (T.t n) = LinearMap.toMatrix (b₁ n) (b₁ n) (F₁ n : V₁ n →ₗ[T.Λ n] V₁ n))
    (h₂ : ∀ n, (LinearMap.toMatrix (b₂ (n + 1)) (b₂ (n + 1)) (F₂ (n + 1) : V₂ (n + 1) →ₗ[T.Λ (n + 1)] V₂ (n + 1))).map
      (T.t n) = LinearMap.toMatrix (b₂ n) (b₂ n) (F₂ n : V₂ n →ₗ[T.Λ n] V₂ n))
    (q : ℕ) (hq : ∀ n, IsUnit ((q : T.Λ n))) (c0 : O) (ιC : O →+* ℂ) {Q : ℝ} (hQ : 0 < Q)
    (hc : ιC c0 = (q : ℂ) * Q)
    (hdual : ∀ n, ∃ c' : T.Λ n, (q : T.Λ n) * c' = T.π n c0 ∧
      LinearMap.charpoly (F₂ n : V₂ n →ₗ[T.Λ n] V₂ n) = LinearMap.charpoly (c' • ((F₁ n).symm : V₁ n →ₗ[T.Λ n] V₁ n)))
    {α : Type} (S : ℕ → Finset α) (t u v : ℕ → α → O)
    (ht : ∀ k a, conj (ιC (t k a)) = ιC (t k a)) (huv : ∀ k a, ιC (v k a) = conj (ιC (u k a)))
    (hx : ∀ k, 1 ≤ k → ∀ n, LinearMap.trace (T.Λ n) (V₁ n) (((F₁ n).symm : V₁ n →ₗ[T.Λ n] V₁ n) ^ k) =
      T.π n (-∑ a ∈ S k, u k a * t k a))
    (hy : ∀ k, 1 ≤ k → ∀ n, LinearMap.trace (T.Λ n) (V₂ n) (((F₂ n).symm : V₂ n →ₗ[T.Λ n] V₂ n) ^ k) =
      T.π n (-∑ a ∈ S k, v k a * t k a)) :
    ∃ A : Matrix ι ι O, (∀ n, A.map (T.π n) = LinearMap.toMatrix (b₁ n) (b₁ n) (F₁ n : V₁ n →ₗ[T.Λ n] V₁ n)) ∧
      ∀ k, 1 ≤ k → ∃ r : ℝ, 0 ≤ r ∧
        ((kroneckerMap (· * ·) (A.map ιC) ((A.map ιC)⁻¹)ᵀ).charpoly.roots.map (· ^ k)).sum = (r : ℂ) := by
  have hqO : IsUnit (q : O) := isUnit_of_tower T _ fun n => by
    rw [map_natCast]
    exact hq n
  refine k8b_lin_tower T V₁ V₂ F₁ F₂ b₁ b₂ h₁ h₂ (↑hqO.unit⁻¹ * c0) ιC hQ ?_ (fun n => ?_) S t u v ht huv hx hy
  · have h1 : ιC (↑hqO.unit⁻¹ : O) * (q : ℂ) = 1 := by
      rw [← map_natCast ιC q, ← map_mul, hqO.val_inv_mul, map_one]
    rw [map_mul, hc, ← mul_assoc, h1, one_mul]
  · obtain ⟨c', hc', hch⟩ := hdual n
    have e : T.π n (↑hqO.unit⁻¹ * c0) = c' := by
      rw [map_mul, ← hc', ← map_natCast (T.π n) q, ← mul_assoc, ← map_mul, hqO.val_inv_mul, map_one, one_mul]
    rw [e]
    exact hch

end Tower

end RamanujanPetersson.Degeneration


end


