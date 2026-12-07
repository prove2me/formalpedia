-- Prove2me | Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
-- name    : BosonAntiConc_Fock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:42.69969+00:00
-- url     : https://prove2.me/theorems/620bcac1-d3b7-5fa7-a671-a64961031f0a
-- title:
--   Fock sectors $F_n$, ladder operators, the operator space $\mathcal W=\bigoplus_n W_n$ and the lowering/raising maps $L$, $R$, $H$
-- statement:
--   Fix the number of modes $m$.
--
--   1. **Configurations.** $\Phi_m^n=\{(s_1,\dots,s_m)\in\mathbb N^m:\sum_i s_i=n\}$, with $|\Phi_m^n|=\binom{n+m-1}{n}$ (Eq. (3), p. 2).
--   2. **Fock sector.** $F_n=\mathrm{Sym}^n(\mathbb C^m)$ is the Hilbert space with orthonormal occupation-number basis $|S\rangle$, $S\in\Phi_m^n$ (Eq. (2)).
--   3. **Ladder operators.** The annihilation operator $a_s:F_{n+1}\to F_n$ acts by $a_s|S\rangle=\sqrt{s_s}\,|S-e_s\rangle$ (and $0$ if $s_s=0$); the creation operator $a_s^\dagger:F_n\to F_{n+1}$ is its adjoint.
--   4. **Operator sectors.** $W_n=\mathrm{End}(F_n)$, written as matrices in the Fock basis, with the Hilbert–Schmidt inner product $\langle A,B\rangle=\mathrm{Tr}[A^\dagger B]$, norm $\|A\|_2=\sqrt{\mathrm{Tr}[A^\dagger A]}$ and the Hilbert–Schmidt orthogonal projection onto any subspace.
--   5. **Operator space.** $\mathcal W=\bigoplus_{n\ge0}W_n$, the space of photon-number-preserving operators (Eqs. (7)–(8), (B1)–(B2)).
--   6. **Lowering and raising maps** (Eqs. (B14)–(B15), (B80)–(B81)):
--   $$L(X)=\sum_{s=1}^m a_s X a_s^\dagger,\qquad R(X)=\sum_{s=1}^m a_s^\dagger X a_s,$$
--   so that $L_k=L|_{W_k}:W_k\to W_{k-1}$ and $R_k=R|_{W_{k-1}}:W_{k-1}\to W_k$, with $L=0$ on $W_0$; both act blockwise on $\mathcal W$, and $H=[L,R]=L\circ R-R\circ L$.
--
--   These are the carriers of the $U(m)$ and $\mathfrak{sl}_2$ actions studied in the mission.
--
--   **Formalization Note** $\Phi_m^n$ is Mathlib's `Finset.Nat.antidiagonalTuple m n` as a type, $F_n$ is `EuclideanSpace ℂ Φ`, and $W_n$ is the matrix type over $\Phi_m^n$. The index of the restricted maps is shifted: `lowerMap m k : W_{k+1} → W_k` is the paper's $L_{k+1}$ and `raiseMap m k : W_k → W_{k+1}` is $R_{k+1}$. $\mathcal W$ is the algebraic direct sum `DirectSum ℕ W`, the identification the paper itself makes in Eq. (8). The Hilbert–Schmidt structure is transported from $\ell^2(\Phi\times\Phi)$ through the entrywise identification `hsEquiv`.
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, p. 2 (Eqs. (1)–(3)), p. 4 (Eqs. (7)–(8), (15)–(16)), p. 16 (Eqs. (B1)–(B3)), p. 18 (Eqs. (B14)–(B15)), p. 22 (Eqs. (B80)–(B81)), p. 23 (Hilbert–Schmidt inner product)

import Mathlib

/-!
# Fock sectors, ladder operators, the operator space 𝒲 and the lowering/raising maps

Mhiri, Thomas, Monbroussou, Chabaud, Holmes, Kashefi, *Boson sampling beyond the dilute regime:
second moments and anti-concentration*, arXiv:2604.14323v1:
Section II A 1, Eqs. (1)–(3), p. 2 (Fock space, occupation basis);
Eqs. (7)–(8), p. 4 and (B1)–(B3), p. 16 (operator space 𝒲 = ⊕ₙ Wₙ);
Eqs. (15)–(16), p. 4 and (B14)–(B15), p. 18 (lowering and raising maps L, R);
Eqs. (B80)–(B81), p. 22 (restricted maps L_k, R_k);
Section B 3, p. 23 (Hilbert–Schmidt inner product on Wₙ).

The number of modes `m` is fixed throughout (p. 2: "we fix the number of modes m").
-/

noncomputable section

namespace BosonAntiConc

open Matrix

/-- The **occupation configurations** `Φ_m^n = {(s₁,…,s_m) ∈ ℕ^m : Σ sᵢ = n}` (Eq. (3), p. 2),
as a type: the elements of Mathlib's finset `antidiagonalTuple m n`. -/
abbrev Cfg (m n : ℕ) : Type := ↥(Finset.Nat.antidiagonalTuple m n)

/-- The **n-photon Fock sector** `F_n = Sym^n(ℂ^m)` with its orthonormal occupation-number basis
`|S⟩`, `S ∈ Φ_m^n` (Eq. (2), p. 2). -/
abbrev Fock (m n : ℕ) : Type := EuclideanSpace ℂ (Cfg m n)

/-- The **operator sector** `W_n = End(F_n)`, written as matrices in the Fock basis
(Eq. (8), p. 4). -/
abbrev Op (m n : ℕ) : Type := Matrix (Cfg m n) (Cfg m n) ℂ

/-- The **annihilation operator** `a_s : F_{n+1} → F_n`, `a_s|S⟩ = √(s_s) |S − e_s⟩`
(zero if `s_s = 0`), as a matrix: the entry `⟨T|a_s|S⟩` is `√(S_s)` if `S = T + e_s`, else `0`
(Eqs. (1)–(2), p. 2). The creation operator `a_s† : F_n → F_{n+1}` is its conjugate transpose. -/
def annih (m n : ℕ) (s : Fin m) : Matrix (Cfg m n) (Cfg m (n + 1)) ℂ :=
  fun T S => if (S : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single s 1 then
    ((Real.sqrt ((S : Fin m → ℕ) s : ℝ) : ℝ) : ℂ) else 0

/-- The **lowering map** `L_{n+1} : W_{n+1} → W_n`, `L(X) = Σ_{s=1}^m a_s X a_s†`
(Eq. (B14), p. 18; restriction Eq. (B80), p. 22). In this file the index is shifted:
`lowerMap m n` is the paper's `L_{n+1}`. -/
def lowerMap (m n : ℕ) : Op m (n + 1) →ₗ[ℂ] Op m n where
  toFun X := ∑ s : Fin m, annih m n s * X * (annih m n s)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum]

/-- The **raising map** `R_{n+1} : W_n → W_{n+1}`, `R(Y) = Σ_{s=1}^m a_s† Y a_s`
(Eq. (B15), p. 18; restriction Eq. (B81), p. 22). Index shifted: `raiseMap m n` is the
paper's `R_{n+1}` (the paper's `R_0` is the zero map). -/
def raiseMap (m n : ℕ) : Op m n →ₗ[ℂ] Op m (n + 1) where
  toFun Y := ∑ s : Fin m, (annih m n s)ᴴ * Y * annih m n s
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum]

/-- The **space of photon-number-preserving operators** `𝒲 = ⊕_{n ≥ 0} W_n` (Eqs. (7)–(8), p. 4;
(B1)–(B2), p. 16). The paper identifies `𝒲` (the span of normally ordered monomials with as many
creation as annihilation operators) with the direct sum of the sectors `W_n`; it is modelled as the
algebraic direct sum. -/
abbrev OpSpace (m : ℕ) : Type := DirectSum ℕ (fun n => Op m n)

/-- The lowering map `L` on `𝒲`, acting blockwise: `W_{n+1} → W_n` by `L_{n+1}` and `L = 0` on
`W_0` (Eq. (B14), p. 18). -/
def Lop (m : ℕ) : Module.End ℂ (OpSpace m) :=
  DirectSum.toModule ℂ ℕ (OpSpace m) fun n =>
    match n with
    | 0 => 0
    | k + 1 => (DirectSum.lof ℂ ℕ (fun n => Op m n) k).comp (lowerMap m k)

/-- The raising map `R` on `𝒲`, acting blockwise `W_n → W_{n+1}` by `R_{n+1}`
(Eq. (B15), p. 18). -/
def Rop (m : ℕ) : Module.End ℂ (OpSpace m) :=
  DirectSum.toModule ℂ ℕ (OpSpace m) fun n =>
    (DirectSum.lof ℂ ℕ (fun n => Op m n) (n + 1)).comp (raiseMap m n)

/-- The commutator map `H = [L, R] = L ∘ R − R ∘ L` on `𝒲` (Lemma 2 (Appendix B), p. 18). -/
def Hop (m : ℕ) : Module.End ℂ (OpSpace m) :=
  Lop m * Rop m - Rop m * Lop m

/-- The identification of `W_n` with `ℓ²(Φ_m^n × Φ_m^n)` sending a matrix to its family of
entries. Under it the Euclidean inner product is the **Hilbert–Schmidt inner product**
`⟨A, B⟩ = Tr[A† B] = Σ_{T,S} conj(A_{TS}) B_{TS}` (p. 23). -/
def hsEquiv (m n : ℕ) : Op m n ≃ₗ[ℂ] EuclideanSpace ℂ (Cfg m n × Cfg m n) :=
  (LinearEquiv.curry ℂ ℂ (Cfg m n) (Cfg m n)).symm.trans
    (WithLp.linearEquiv 2 ℂ (Cfg m n × Cfg m n → ℂ)).symm

/-- The **Hilbert–Schmidt norm** `‖X‖₂ = √(Tr[X† X])` of `X ∈ W_n`. -/
def hsNorm (m n : ℕ) (X : Op m n) : ℝ := ‖hsEquiv m n X‖

/-- The **Hilbert–Schmidt orthogonal projection** of `W_n` onto a subspace `V ⊆ W_n`. -/
def hsProj (m n : ℕ) (V : Submodule ℂ (Op m n)) : Op m n →ₗ[ℂ] Op m n :=
  ((hsEquiv m n).symm.toLinearMap.comp
    ((V.map (hsEquiv m n).toLinearMap).starProjection.toLinearMap)).comp
    (hsEquiv m n).toLinearMap

end BosonAntiConc


