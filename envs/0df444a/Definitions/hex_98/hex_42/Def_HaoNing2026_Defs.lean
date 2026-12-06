-- Prove2me | Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
-- name    : HaoNing2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T06:43:09.563025+00:00
-- url     : https://prove2.me/theorems/984224d5-189a-599d-b865-0b4e2e64a053
-- title:
--   $p(Z)$, the distinct-sums property, and the determinant $D_k$ and permanent $P_k$ of (2.1)
-- statement:
--   For a finite type $Z$, $p(Z)$ is the least prime divisor of $|Z|$ (Nat.minFac, which is $1$ when $|Z|=1$). For $a,b:\{0,\dots,k-1\}\to Z$, HasDistinctSums $a\,b$ means some permutation $\sigma$ makes the sums $a_i+b_{\sigma(i)}$ pairwise distinct. For characters $\chi_1,\dots,\chi_k:Z\to\mathbb C^\times$, $D_k=\det(\chi_i(a_\ell))_{i,\ell}$ and $P_k=\operatorname{per}(\chi_i(b_\ell))_{i,\ell}$.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Section 1 (notation $p(L)$, Conjecture 1.1) and Section 2, display (2.1)

import Mathlib

/-!
# Definitions for Hao and Ning (2026), the Dasgupta-Karolyi-Serra-Szegedy conjecture

Source: Yueyang Hao, Bo Ning, *A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture*,
arXiv:2612.04436v1 (2026).
-/

namespace HaoNing2026

/-- `p(Z)`, the least prime divisor of `|Z|` (for `|Z| ≥ 2`; `Nat.minFac 1 = 1`). -/
def leastPrimeDivisor (Z : Type*) [Fintype Z] : ℕ := (Fintype.card Z).minFac

/-- Some permutation `σ` of the indices makes the sums `a i + b (σ i)` pairwise distinct. -/
def HasDistinctSums {Z : Type*} [AddCommGroup Z] {k : ℕ} (a b : Fin k → Z) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i + b (σ i))

/-- `D_k(χ_1, …, χ_k) = det (χ_i(a_ℓ))_{i,ℓ}` from (2.1). -/
noncomputable def charDet {Z : Type*} [AddCommGroup Z] {k : ℕ} (χ : Fin k → AddChar Z ℂ)
    (a : Fin k → Z) : ℂ :=
  (Matrix.of fun i l => χ i (a l)).det

/-- `P_k(χ_1, …, χ_k) = per (χ_i(b_ℓ))_{i,ℓ}` from (2.1). -/
noncomputable def charPerm {Z : Type*} [AddCommGroup Z] {k : ℕ} (χ : Fin k → AddChar Z ℂ)
    (b : Fin k → Z) : ℂ :=
  (Matrix.of fun i l => χ i (b l)).permanent

end HaoNing2026


