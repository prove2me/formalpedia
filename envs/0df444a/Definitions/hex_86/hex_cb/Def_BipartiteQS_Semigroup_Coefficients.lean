-- Prove2me | Definitions.hex_86.hex_cb.Def_BipartiteQS_Semigroup_Coefficients
-- name    : BipartiteQS_Semigroup_Coefficients
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:59:59.959669+00:00
-- url     : https://prove2.me/theorems/86cbf165-3dc9-50f8-8507-a1c149fac4a9
-- title:
--   Young frames, Specht modules $\mathcal A(S_k)e_\lambda$, Kronecker coefficients $g_{\mu\nu\lambda}$, Littlewood–Richardson coefficients $c^\lambda_{\mu\nu}$, $H(\bar\lambda)$
-- statement:
--   - **Young frames** (p. 10). $\lambda\vdash(k,r)$: a nonincreasing $\lambda=(\lambda_1,\dots,\lambda_r)\in\mathbb N^r$ with $\sum_i\lambda_i=k$ (at most $r$ nonzero rows, padded by zero rows). Row-wise addition $(\lambda+\lambda')_i=\lambda_i+\lambda'_i$ (p. 39) of frames with the same number of rows.
--   - **Specht modules** (§1.2.1). Number the boxes of $\lambda$ by $1,\dots,k$ row by row from left to right; $R(T)$, $C(T)$ are the permutations preserving each row, resp. column, of this tableau, $r_T=\sum_{\pi\in R(T)}\pi$, $c_T=\sum_{\pi\in C(T)}\operatorname{sgn}(\pi)\pi$, $e_\lambda=r_Tc_T$ (1.10). $V_\lambda$ is the left ideal $\mathcal A(S_k)e_\lambda$ of the group algebra with $S_k$ acting by left multiplication.
--   - **Kronecker coefficient** (2.8), p. 36: $g_{\mu\nu\lambda}$ for $\mu,\nu,\lambda\vdash k$ is the multiplicity of $V_\lambda$ in $V_\mu\otimes V_\nu$, computed as $\dim\hom_{S_k}(V_\mu\otimes V_\nu,V_\lambda)$ (Theorem 2.6).
--   - **Littlewood–Richardson coefficient** (2.11), p. 38: for $\mu\vdash(k_1,d)$, $\nu\vdash(k_2,d)$, $\lambda\vdash(k_1+k_2,d)$, $c^\lambda_{\mu\nu}$ is the multiplicity of $V_\mu\otimes V_\nu$ in $V_\lambda\downarrow^{S_{k_1+k_2}}_{S_{k_1}\times S_{k_2}}$, computed as $\dim\hom_{S_{k_1}\times S_{k_2}}(V_\lambda\!\downarrow,V_\mu\boxtimes V_\nu)$. $S_{k_1}\times S_{k_2}$ is the subgroup of $S_{k_1+k_2}$ permuting $\{1,\dots,k_1\}$ and $\{k_1+1,\dots,k_1+k_2\}$ separately.
--   - **Entropy** (Corollary 2.8): $H(\bar\lambda)=-\sum_i\bar\lambda_i\log_2\bar\lambda_i$ for $\bar\lambda=\lambda/k$, with $0\log0=0$.
--   - **Kronecker support** (Corollary 2.12): the set of triples $(\mu,\nu,\lambda)\in\mathbb N^m\times\mathbb N^n\times\mathbb N^{mn}$ with $\mu\vdash(k,m)$, $\nu\vdash(k,n)$, $\lambda\vdash(k,mn)$ for some $k$ and $g_{\mu\nu\lambda}\ne0$.
--
--   **Formalization Note** The thesis's first definitions of $g_{\mu\nu\lambda}$ (2.2) and $c^\lambda_{\mu\nu}$ (2.10) are through $SU(m)\times SU(n)\subset SU(mn)$ and $U(d)$; it derives the symmetric-group forms (2.8) (pp. 36–37) and (2.11) (pp. 37–38) from them by Schur–Weyl duality and uses (2.8) in the proof of Corollary 2.8. The symmetric-group forms are used here. Any numbering of the boxes gives an equivalent Specht module; the row-reading numbering is a fixed choice. Rows and numbers are 0-based in Lean.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §1.2.1 pp. 10–12; §2.2.2–2.2.4, (2.8), (2.11), pp. 36–39, 45

import Mathlib
import Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants

set_option autoImplicit false

/-!
# Young frames, Specht modules, Kronecker and Littlewood–Richardson coefficients

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §1.2.1 (pp. 10–12: frames, tableaux, Young symmetrisers),
§2.2.2 (pp. 35–37: Kronecker coefficients, (2.8)–(2.9)), §2.2.3 (pp. 37–38:
Littlewood–Richardson coefficients, (2.10)–(2.15)), §2.2.4 (pp. 39–40, 45: row-wise addition,
Corollary 2.8's entropy, Corollary 2.12's semigroup).

Conventions.
* A **Young frame** `λ ⊢ (k, r)` is a nonincreasing `λ : Fin r → ℕ` with `∑ᵢ λᵢ = k`
  (`Frame k r`): at most `r` nonzero rows, padded with zero rows. Every partition of `k` is a
  `Frame k r` for every `r ≥` its number of rows (e.g. `r = k`). Rows are `0`-based.
* The boxes of `λ` are the pairs `(i, j)` with `j < λᵢ` (`Box λ = Σ i, Fin λᵢ`). `rowTableau λ`
  is the Young tableau that numbers the boxes `0, …, k-1` row by row, left to right
  (Mathlib's `finSigmaFinEquiv`).
* `R(T)`, `C(T)` are the row and column groups of that tableau, `r_T = ∑_{π∈R(T)} π`,
  `c_T = ∑_{π∈C(T)} sgn(π) π` and `e_λ = r_T c_T` its Young symmetriser (1.10), p. 11.
* The **Specht module** `V_λ` is the left ideal `A(S_k) e_λ` of the group algebra with `S_k`
  acting by left multiplication; it is the irreducible representation of `S_k` associated with
  `λ` (§1.2.1, pp. 10–12). Any numbering of the boxes gives an equivalent representation; the
  row-reading tableau is a fixed choice.
* The **Kronecker coefficient** `g_{µνλ}` is the multiplicity of `V_λ` in `V_µ ⊗ V_ν` (2.8),
  computed as `dim hom_{S_k}(V_µ ⊗ V_ν, V_λ)` (Theorem 2.6).
* The **Littlewood–Richardson coefficient** `c^λ_{µν}` (`µ ⊢ (k₁, d)`, `ν ⊢ (k₂, d)`,
  `λ ⊢ (k₁ + k₂, d)`) is the multiplicity of `V_µ ⊠ V_ν` in `V_λ ↓^{S_k}_{S_{k₁} × S_{k₂}}`
  (2.11), computed as `dim hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊠ V_ν)` (Theorem 2.6); `S_{k₁} × S_{k₂}`
  is embedded in `S_{k₁+k₂}` as the permutations preserving `{0, …, k₁-1}` and
  `{k₁, …, k₁+k₂-1}`. The thesis derives (2.11) from its first definition (2.10) by Schur–Weyl
  duality, (2.12)–(2.14), p. 38.
* Row-wise addition `(λ + λ')ᵢ = λᵢ + λ'ᵢ` of frames with the same number of rows (p. 39).
-/

namespace BipartiteQS.Semigroup

open scoped TensorProduct

/-- **Young frames** `λ ⊢ (k, r)` (p. 10): nonincreasing `λ : Fin r → ℕ` with `∑ᵢ λᵢ = k`. -/
abbrev Frame (k r : ℕ) := {fr : Fin r → ℕ // Antitone fr ∧ ∑ i, fr i = k}

/-- Row-wise addition of frames (p. 39): `(λ + λ')ᵢ = λᵢ + λ'ᵢ`. -/
def Frame.add {k k' r : ℕ} (fr : Frame k r) (fr' : Frame k' r) : Frame (k + k') r :=
  ⟨fr.1 + fr'.1, fr.2.1.add fr'.2.1, by
    simp only [Pi.add_apply, Finset.sum_add_distrib, fr.2.2, fr'.2.2]⟩

/-- The same frame, regarded as a frame of `k'` boxes when `k = k'`. -/
def Frame.cast {k k' r : ℕ} (h : k = k') (fr : Frame k r) : Frame k' r :=
  ⟨fr.1, fr.2.1, h ▸ fr.2.2⟩

/-- The boxes of the frame `λ`: pairs `(i, j)` (row `i`, column `j`) with `j < λᵢ`. -/
abbrev Box {k r : ℕ} (fr : Frame k r) := (i : Fin r) × Fin (fr.1 i)

/-- The Young tableau of frame `λ` that numbers the boxes `0, …, k-1` row by row, from left to
right. -/
def rowTableau {k r : ℕ} (fr : Frame k r) : Box fr ≃ Fin k :=
  finSigmaFinEquiv.trans (finCongr fr.2.2)

/-- The row of the tableau containing the number `j`. -/
def rowOf {k r : ℕ} (fr : Frame k r) (j : Fin k) : Fin r := ((rowTableau fr).symm j).1

/-- The column of the tableau containing the number `j`. -/
def colOf {k r : ℕ} (fr : Frame k r) (j : Fin k) : ℕ := ((rowTableau fr).symm j).2.val

/-- The row group `R(T)` (p. 11): permutations of `{0, …, k-1}` mapping every number to a number
in the same row of the tableau. -/
def rowGroup {k r : ℕ} (fr : Frame k r) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun π => ∀ j, rowOf fr (π j) = rowOf fr j

/-- The column group `C(T)` (p. 11): permutations mapping every number to a number in the same
column of the tableau. -/
def colGroup {k r : ℕ} (fr : Frame k r) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun π => ∀ j, colOf fr (π j) = colOf fr j

/-- The **Young symmetriser** `e_T = r_T c_T` (1.10), p. 11, of the row-reading tableau, with
`r_T = ∑_{π∈R(T)} π` and `c_T = ∑_{π∈C(T)} sgn(π) π`. -/
noncomputable def youngSym {k r : ℕ} (fr : Frame k r) : MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
  (∑ π ∈ rowGroup fr, MonoidAlgebra.single π 1) *
    (∑ π ∈ colGroup fr, MonoidAlgebra.single π ((Equiv.Perm.sign π : ℤ) : ℂ))

/-- The left regular representation of `S_k` on its group algebra: `π · a = π a`. -/
noncomputable def regRep (k : ℕ) :
    Representation ℂ (Equiv.Perm (Fin k)) (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) where
  toFun π := LinearMap.mulLeft ℂ (MonoidAlgebra.single π 1)
  map_one' := by
    ext a
    simp
  map_mul' π σ := by
    ext a
    simp [MonoidAlgebra.single_mul_single, mul_assoc]

/-- The space of the **Specht module** `V_λ`: the left ideal `A(S_k) e_λ`. -/
noncomputable def spechtSpace {k r : ℕ} (fr : Frame k r) :
    Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) :=
  LinearMap.range (LinearMap.mulRight ℂ (youngSym fr))

/-- The **Specht module** `V_λ`: `S_k` acting on `A(S_k) e_λ` by left multiplication. -/
noncomputable def specht {k r : ℕ} (fr : Frame k r) :
    Representation ℂ (Equiv.Perm (Fin k)) (spechtSpace fr) :=
  (regRep k).subrepresentation (spechtSpace fr) (by
    intro π x hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨MonoidAlgebra.single π 1 * a, by simp [regRep, mul_assoc]⟩)

/-- The **Kronecker coefficient** `g_{µνλ}` (2.8), p. 36: the multiplicity of `V_λ` in
`V_µ ⊗ V_ν`, i.e. `dim hom_{S_k}(V_µ ⊗ V_ν, V_λ)` (Theorem 2.6). -/
noncomputable def kron {k r₁ r₂ r₃ : ℕ} (mu : Frame k r₁) (nu : Frame k r₂) (la : Frame k r₃) :
    ℕ :=
  Module.finrank ℂ (homG (V := spechtSpace mu ⊗[ℂ] spechtSpace nu)
    ((specht mu).tprod (specht nu)) (specht la))

/-- The embedding `S_{k₁} × S_{k₂} → S_{k₁+k₂}`: `σ` permutes `{0, …, k₁-1}` and `τ` permutes
`{k₁, …, k₁+k₂-1}`. -/
def youngEmb (k₁ k₂ : ℕ) :
    Equiv.Perm (Fin k₁) × Equiv.Perm (Fin k₂) →* Equiv.Perm (Fin (k₁ + k₂)) :=
  (finSumFinEquiv.permCongrHom).toMonoidHom.comp (Equiv.Perm.sumCongrHom (Fin k₁) (Fin k₂))

/-- The outer tensor product `V ⊠ W` of a representation of `G` and one of `H`, a representation
of `G × H` (Preliminaries, p. xxv). -/
noncomputable def extTensor {G H V W : Type} [Monoid G] [Monoid H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ H W) :
    Representation ℂ (G × H) (V ⊗[ℂ] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

/-- The **Littlewood–Richardson coefficient** `c^λ_{µν}` (2.11), p. 38, for `µ ⊢ (k₁, d)`,
`ν ⊢ (k₂, d)`, `λ ⊢ (k₁ + k₂, d)`: the multiplicity of `V_µ ⊠ V_ν` in
`V_λ ↓^{S_{k₁+k₂}}_{S_{k₁} × S_{k₂}}`, i.e. `dim hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊠ V_ν)`
(Theorem 2.6). -/
noncomputable def lrCoeff {k₁ k₂ d : ℕ} (mu : Frame k₁ d) (nu : Frame k₂ d)
    (la : Frame (k₁ + k₂) d) : ℕ :=
  Module.finrank ℂ (homG (W := spechtSpace mu ⊗[ℂ] spechtSpace nu)
    ((specht la).comp (youngEmb k₁ k₂)) (extTensor (specht mu) (specht nu)))

/-- The Shannon entropy in bits `H(λ̄) = -∑ᵢ λ̄ᵢ log₂ λ̄ᵢ` of the normalised frame `λ̄ = λ/k`
(Corollary 2.8, p. 39), with `0 log 0 = 0` (zero rows contribute nothing). -/
noncomputable def frameEntropy {k r : ℕ} (fr : Frame k r) : ℝ :=
  ∑ i, -(((fr.1 i : ℝ) / k) * Real.logb 2 ((fr.1 i : ℝ) / k))

/-- The triples `(µ, ν, λ)` with `µ ⊢ (k, m)`, `ν ⊢ (k, n)`, `λ ⊢ (k, mn)` for some `k` and
`g_{µνλ} ≠ 0` (Corollary 2.12, p. 45), as vectors in `ℕ^m × ℕ^n × ℕ^{mn}` under row-wise
addition. -/
def kronSupport (m n : ℕ) : Set ((Fin m → ℕ) × (Fin n → ℕ) × (Fin (m * n) → ℕ)) :=
  {x | ∃ (k : ℕ) (hmu : Antitone x.1 ∧ ∑ i, x.1 i = k) (hnu : Antitone x.2.1 ∧ ∑ i, x.2.1 i = k)
      (hla : Antitone x.2.2 ∧ ∑ i, x.2.2 i = k),
      kron (⟨x.1, hmu⟩ : Frame k m) (⟨x.2.1, hnu⟩ : Frame k n) (⟨x.2.2, hla⟩ : Frame k (m * n)) ≠ 0}

end BipartiteQS.Semigroup


