-- Prove2me | Definitions.hex_2b.hex_d6.Def_ConstructiveMOE_FreePowers
-- name    : ConstructiveMOE_FreePowers
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:23.982718+00:00
-- url     : https://prove2.me/theorems/2bd623bf-6e95-587b-a0df-1797d89b1207
-- title:
--   Free powers $[F_k^\gamma]^\ell$, tuples $s$, $u_s=\lambda(g_s)$, $T_{A,\mathrm{free}}$, $L_{v,\mathrm{free}}$, $K=2\gamma k$, $N=K^\ell$ and $J$ (B.1)–(B.5)
-- statement:
--   $[F_k^\gamma]^\ell=\prod_{\beta=1}^\ell\prod_{\alpha=1}^\gamma F_k^{(\alpha,\beta)}$ with generators $g_{j,\alpha,\beta}$ (copies commute). Tuples $s=(s_1,\dots,s_\ell)$, $s_\beta=(j_\beta,\alpha_\beta,\xi_\beta)\in[k]\times[\gamma]\times\{\pm1\}$; there are $N=K^\ell$, $K=2\gamma k$. With $g_s=\prod_\beta g_{j_\beta,\alpha_\beta,\beta}^{\xi_\beta}$ and $u_s=\lambda(g_s)$ (B.1),
--   $$T_{A,\mathrm{free}}=\sum_{s\ne t}A_{st}u_s^*u_t,\qquad L_{v,\mathrm{free}}=\sum_sv_su_s\qquad(B.3),$$
--   and $J=\sqrt{(K+16\gamma^2)^\ell-K^\ell}$ (B.5).
--
--   **Formalization Note** The group is `Fin ℓ → Fin γ → FreeGroup (Fin k)`; `true` encodes $\xi=+1$; indices are 0-based. The tuples carry a fixed lexicographic linear order, used only for the pairs $s<t$ of the net $\mathcal N_h$ (the set $\mathcal N_h$ does not depend on the order).
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Appendix B.1, pp. 13–14, (B.1)–(B.5)

import Mathlib
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_89.hex_79.Def_ConstructiveMOE_FreeHaar

open Matrix

/-!
# Free powers `[F_k^γ]^ℓ`, the tuples `s`, the unitaries `u_s`, `T_{A,free}`, `L_{v,free}` and `J`

Shou–Gorshkov, arXiv:2609.23946v2, Appendix B.1, pp. 13–14, (B.1)–(B.3), (B.5).

* `[F_k^γ]^ℓ = Π_{β=1}^ℓ Π_{α=1}^γ F_k^{(α,β)}` is the group `Fin ℓ → Fin γ → FreeGroup (Fin k)` with
  the pointwise law (generators of different copies commute); the generator `g_{j,α,β}` of the copy
  `(α, β)` is `FreeGroup.of j` in coordinate `(β, α)` (`Pi.mulSingle`).
* A tuple `s = (s_1, …, s_ℓ)`, `s_β = (j_β, α_β, ξ_β) ∈ [k] × [γ] × {±1}`, is an element of
  `Tup k γ ℓ = Fin ℓ → Fin k × Fin γ × Bool` (`true` is `ξ = +1`, `false` is `ξ = −1`); there are
  `N = K^ℓ`, `K = 2γk`, of them. Indices are 0-based.
* `g_s := Π_{β=1}^ℓ g_{j_β,α_β,β}^{ξ_β}` and `u_s := λ(g_s)` on `ℓ²([F_k^γ]^ℓ)` (B.1).
* `T_{A,free} := Σ_{s ≠ t} A_st u_s* u_t` and `L_{v,free} := Σ_s v_s u_s` (B.3), `*` the adjoint.
* `J := ((K + 16γ²)^ℓ − K^ℓ)^{1/2}` (B.5).
The tuples carry a fixed linear order (lexicographic in `β`, then `(j, α, ξ)`), used only to index
the pairs `s < t` of the explicit net `N_h` of Appendix B.2 (the paper orders `[N]` implicitly; the
set `N_h` does not depend on the order, since swapping `a, b` maps `(x, y)` to `(x, −y)`).
-/

namespace ConstructiveMOE

noncomputable section

/-- The free power `[F_k^γ]^ℓ = Π_{β ∈ [ℓ]} Π_{α ∈ [γ]} F_k^{(α,β)}` (p. 13). -/
abbrev FreePow (k γ ℓ : ℕ) := Fin ℓ → Fin γ → FreeGroup (Fin k)

/-- The generator `g_{j,α,β}` of the copy `F_k^{(α,β)}` (p. 13). -/
def genB {k γ ℓ : ℕ} (j : Fin k) (α : Fin γ) (β : Fin ℓ) : FreePow k γ ℓ :=
  Pi.mulSingle β (Pi.mulSingle α (FreeGroup.of j))

/-- The tuples `s = (s_β)_{β ∈ [ℓ]}`, `s_β = (j_β, α_β, ξ_β) ∈ [k] × [γ] × {±1}` (p. 13). -/
def Tup (k γ ℓ : ℕ) : Type := Fin ℓ → Fin k × Fin γ × Bool

instance (k γ ℓ : ℕ) : Fintype (Tup k γ ℓ) :=
  inferInstanceAs (Fintype (Fin ℓ → Fin k × Fin γ × Bool))

instance (k γ ℓ : ℕ) : DecidableEq (Tup k γ ℓ) :=
  inferInstanceAs (DecidableEq (Fin ℓ → Fin k × Fin γ × Bool))

/-- The lexicographic key of a tuple. -/
def tupLex {k γ ℓ : ℕ} (s : Tup k γ ℓ) : Lex (Fin ℓ → Lex (Fin k × Lex (Fin γ × Bool))) :=
  toLex fun β => toLex ((s β).1, toLex ((s β).2.1, (s β).2.2))

/-- A fixed (lexicographic) linear order on the tuples, indexing the pairs `s < t` of `N_h`. -/
instance (k γ ℓ : ℕ) : LinearOrder (Tup k γ ℓ) :=
  LinearOrder.lift' tupLex (by
    intro s t h
    funext β
    have := congrFun (toLex.injective h) β
    simp only [toLex_inj, Prod.mk.injEq] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2))

/-- The sign `ξ ∈ {±1}` as an integer exponent (`true ↦ +1`, `false ↦ −1`). -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- `g_s := Π_{β=1}^ℓ g_{j_β,α_β,β}^{ξ_β}` (B.1). -/
def gTup {k γ ℓ : ℕ} (s : Tup k γ ℓ) : FreePow k γ ℓ :=
  (List.ofFn fun β : Fin ℓ => genB (s β).1 (s β).2.1 β ^ sgn (s β).2.2).prod

/-- `u_s := λ(g_s)` on `ℓ²([F_k^γ]^ℓ)` (B.1). -/
def uTup {k γ ℓ : ℕ} (s : Tup k γ ℓ) : L2 (FreePow k γ ℓ) →L[ℂ] L2 (FreePow k γ ℓ) :=
  leftReg (gTup s)

/-- `T_{A,free} := Σ_{s ≠ t} A_st u_s* u_t` (B.3). -/
def TAfreeB {k γ ℓ : ℕ} (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) :
    L2 (FreePow k γ ℓ) →L[ℂ] L2 (FreePow k γ ℓ) :=
  ∑ s, ∑ t, if s = t then 0 else A s t • (star (uTup s) * uTup t)

/-- `L_{v,free} := Σ_s v_s u_s` (B.3). -/
def LvFree {k γ ℓ : ℕ} (v : Tup k γ ℓ → ℂ) : L2 (FreePow k γ ℓ) →L[ℂ] L2 (FreePow k γ ℓ) :=
  ∑ s, v s • uTup s

/-- `K = 2γk` (p. 13). -/
def Kpar (k γ : ℕ) : ℕ := 2 * γ * k

/-- `N = K^ℓ = (2γk)^ℓ`, the number of tuples (p. 13). -/
def Npar (k γ ℓ : ℕ) : ℕ := Kpar k γ ^ ℓ

/-- `J = ((K + 16γ²)^ℓ − K^ℓ)^{1/2}` (B.5). -/
def Jconst (k γ ℓ : ℕ) : ℝ :=
  Real.sqrt (((Kpar k γ : ℝ) + 16 * (γ : ℝ) ^ 2) ^ ℓ - (Kpar k γ : ℝ) ^ ℓ)

end

end ConstructiveMOE


