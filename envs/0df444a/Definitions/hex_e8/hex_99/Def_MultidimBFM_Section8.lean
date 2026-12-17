-- Prove2me | Definitions.hex_e8.hex_99.Def_MultidimBFM_Section8
-- name    : MultidimBFM_Section8
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:19.466037+00:00
-- url     : https://prove2.me/theorems/e899f9d1-f874-516f-8942-596de51efbd7
-- title:
--   The mechanisms M1 and M2 of Theorem 8.2
-- statement:
--   Let $\zeta=\max_i|G_i|$, $e^*=\arg\max_ev(e)$, $v_{\max}=v(e^*)$ (pp. 37–38, PDF 38–39).
--   1. **M1**: split uniformly; $\mathrm{est}=\max\{\mathrm{LP}^*_1,v_{\max}/2\}$; $\ell$ uniform in $\{0,\dots,\lceil\log_2 6\zeta\rceil\}$; $V_1=\mathrm{est}\cdot2^\ell$; run steps 2–3 of XOS-BFInExp with $\lambda=1/2$: $T$ drawn from an optimal solution of (CDLP($U_2$)) with $\kappa=V_1/(2B)$, cap $V_1/2$.
--   2. **M2**: split uniformly; $V'_1$ a $\gamma$-approximation of $V^*_1$ from $N_1$'s reports; $\mathrm{est}=\max\{V'_1,v_{\max}/2\}$; $\ell$ uniform in $\{0,\dots,\lceil\log_2((4\gamma+2)\zeta)\rceil\}$; $V_1=\mathrm{est}\cdot2^\ell$; steps 3–4 of XOS-UniBF with $\lambda=0.5$, $p=0.8$.
--
--   **Formalization Note** Boundary repair: outcome $\emptyset$ / $S^*=\emptyset$ when $V_1=0$. Optimal LP solutions and argmax answers are selection rules (ties open).
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, proof of Theorem 8.2, pp. 37–38, PDF 38–39

import Mathlib
import Definitions.hex_c4.hex_b5.Def_MultidimBFM_Section4
import Definitions.hex_35.hex_06.Def_MultidimBFM_Section5

namespace MultidimBFM

/-!
# The mechanisms `M1`, `M2` of Theorem 8.2 (guarantees relative to `OPT_Alg`)

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3, proof of Theorem 8.2 (pp. 37–38, PDF 38–39).

**Formalization Note.**
* `ζ = max_i |G_i|`; `e* = argmax_e v(e)` and `v_max = v(e*)` (no-overbidding setting).
* `M1`: after the uniformly random split, `est = max{LP*₁, v_max/2}`, `ℓ` uniform in
  `{0, …, ⌈log₂ 6ζ⌉}` (`Nat.clog 2 (6ζ)`), `V₁ = est · 2^ℓ`, then steps 2–3 of XOS-BFInExp with
  `λ = 1/2` on `U₂`: `T ~ x*` for an optimal solution `x*` of LP (1) with `κ = V₁/(2B)`, cap
  `V₁/2`, the remaining mass on `∅`; outcome `∅` when `V₁ = 0` (boundary repair).
* `M2`: `V'₁` is a `γ`-approximation of `V*₁` computed from `N₁`'s reports (`IsKnapApprox`),
  `est = max{V'₁, v_max/2}`, `ℓ` uniform in `{0, …, ⌈log₂((4γ + 2)ζ)⌉}`, `V₁ = est · 2^ℓ`, then
  steps 3–4 of XOS-UniBF with `λ = 0.5`, `p = 0.8`: `S*` with probability `0.8` (`∅` when
  `V₁ = 0`), `{e*}` with probability `0.2`.
-/

open Finset

/-- `ζ = max_i |G_i|`. -/
def zeta {n k : ℕ} (owner : Fin n → Fin k) : ℕ :=
  univ.sup (fun i => (G owner i).card)

/-- `M1`'s number of exponents minus one, `⌈log₂ 6ζ⌉`. -/
def m1Levels {n k : ℕ} (owner : Fin n → Fin k) : ℕ := Nat.clog 2 (6 * zeta owner)

/-- `M1`'s estimate `V₁ = max{LP*₁, v_max/2} · 2^ℓ`. -/
noncomputable def m1V1 {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (estar : Fin n) (c : Profile n k) (ω : Split k) (ℓ : ℕ) : ℝ :=
  max (lpV1 owner v B c ω) (v {estar} / 2) * 2 ^ ℓ

/-- Specification of `M1`'s LP solutions: whenever `V₁ > 0`, `xsel ω ℓ c` is an optimal solution
of (CDLP(U₂)) with `κ = V₁/(2B)` and cap `V₁/2`. -/
def IsM1Sel8 {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℝ) (estar : Fin n)
    (xsel : Split k → ℕ → Profile n k → Finset (Fin n) → ℝ) : Prop :=
  ∀ ω ℓ c, InClass C c → 0 < m1V1 owner v B estar c ω ℓ →
    IsCDLPOptimal owner v c (U2 owner ω) (m1V1 owner v B estar c ω ℓ / (2 * B))
      (m1V1 owner v B estar c ω ℓ / 2) (xsel ω ℓ c)

/-- The outcome distribution of `M1` on report `c`. -/
noncomputable def m1Prob {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (estar : Fin n) (xsel : Split k → ℕ → Profile n k → Finset (Fin n) → ℝ) :
    Profile n k → Finset (Fin n) → ℝ :=
  fun c T => (1 / 2 ^ k) * ∑ ω : Split k, (1 / ((m1Levels owner : ℝ) + 1)) *
    ∑ ℓ : Fin (m1Levels owner + 1),
      (if 0 < m1V1 owner v B estar c ω ℓ then
          xsel ω ℓ c T + (if T = ∅ then 1 - ∑ S, xsel ω ℓ c S else 0)
        else (if T = ∅ then 1 else 0))

/-- `M2`'s number of exponents minus one, `⌈log₂((4γ + 2)ζ)⌉`. -/
noncomputable def m2Levels {n k : ℕ} (owner : Fin n → Fin k) (γ : ℝ) : ℕ :=
  ⌈Real.logb 2 ((4 * γ + 2) * zeta owner)⌉₊

/-- `M2`'s estimate `V₁ = max{V'₁, v_max/2} · 2^ℓ`. -/
noncomputable def m2V1 {n k : ℕ} (v : Finset (Fin n) → ℝ) (estar : Fin n)
    (knap : Split k → Profile n k → ℝ) (c : Profile n k) (ω : Split k) (ℓ : ℕ) : ℝ :=
  max (knap ω c) (v {estar} / 2) * 2 ^ ℓ

/-- Specification of `M2`'s step 3: whenever `V₁ > 0`,
`sel ω ℓ c ∈ argmax {v(S) − (V₁/(2B)) c(S) : S ⊆ U₂, v(S) ≤ V₁/2}`. -/
def IsM2Sel8 {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℝ) (estar : Fin n) (knap : Split k → Profile n k → ℝ)
    (sel : Split k → ℕ → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω ℓ c, InClass C c → 0 < m2V1 v estar knap c ω ℓ →
    IsCDemandMax owner v c (U2 owner ω) (m2V1 v estar knap c ω ℓ / (2 * B))
      (m2V1 v estar knap c ω ℓ / 2) (sel ω ℓ c)

/-- Probability of the outcome `(ω, ℓ, coin)` of `M2`. -/
noncomputable def m2Prob {n k : ℕ} (owner : Fin n → Fin k) (γ : ℝ) :
    Split k × Fin (m2Levels owner γ + 1) × Bool → ℝ :=
  fun x => (1 / 2 ^ k) * (1 / ((m2Levels owner γ : ℝ) + 1)) * (if x.2.2 then 4 / 5 else 1 / 5)

/-- The allocation of `M2` on the outcome `(ω, ℓ, coin)`. -/
noncomputable def m2Alloc {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (γ : ℝ)
    (estar : Fin n) (knap : Split k → Profile n k → ℝ)
    (sel : Split k → ℕ → Profile n k → Finset (Fin n)) :
    Split k × Fin (m2Levels owner γ + 1) × Bool → Profile n k → Finset (Fin n) :=
  fun x c => if x.2.2 then
      (if 0 < m2V1 v estar knap c x.1 x.2.1 then sel x.1 x.2.1 c else ∅) else {estar}

end MultidimBFM


