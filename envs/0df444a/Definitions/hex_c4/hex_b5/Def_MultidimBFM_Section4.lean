-- Prove2me | Definitions.hex_c4.hex_b5.Def_MultidimBFM_Section4
-- name    : MultidimBFM_Section4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:12.736514+00:00
-- url     : https://prove2.me/theorems/c4b54e5b-04e5-53af-97f1-0d2de6d444a1
-- title:
--   Algorithms XOS-BFInExp, XOS-UniBF, its superadditive variant, and the Theorem 4.16 mechanism
-- statement:
--   Let $e^*=\arg\max_{e\in U}v(e)$ and $v_{\max}=v(e^*)$ (§4.3).
--   1. **XOS-UniBF** (p. 20, PDF 21): $V_1=\max\{v_{-1}(S):S\subseteq U_1,\ c(S)\le B\}$; with probability $p$ output $S^*\in\arg\max_{S\subseteq U_2}\{v(S)-\frac{\lambda V_1}{B}c(S):v(S)\le\lambda V_1\}$, with probability $1-p$ output $\{e^*\}$.
--   2. **Superadditive variant** (§4.3.1, p. 21): $V_1=\mathrm{LP}^*_1$, cap and price based on $\lambda V_1+v_{\max}$.
--   3. **XOS-BFInExp** (p. 18, PDF 19): $V_1=\mathrm{LP}^*_1$; an optimal solution $x^*$ of LP (1) $=$ (CDLP($U_2$)) with $\kappa=\lambda V_1/B$, cap $\lambda V_1$; the outcome $T$ is drawn from $x^*$ (the remaining mass on $\emptyset$). This is a lottery.
--   4. **Theorem 4.16 mechanism** (pp. 22–23): $V_1=\mathrm{LP}^*_1$, $B_{new}=n\lambda V_1/v_{\max}+n$, $w_e=\lceil nv(e)/v_{\max}\rceil$, $u'_e=w_e-\frac{B_{new}+n}{B}c(e)$; $S^*$ maximizes $u'(S)$ over $S\subseteq U_2$ with $w(S)\le B_{new}+n$; with probability $p$ output $S^*$, else $\{e^*\}$.
--
--   **Formalization Note** Every argmax / optimal LP solution is a selection rule (ties open). Boundary repairs: $S^*=\emptyset$ (outcome $\emptyset$ for XOS-BFInExp) when the cap ($\lambda V_1$, resp. $\lambda V_1+v_{\max}$) is $0$; the Theorem 4.16 mechanism outputs $\emptyset$ in its $S^*$ branch when $v_{\max}=0$ ($w_e$ divides by $v_{\max}$).
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §4.2–4.3, pp. 18–23, PDF 19–24

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-!
# The Section 4 algorithms: XOS-BFInExp, XOS-UniBF, its superadditive variant, and the
# additive-knapsack mechanism of Theorem 4.16

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3: Algorithm XOS-BFInExp (p. 18, PDF 19), Algorithm XOS-UniBF (p. 20, PDF 21),
its modification for superadditive costs (§4.3.1, p. 21, PDF 22) and the mechanism in the proof
of Theorem 4.16 (§4.3.2, pp. 22–23, PDF 23–24).

**Formalization Note.**
* `IsTopItem v e` says `e = e* = argmax_{e ∈ U} v(e)` (§4.3, p. 19, PDF 20); `v_max = v({e*})`.
  It is a public choice (it does not depend on costs); ties are left open.
* XOS-UniBF step 2: `V₁ = max {v_{-1}(S) : S ⊆ U₁, c(S) ≤ B}` (`uniBFV1`); the modification for
  superadditive costs and the Theorem 4.16 mechanism use `V₁ = LP*₁ = LP*(U₁)`.
* Each argmax/optimal-LP step is a selection rule constrained by a specification (ties open).
* Random outcomes of XOS-UniBF and its variants are (split, coin); `coinProb p`. The coin
  `false` branch returns `{e*}` (payments `B` to its owner are among the "suitable payments").
* XOS-BFInExp is a lottery: on split `ω` the outcome `T` is drawn from the optimal solution
  `x*` of LP (1), and `∅` gets the remaining mass `1 − Σ_S x*_S`.
* **Boundary repairs** (the price `κ` divides by the cap): when the cap (`λV₁` — zero when
  `V₁ = 0` or, in XOS-UniBF with a free `λ ∈ [0, 1/2]`, when `λ = 0` —, resp. `λV₁ + v_max`) is
  `0`, the `S*` step outputs `∅` and LP (1) is replaced by `x* = 0` (outcome
  `∅`); when `v_max = 0` the Theorem 4.16 mechanism outputs `∅` in its `S*` branch (`w_e` divides
  by `v_max`). Each is disclosed in the theorem items.
-/

open Finset

/-- `e* = argmax_{e ∈ U} v(e)` (§4.3, p. 19, PDF 20). -/
def IsTopItem {n : ℕ} (v : Finset (Fin n) → ℝ) (e : Fin n) : Prop :=
  ∀ e', v {e'} ≤ v {e}

/-- XOS-UniBF step 2: `V₁ = max_{S ⊆ U₁} {v_{-1}(S) : c(S) ≤ B}`. -/
noncomputable def uniBFV1 {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (ω : Split k) : ℝ :=
  fmax ((U1 owner ω).powerset.filter (fun S => totalCost owner c S ≤ B)) (vMinusOne owner v)

/-- XOS-UniBF step 3 specification: whenever `λV₁ > 0`,
`sel ω c ∈ argmax_{S ⊆ U₂} {v(S) − (λV₁/B) c(S) : v(S) ≤ λV₁}`. -/
def IsUniBFSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ) (sel : Split k → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω c, InClass C c → 0 < lam * uniBFV1 owner v B c ω →
    IsCDemandMax owner v c (U2 owner ω) (lam * uniBFV1 owner v B c ω / B)
      (lam * uniBFV1 owner v B c ω) (sel ω c)

/-- Algorithm XOS-UniBF's allocation on outcome `(ω, coin)`: `S*` if the coin is `true`, else
`{e*}`; the `S*` branch outputs `∅` when the price `κ = λV₁/B` is `0` (`λ = 0` or `V₁ = 0`). -/
noncomputable def uniBFAlloc {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (B lam : ℝ) (sel : Split k → Profile n k → Finset (Fin n)) (estar : Fin n) :
    Split k × Bool → Profile n k → Finset (Fin n) :=
  fun x c => if x.2 then (if 0 < lam * uniBFV1 owner v B c x.1 then sel x.1 c else ∅)
    else {estar}

/-- `V₁ = LP*₁`, the optimal value of (BFLP(U₁)). -/
noncomputable def lpV1 {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (ω : Split k) : ℝ :=
  lpStar owner v B c (U1 owner ω)

/-- Modified XOS-UniBF step 3 (§4.3.1): whenever `λV₁ + v_max > 0`,
`sel ω c ∈ argmax_{S ⊆ U₂} {v(S) − ((λV₁ + v_max)/B) c(S) : v(S) ≤ λV₁ + v_max}`, `V₁ = LP*₁`. -/
def IsSuperUniBFSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ) (estar : Fin n)
    (sel : Split k → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω c, InClass C c → 0 < lam * lpV1 owner v B c ω + v {estar} →
    IsCDemandMax owner v c (U2 owner ω) ((lam * lpV1 owner v B c ω + v {estar}) / B)
      (lam * lpV1 owner v B c ω + v {estar}) (sel ω c)

/-- The allocation of the modified XOS-UniBF (§4.3.1). -/
noncomputable def superUniBFAlloc {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (B lam : ℝ) (sel : Split k → Profile n k → Finset (Fin n)) (estar : Fin n) :
    Split k × Bool → Profile n k → Finset (Fin n) :=
  fun x c => if x.2 then
      (if 0 < lam * lpV1 owner v B c x.1 + v {estar} then sel x.1 c else ∅) else {estar}

/-- XOS-BFInExp step 2 specification: whenever `V₁ = LP*₁ > 0`, `xsel ω c` is an optimal solution
of LP (1) = (CDLP(U₂)) with `κ = λV₁/B` and `Val = λV₁`. -/
def IsBFInExpSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ)
    (xsel : Split k → Profile n k → Finset (Fin n) → ℝ) : Prop :=
  ∀ ω c, InClass C c → 0 < lpV1 owner v B c ω →
    IsCDLPOptimal owner v c (U2 owner ω) (lam * lpV1 owner v B c ω / B)
      (lam * lpV1 owner v B c ω) (xsel ω c)

/-- The outcome distribution of XOS-BFInExp on report `c`: a uniformly random split, then
`T ~ x*` (the remaining mass on `∅`); `∅` when `V₁ = 0`. -/
noncomputable def bfInExpProb {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (xsel : Split k → Profile n k → Finset (Fin n) → ℝ) : Profile n k → Finset (Fin n) → ℝ :=
  fun c T => (1 / 2 ^ k) * ∑ ω : Split k,
    (if 0 < lpV1 owner v B c ω then
        xsel ω c T + (if T = ∅ then 1 - ∑ S, xsel ω c S else 0)
      else (if T = ∅ then 1 else 0))

/-- The rounded weight `w_e = ⌈n v(e)/v_max⌉` of the Theorem 4.16 mechanism. -/
noncomputable def alg416Weight {n : ℕ} (v : Finset (Fin n) → ℝ) (estar : Fin n) (e : Fin n) : ℝ :=
  (⌈(n : ℝ) * v {e} / v {estar}⌉ : ℤ)

/-- `B_new = nλV₁/v_max + n` of the Theorem 4.16 mechanism. -/
noncomputable def alg416Bnew {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B lam : ℝ)
    (estar : Fin n) (c : Profile n k) (ω : Split k) : ℝ :=
  (n : ℝ) * lam * lpV1 owner v B c ω / v {estar} + n

/-- Theorem 4.16 mechanism, `S*` step: whenever `v_max > 0`, `sel ω c` solves the knapsack
problem over `U₂` with item values `u'_e = w_e − ((B_new + n)/B) c(e)`, weights `w_e` and capacity
`B_new + n`. -/
def IsAlg416Sel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ) (estar : Fin n)
    (sel : Split k → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω c, InClass C c → 0 < v {estar} →
    sel ω c ⊆ U2 owner ω ∧
    ∑ e ∈ sel ω c, alg416Weight v estar e ≤ alg416Bnew owner v B lam estar c ω + n ∧
    ∀ T, T ⊆ U2 owner ω → ∑ e ∈ T, alg416Weight v estar e ≤ alg416Bnew owner v B lam estar c ω + n →
      ∑ e ∈ T, (alg416Weight v estar e -
          (alg416Bnew owner v B lam estar c ω + n) / B * totalCost owner c {e}) ≤
        ∑ e ∈ sel ω c, (alg416Weight v estar e -
          (alg416Bnew owner v B lam estar c ω + n) / B * totalCost owner c {e})

/-- The allocation of the Theorem 4.16 mechanism on outcome `(ω, coin)`. -/
noncomputable def alg416Alloc {n : ℕ} {k : ℕ} (v : Finset (Fin n) → ℝ) (estar : Fin n)
    (sel : Split k → Profile n k → Finset (Fin n)) :
    Split k × Bool → Profile n k → Finset (Fin n) :=
  fun x c => if x.2 then (if 0 < v {estar} then sel x.1 c else ∅) else {estar}

end MultidimBFM


