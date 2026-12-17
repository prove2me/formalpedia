-- Prove2me | Definitions.hex_35.hex_06.Def_MultidimBFM_Section5
-- name    : MultidimBFM_Section5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:11.346996+00:00
-- url     : https://prove2.me/theorems/3506528f-8b2b-5462-8c32-3752f45d09f8
-- title:
--   Mechanisms 2ndOpt-Poly, Additive, M⁽¹⁾ᵢ, M⁽²⁾ᵢ, 2ndOpt-CDemd and the modified XOS-Gen
-- statement:
--   1. $\mathrm{opt}'_i$ is a $\gamma$-approximation of $\mathrm{opt}_i$ computed from player $i$'s report; $\mathrm{Val}=\max_{i\in N_1}\mathrm{opt}'_i$.
--   2. **2ndOpt-Poly** (p. 27, PDF 28): $wt_e=\lceil2nv_e/\mathrm{Val}\rceil$; for $i\in N_2$, $T^*_i\in\arg\min\{c_i(S):S\subseteq G_i,\ wt(S)\ge n\}$; $\hat\imath$ = smallest $i\in N_2$ with $c_i(T^*_i)\le B$; output $T^*_{\hat\imath}$, pay $B$ to $\hat\imath$; $\emptyset$ if no such player.
--   3. **Additive** (p. 28, PDF 29): $V_1$ a $\beta$-approximation of $V^*_1$ from $N_1$'s reports; $w_e=\lceil nv(e)/(\lambda V_1)\rceil$, $u'_e=w_e-\frac{B_{new}}{B}c(e)$, $B_{new}=4n$, $S^*$ an optimal knapsack solution over $U_2$; output $S^*$ with probability $p$, else 2ndOpt-Poly's output (independent split).
--   4. **$M^{(1)}_i$** (p. 30, PDF 31): $T^*_i\in\arg\max\{v(S)-\frac{\mathrm{Val}}{2B}c_i(S):S\subseteq G_i,\ v(S)\le\mathrm{Val}/2\}$; if its objective is $\ge\mathrm{Val}/8$ output $T^*_i$, pay $\frac{2B}{\mathrm{Val}}v(T^*_i)-\frac B4$, flag 1; else $\emptyset$, $0$, flag 0. **$M^{(2)}_i$**: $e^*_i\in\arg\min\{c_i(e):e\in G_i,\ v(e)\ge\mathrm{Val}/8\}$; if $c_i(e^*_i)\le B$ output $\{e^*_i\}$, pay $B$, flag 1; else $\emptyset$, $0$, flag 0.
--   5. **2ndOpt-CDemd**: split, $j\in\{1,2\}$ uniformly; the smallest $i\in N_2$ whose $M^{(j)}_i$ sets flag 1 receives $M^{(j)}_i$'s set and payment; $\emptyset$ if none.
--   6. **Modified XOS-Gen** (p. 31): XOS-Gen with 2ndOpt replaced by 2ndOpt-CDemd.
--
--   **Formalization Note** Boundary conventions: no output when $\mathrm{Val}\le0$ (2ndOpt-Poly, 2ndOpt-CDemd: the weights and $M^{(1)}$ divide by $\mathrm{Val}$); no payment for $T^*=\emptyset$; $S^*=\emptyset$ when $V_1=0$. $M^{(2)}_i$'s printed "if $c_i(e)\le B$, return $T^*_i$" is read with $e^*_i$; it returns $\emptyset$, flag 0 when no $e$ has $v(e)\ge\mathrm{Val}/8$. Additive's unused input $r$ is omitted.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §5.2.1–5.2.2, pp. 27–31, PDF 28–32

import Mathlib
import Definitions.hex_c8.hex_95.Def_MultidimBFM_XOSGen

namespace MultidimBFM

/-!
# Section 5.2 mechanisms: 2ndOpt-Poly, Algorithm Additive, M⁽¹⁾ᵢ, M⁽²⁾ᵢ, 2ndOpt-CDemd and the
# modified XOS-Gen

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3: Mechanism 2ndOpt-Poly (p. 27, PDF 28), Algorithm Additive (p. 28, PDF 29),
Mechanisms M⁽¹⁾ᵢ, M⁽²⁾ᵢ and 2ndOpt-CDemd (p. 30, PDF 31), modified XOS-Gen (p. 31, PDF 32).

**Formalization Note.**
* `optOf … i ci = max {v(S) : S ⊆ G_i, c_i(S) ≤ B}` is `opt_i` as a function of player `i`'s
  cost alone; a `γ`-approximation rule `apx` returns `opt'_i = apx i c_i` with
  `opt_i/γ ≤ opt'_i ≤ opt_i` (it reads only player `i`'s report, as in step 2 of both
  mechanisms). `Val = max_{i ∈ N₁} opt'_i` (`0` when `N₁ = ∅`).
* 2ndOpt-Poly: `wt_e = ⌈2n v(e)/Val⌉`, `T*_i ∈ argmin {c_i(S) : S ⊆ G_i, wt(S) ≥ n}` (a selection
  rule, ties open); `î` = the smallest `i ∈ N₂` whose problem is feasible with `c_i(T*_i) ≤ B`.
  **Boundary conventions:** when `Val ≤ 0` (e.g. `N₁ = ∅`) the mechanism returns `∅` without
  payment (`wt_e` divides by `Val`); a winner is paid `B` only if `T*_î ≠ ∅` (only possible for
  `n = 0`; NPT).
* Algorithm Additive: `V₁` is a `β`-approximation of `V*₁` computed from `N₁`'s reports
  (a rule `knap` with `V*₁/β ≤ V₁ ≤ V*₁` that depends only on the reports of `N₁`); step 3
  solves the knapsack problem with `w_e = ⌈n v(e)/(λV₁)⌉`, `u'_e = w_e − (B_new/B) c(e)`,
  capacity `B_new = 4n`; step 4 runs 2ndOpt-Poly on an independent fresh split. Step 3 outputs
  `∅` when `V₁ = 0` (boundary repair). The unused input parameter `r` is omitted.
* `M⁽¹⁾ᵢ`, `M⁽²⁾ᵢ` (single-player mechanisms with target `Val`): selection rules for
  `T*_i ∈ argmax {v(S) − (Val/2B) c_i(S) : S ⊆ G_i, v(S) ≤ Val/2}` and
  `e*_i ∈ argmin {c_i(e) : e ∈ G_i, v(e) ≥ Val/8}`. M⁽²⁾ᵢ's printed "If c_i(e) ≤ B, return T*_i"
  reads `e*_i` in both places; when no `e ∈ G_i` has `v(e) ≥ Val/8` it returns `∅`, flag `0`.
* 2ndOpt-CDemd: random outcome (split, `j`), `j = false` ↦ `M⁽¹⁾`, `j = true` ↦ `M⁽²⁾`; the
  smallest `i ∈ N₂` with flag `1` wins and receives `M⁽ʲ⁾ᵢ`'s set and payment. When `Val ≤ 0`
  it returns `∅` without payment (boundary convention: M⁽¹⁾ divides by `Val`).
* The modified XOS-Gen replaces 2ndOpt by 2ndOpt-CDemd, run on its own randomness.
-/

open Finset

/-- `opt_i` as a function of player `i`'s cost function alone. -/
noncomputable def optOf {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (i : Fin k) (ci : CostFn n) : ℝ :=
  fmax ((G owner i).powerset.filter (fun S => ci S ≤ B)) v

/-- `apx` is a `γ`-approximation of `opt_i` on every allowed report of player `i`. -/
def IsOptApprox {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B γ : ℝ) (apx : Fin k → CostFn n → ℝ) : Prop :=
  ∀ i, ∀ ci ∈ C i, optOf owner v B i ci / γ ≤ apx i ci ∧ apx i ci ≤ optOf owner v B i ci

/-- `Val = max_{i ∈ N₁} opt'_i` (`0` when `N₁ = ∅`). -/
noncomputable def targetVal {n k : ℕ} (apx : Fin k → CostFn n → ℝ) (ω : Split k)
    (c : Profile n k) : ℝ :=
  fmax (univ.filter (fun i => ω i = false)) (fun i => apx i (c i))

/-- `wt_e = ⌈2n v(e)/Val⌉` (2ndOpt-Poly step 3). -/
noncomputable def polyWt {n : ℕ} (v : Finset (Fin n) → ℝ) (Val : ℝ) (e : Fin n) : ℝ :=
  (⌈2 * (n : ℝ) * v {e} / Val⌉ : ℤ)

/-- The feasible sets `{S ⊆ G_i : wt(S) ≥ n}` of player `i` in 2ndOpt-Poly. -/
noncomputable def polyFamily {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (Val : ℝ) (i : Fin k) : Finset (Finset (Fin n)) :=
  (G owner i).powerset.filter (fun S => (n : ℝ) ≤ ∑ e ∈ S, polyWt v Val e)

/-- Specification of the step-3 rule of 2ndOpt-Poly: for every `i ∈ N₂` whose problem is feasible,
`tsel ω c i` is a minimum-`c_i`-cost feasible set. -/
def IsPolyTSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (apx : Fin k → CostFn n → ℝ)
    (tsel : Split k → Profile n k → Fin k → Finset (Fin n)) : Prop :=
  ∀ ω c i, InClass C c → ω i = true → (polyFamily owner v (targetVal apx ω c) i).Nonempty →
    tsel ω c i ∈ polyFamily owner v (targetVal apx ω c) i ∧
    ∀ S ∈ polyFamily owner v (targetVal apx ω c) i, c i (tsel ω c i) ≤ c i S

/-- The winner `î` of 2ndOpt-Poly (step 4), if any. -/
noncomputable def polyWinner {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (apx : Fin k → CostFn n → ℝ) (tsel : Split k → Profile n k → Fin k → Finset (Fin n))
    (ω : Split k) (c : Profile n k) : Option (Fin k) := by
  classical
  exact
    let W := univ.filter (fun i => ω i = true ∧
      (polyFamily owner v (targetVal apx ω c) i).Nonempty ∧ c i (tsel ω c i) ≤ B)
    if h : 0 < targetVal apx ω c ∧ W.Nonempty then some (W.min' h.2) else none

/-- Mechanism 2ndOpt-Poly on the split `ω`. -/
noncomputable def polyMech {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (apx : Fin k → CostFn n → ℝ) (tsel : Split k → Profile n k → Fin k → Finset (Fin n))
    (ω : Split k) : DetMech n k :=
  ⟨fun c => match polyWinner owner v B apx tsel ω c with
      | some i => tsel ω c i
      | none => ∅,
   fun c j => if polyWinner owner v B apx tsel ω c = some j ∧ tsel ω c j ≠ ∅ then B else 0⟩

/-- The uniform distribution on splits. -/
noncomputable def uniformSplit {k : ℕ} : Split k → ℝ := fun _ => 1 / 2 ^ k

/-- `knap` is a `β`-approximation of `V*₁` that reads only the reports of `N₁`. -/
def IsKnapApprox {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B β : ℝ) (knap : Split k → Profile n k → ℝ) : Prop :=
  (∀ ω c, InClass C c →
      xosGenV1 owner v B c ω / β ≤ knap ω c ∧ knap ω c ≤ xosGenV1 owner v B c ω) ∧
  ∀ ω (c c' : Profile n k), (∀ i, ω i = false → c i = c' i) → knap ω c = knap ω c'

/-- `w_e = ⌈n v(e)/(λV₁)⌉` (Algorithm Additive step 3). -/
noncomputable def addWt {n : ℕ} (v : Finset (Fin n) → ℝ) (lam V1 : ℝ) (e : Fin n) : ℝ :=
  (⌈(n : ℝ) * v {e} / (lam * V1)⌉ : ℤ)

/-- Algorithm Additive step 3 specification: whenever `V₁ > 0`, `sel ω c` solves the knapsack
problem over `U₂` with values `u'_e = w_e − (B_new/B) c(e)`, weights `w_e`, capacity
`B_new = 4n`. -/
def IsAdditiveSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ) (knap : Split k → Profile n k → ℝ)
    (sel : Split k → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω c, InClass C c → 0 < knap ω c →
    sel ω c ⊆ U2 owner ω ∧ ∑ e ∈ sel ω c, addWt v lam (knap ω c) e ≤ 4 * n ∧
    ∀ T, T ⊆ U2 owner ω → ∑ e ∈ T, addWt v lam (knap ω c) e ≤ 4 * n →
      ∑ e ∈ T, (addWt v lam (knap ω c) e - 4 * n / B * totalCost owner c {e}) ≤
        ∑ e ∈ sel ω c, (addWt v lam (knap ω c) e - 4 * n / B * totalCost owner c {e})

/-- Probability of the outcome `(ω, coin, ω')` of Algorithm Additive: split, coin `P(true) = p`,
independent split for 2ndOpt-Poly. -/
noncomputable def additiveProb {k : ℕ} (p : ℝ) : Split k × Bool × Split k → ℝ :=
  fun x => (1 / 2 ^ k) * (if x.2.1 then p else 1 - p) * (1 / 2 ^ k)

/-- The allocation of Algorithm Additive on the outcome `(ω, coin, ω')`. -/
noncomputable def additiveAlloc {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (B : ℝ) (knap : Split k → Profile n k → ℝ) (sel : Split k → Profile n k → Finset (Fin n))
    (apx : Fin k → CostFn n → ℝ) (tsel : Split k → Profile n k → Fin k → Finset (Fin n)) :
    Split k × Bool × Split k → Profile n k → Finset (Fin n) :=
  fun x c => if x.2.1 then (if 0 < knap x.1 c then sel x.1 c else ∅)
    else (polyMech owner v B apx tsel x.2.2).alloc c

/-- Specification of `M⁽¹⁾ᵢ`'s constrained-demand answer: for `Val > 0` and an allowed report
`ci`, `m1sel i Val ci ∈ argmax {v(S) − (Val/2B) c_i(S) : S ⊆ G_i, v(S) ≤ Val/2}`. -/
def IsM1Sel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) : Prop :=
  ∀ i Val, 0 < Val → ∀ ci ∈ C i,
    m1sel i Val ci ⊆ G owner i ∧ v (m1sel i Val ci) ≤ Val / 2 ∧
    ∀ S, S ⊆ G owner i → v S ≤ Val / 2 →
      v S - Val / (2 * B) * ci S ≤ v (m1sel i Val ci) - Val / (2 * B) * ci (m1sel i Val ci)

/-- Mechanism `M⁽¹⁾ᵢ` with target `Val` (p. 30, PDF 31). -/
noncomputable def mechM1 {n k : ℕ} (v : Finset (Fin n) → ℝ) (B : ℝ)
    (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (i : Fin k) (Val : ℝ) : SingleMech n := by
  classical
  exact
  ⟨fun ci => if Val / 8 ≤ v (m1sel i Val ci) - Val / (2 * B) * ci (m1sel i Val ci)
      then m1sel i Val ci else ∅,
   fun ci => if Val / 8 ≤ v (m1sel i Val ci) - Val / (2 * B) * ci (m1sel i Val ci)
      then 2 * B / Val * v (m1sel i Val ci) - B / 4 else 0,
   fun ci => decide (Val / 8 ≤ v (m1sel i Val ci) - Val / (2 * B) * ci (m1sel i Val ci))⟩

/-- Specification of `M⁽²⁾ᵢ`'s argmin: when some `e ∈ G_i` has `v(e) ≥ Val/8`,
`m2sel i Val ci` is such an `e` of minimum cost `c_i(e)`. -/
def IsM2Sel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (m2sel : Fin k → ℝ → CostFn n → Fin n) : Prop :=
  ∀ i Val, ∀ ci ∈ C i, (∃ e ∈ G owner i, Val / 8 ≤ v {e}) →
    m2sel i Val ci ∈ G owner i ∧ Val / 8 ≤ v {m2sel i Val ci} ∧
    ∀ e ∈ G owner i, Val / 8 ≤ v {e} → ci {m2sel i Val ci} ≤ ci {e}

/-- Mechanism `M⁽²⁾ᵢ` with target `Val` (p. 30, PDF 31). -/
noncomputable def mechM2 {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (m2sel : Fin k → ℝ → CostFn n → Fin n) (i : Fin k) (Val : ℝ) : SingleMech n := by
  classical
  exact
  ⟨fun ci => if (∃ e ∈ G owner i, Val / 8 ≤ v {e}) ∧ ci {m2sel i Val ci} ≤ B
      then {m2sel i Val ci} else ∅,
   fun ci => if (∃ e ∈ G owner i, Val / 8 ≤ v {e}) ∧ ci {m2sel i Val ci} ≤ B then B else 0,
   fun ci => decide ((∃ e ∈ G owner i, Val / 8 ≤ v {e}) ∧ ci {m2sel i Val ci} ≤ B)⟩

/-- `M⁽ʲ⁾ᵢ` for `j = false` (M⁽¹⁾) and `j = true` (M⁽²⁾). -/
noncomputable def mechMj {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (m2sel : Fin k → ℝ → CostFn n → Fin n)
    (j : Bool) (i : Fin k) (Val : ℝ) : SingleMech n :=
  if j then mechM2 owner v B m2sel i Val else mechM1 v B m1sel i Val

/-- The winner of 2ndOpt-CDemd on outcome `(ω, j)`: the smallest `i ∈ N₂` whose `M⁽ʲ⁾ᵢ` sets
flag `1` (none when `Val ≤ 0`). -/
noncomputable def cdemdWinner {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (apx : Fin k → CostFn n → ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n))
    (m2sel : Fin k → ℝ → CostFn n → Fin n) (x : Split k × Bool) (c : Profile n k) :
    Option (Fin k) := by
  classical
  exact
    let W := univ.filter (fun i => x.1 i = true ∧
      (mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 c)).flag (c i) = true)
    if h : 0 < targetVal apx x.1 c ∧ W.Nonempty then some (W.min' h.2) else none

/-- Mechanism 2ndOpt-CDemd on outcome `(ω, j)` (p. 30, PDF 31). -/
noncomputable def cdemdMech {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (apx : Fin k → CostFn n → ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n))
    (m2sel : Fin k → ℝ → CostFn n → Fin n) (x : Split k × Bool) : DetMech n k :=
  ⟨fun c => match cdemdWinner owner v B apx m1sel m2sel x c with
      | some i => (mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 c)).alloc (c i)
      | none => ∅,
   fun c j => match cdemdWinner owner v B apx m1sel m2sel x c with
      | some i => if i = j then
          (mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 c)).pay (c i) else 0
      | none => 0⟩

/-- The uniform distribution on (split, `j`). -/
noncomputable def halfSplitProb {k : ℕ} : Split k × Bool → ℝ := fun _ => (1 / 2 ^ k) * (1 / 2)

/-- Probability of the outcome `(ω, coin, (ω', j))` of the modified XOS-Gen. -/
noncomputable def xosGenCDemdProb {k : ℕ} (p : ℝ) : Split k × Bool × (Split k × Bool) → ℝ :=
  fun x => coinProb p (x.1, x.2.1) * halfSplitProb x.2.2

/-- The allocation of the modified XOS-Gen (2ndOpt replaced by 2ndOpt-CDemd), p. 31, PDF 32. -/
noncomputable def xosGenCDemdAlloc {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (B : ℝ) (sel : Split k → Profile n k → Finset (Fin n)) (apx : Fin k → CostFn n → ℝ)
    (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (m2sel : Fin k → ℝ → CostFn n → Fin n) :
    Split k × Bool × (Split k × Bool) → Profile n k → Finset (Fin n) :=
  fun x c => if x.2.1 then (if 0 < xosGenV1 owner v B c x.1 then sel x.1 c else ∅)
    else (cdemdMech owner v B apx m1sel m2sel x.2.2).alloc c

end MultidimBFM


