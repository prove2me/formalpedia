-- Prove2me | Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
-- name    : DownstreamSwap_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:47.014682+00:00
-- url     : https://prove2.me/theorems/516e9f97-7fa6-550d-b45a-22ce8cb343cd
-- title:
--   Affine utilities, best responses, (maximum) downstream swap regret, conditional bias, ℓ∞-nets
-- statement:
--   The model of Section 1.1 and Definitions 1–5, in $\mathbb R^d$ = `Fin d → ℝ` with the sup norm $\|\cdot\|_\infty$.
--
--   1. **Utilities** (p. 3). $f$ is *affine on* $C$ if $f(\theta x+(1-\theta)y)=\theta f(x)+(1-\theta)f(y)$ for $x,y\in C$, $\theta\in[0,1]$. A utility $u:A\times C\to[0,1]$ affine in the outcome is a family $u(a,\cdot)$ of functions affine on $C$ with values in $[0,1]$ on $C$.
--   2. **Best response** (p. 3). $\mathrm{BR}(u,\hat y)$ is the smallest action (in the fixed linear order of the finite action set $A$) maximizing $a\mapsto u(a,\hat y)$.
--   3. **Downstream swap regret** (Definition 1). For a transcript $\pi_T=((\hat y_t,y_t))_{t\le T}$: $\mathrm{DSR}_{\pi_T}(u)=\max_{\phi:A\to A}\sum_t[u(\phi(\mathrm{BR}(u,\hat y_t)),y_t)-u(\mathrm{BR}(u,\hat y_t),y_t)]$.
--   4. **Maximum downstream swap regret** (Definition 2). $\mathrm{MDSR}_{\pi_T}(k)=\sup_u \mathrm{DSR}_{\pi_T}(u)$ over utilities $u:[k]\times C\to[0,1]$ affine in the outcome ($k\ge1$, actions $[k]$ in their usual order).
--   5. **Best response region** (Definition 3). $S_{u,a}=\{\hat y\in C:\mathrm{BR}(u,\hat y)=a\}$.
--   6. **Conditional bias** (Definition 4). $\beta_{\pi_T}(S)=\|\sum_t 1[\hat y_t\in S](\hat y_t-y_t)\|_\infty$ (not divided by $T$).
--   7. **Lipschitz bound** (p. 3). $L$ bounds the utilities' Lipschitz constants if every affine $f:C\to[0,1]$ satisfies $|f(x)-f(y)|\le L\|x-y\|_\infty$ on $C$.
--   8. **ℓ∞-net** (Definition 5). A finite $C_\epsilon\subseteq C$ with every point of $C$ within sup-distance $\epsilon$ of $C_\epsilon$. Also: the cube $[0,1]^d$ and closed halfspaces $\{x:\langle a,x\rangle\le b\}$.
--
--   **Formalization Note** On transcripts in $C$ the supremum in MDSR is over a nonempty set (the zero utility) bounded by $T$; outside $C$ the real supremum may take the junk value $0$, and every theorem keeps transcripts in $C$ (as a hypothesis or inside the bounded event).
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Section 1.1 and Definitions 1–5, pp. 2–5

import Mathlib

namespace DownstreamSwap

/-!
# The forecasting model: affine utilities, best responses, swap regret and bias

Rivkin, Deo-Campo Vuong, Kleinberg, Onyeze, Sinanaj and Tardos, *Improved Multi-Dimensional
Forecasting for Swap Regret*, arXiv:2606.29533v1: the model of Section 1.1 (pp. 2–3),
Definition 1 (downstream swap regret, p. 3), Definition 2 (maximum downstream swap regret,
p. 3), Definition 3 (best response region, p. 4), Definition 4 (subset conditional bias, p. 5)
and Definition 5 (ℓ∞-net, p. 5). Printed page = PDF page.

**Formalization Note.**
* The ambient space `ℝ^d` is `Fin d → ℝ`. Mathlib's norm on it is the sup norm, so `‖x‖` is the
  paper's `‖x‖_∞` (biases, Lipschitz constants and nets are all in `ℓ∞`).
* A transcript `π_T` is `π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)`, round `t` (0-indexed) holding the
  pair `(ŷ_t, y_t)` = (forecast, outcome).
* `IsAffineOn C f` is "the map `y ↦ f y` is affine on `C`": `f` preserves convex combinations of
  points of `C`. Only values on `C` (a convex set in every theorem) matter; `f` is a function on
  the whole space so that no subtype is needed.
* A utility `u : A × C → [0,1]` is `u : A → (Fin d → ℝ) → ℝ` with `IsUtility C u`: every `u a` is
  affine on `C` and takes values in `[0,1]` on `C`.
* Best responses (p. 3): `br u y` is the **smallest** maximizer of `a ↦ u a y` for the linear
  order of the finite nonempty action type `A` (the paper's "ties are broken consistently using a
  fixed ordering of the actions").
* `dsr π u` is Definition 1, the maximum over all maps `φ : A → A` (a finite maximum).
* `mdsr C k π` is Definition 2: the supremum of `dsr π u` over all utilities `u : [k] × C → [0,1]`
  affine in the outcome, actions `Fin k` with their usual order (`k ≥ 1`, `NeZero k`). The paper
  writes `max`; for a transcript in `C` the set of values is nonempty (the zero utility) and lies in
  `[0, T]` (`φ = id` gives `0`, each summand is at most `1`), so the real `⨆` is that supremum.
  For a transcript leaving `C` the `⨆` may be the junk value `0`; every theorem either assumes the
  transcript lies in `C` or puts "the transcript lies in `C`" inside the event it bounds.
* `bias π S` is Definition 4 (not divided by `T`): `‖∑_t 1[ŷ_t ∈ S](ŷ_t − y_t)‖_∞`.
* `IsLipBound C L` is the paper's "L is an upper bound on the ℓ∞-Lipschitz constant of the
  utilities" (p. 3): every affine `f : C → [0,1]` is `L`-Lipschitz on `C` in `ℓ∞`.
* `IsLinftyNet C Cε ε` is Definition 5: `Cε` is a finite subset of `C` with every point of `C`
  within `ℓ∞`-distance `ε` of `Cε`.
* `cube d = [0,1]^d`.
-/

open Classical

/-- The unit cube `[0,1]^d ⊆ ℝ^d`. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- `f` is affine on `C` (p. 3): it preserves convex combinations of points of `C`. -/
def IsAffineOn {d : ℕ} (C : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    f (θ • x + (1 - θ) • y) = θ * f x + (1 - θ) * f y

/-- A utility `u : A × C → [0,1]` affine in the outcome (Section 1.1, p. 3). -/
def IsUtility {d : ℕ} {A : Type*} (C : Set (Fin d → ℝ)) (u : A → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ a, IsAffineOn C (u a) ∧ ∀ y ∈ C, u a y ∈ Set.Icc (0 : ℝ) 1

/-- The best response `BR(u, ŷ)` (p. 3): the smallest (in the fixed order of `A`) maximizer of
`a ↦ u a ŷ`. -/
noncomputable def br {d : ℕ} {A : Type*} [Fintype A] [LinearOrder A] [Nonempty A]
    (u : A → (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : A :=
  (Finset.univ.filter (fun a => ∀ b, u b y ≤ u a y)).min' (by
    obtain ⟨a, -, ha⟩ :=
      Finset.exists_max_image Finset.univ (fun a => u a y) Finset.univ_nonempty
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun b => ha b (Finset.mem_univ b)⟩⟩)

/-- Downstream swap regret `DSR_{π_T}(u)` (Definition 1, p. 3):
`max_{φ : A → A} ∑_t [u(φ(BR(u, ŷ_t)), y_t) − u(BR(u, ŷ_t), y_t)]`. -/
noncomputable def dsr {d T : ℕ} {A : Type*} [Fintype A] [LinearOrder A] [Nonempty A]
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) (u : A → (Fin d → ℝ) → ℝ) : ℝ :=
  ⨆ φ : A → A, ∑ t, (u (φ (br u (π t).1)) (π t).2 - u (br u (π t).1) (π t).2)

/-- Maximum downstream swap regret `MDSR_{π_T}(k)` (Definition 2, p. 3): the supremum of
`DSR_{π_T}(u)` over all utilities `u : [k] × C → [0,1]` affine in the outcome. -/
noncomputable def mdsr {d T : ℕ} (C : Set (Fin d → ℝ)) (k : ℕ) [NeZero k]
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ⨆ u : {u : Fin k → (Fin d → ℝ) → ℝ // IsUtility C u}, dsr π u.1

/-- The best response region `S_{u,a} = {ŷ ∈ C | BR(u, ŷ) = a}` (Definition 3, p. 4). -/
noncomputable def brRegion {d : ℕ} {A : Type*} [Fintype A] [LinearOrder A] [Nonempty A]
    (C : Set (Fin d → ℝ)) (u : A → (Fin d → ℝ) → ℝ) (a : A) : Set (Fin d → ℝ) :=
  {y | y ∈ C ∧ br u y = a}

/-- Subset conditional bias `β_{π_T}(S) = ‖∑_t 1[ŷ_t ∈ S](ŷ_t − y_t)‖_∞` (Definition 4, p. 5). -/
noncomputable def bias {d T : ℕ} (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) : ℝ :=
  ‖∑ t, (if (π t).1 ∈ S then (π t).1 - (π t).2 else 0)‖

/-- `L` bounds the `ℓ∞`-Lipschitz constant of every utility (p. 3): every affine
`f : C → [0,1]` is `L`-Lipschitz on `C` in the sup norm. -/
def IsLipBound {d : ℕ} (C : Set (Fin d → ℝ)) (L : ℝ) : Prop :=
  ∀ f : (Fin d → ℝ) → ℝ, IsAffineOn C f → (∀ y ∈ C, f y ∈ Set.Icc (0 : ℝ) 1) →
    ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ L * ‖x - y‖

/-- `Cε` is an `ℓ∞`-net of `C` with resolution `ε` (Definition 5, p. 5): a finite subset of `C`
such that every point of `C` is within sup-distance `ε` of a point of `Cε`. -/
def IsLinftyNet {d : ℕ} (C : Set (Fin d → ℝ)) (Cε : Finset (Fin d → ℝ)) (ε : ℝ) : Prop :=
  (↑Cε : Set (Fin d → ℝ)) ⊆ C ∧ ∀ y ∈ C, ∃ z ∈ Cε, ‖y - z‖ ≤ ε

/-- A closed halfspace `{x | ⟨a, x⟩ ≤ b}` of `ℝ^d`. -/
def halfspace {d : ℕ} (a : Fin d → ℝ) (b : ℝ) : Set (Fin d → ℝ) :=
  {x | ∑ i, a i * x i ≤ b}

end DownstreamSwap


