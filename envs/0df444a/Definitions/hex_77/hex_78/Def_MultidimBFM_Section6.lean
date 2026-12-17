-- Prove2me | Definitions.hex_77.hex_78.Def_MultidimBFM_Section6
-- name    : MultidimBFM_Section6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:00.859231+00:00
-- url     : https://prove2.me/theorems/777867fb-d04e-5f0a-b768-18ff4854e89d
-- title:
--   Mechanism Submod-UniBF
-- statement:
--   Mechanism Submod-UniBF with parameter $\lambda$ (p. 32, PDF 33), on the split $\omega$: $V_1=\mathrm{LP}^*_1$, $\kappa=\lambda V_1/B$. Starting from $T=\emptyset$, players $i\in N_2$ are considered in index order: if $v(T\cup G_i)\le\lambda V_1$, compute $\mathrm{demd}_i\in\arg\max_{S\subseteq G_i}(v(S\mid T)-\kappa c_i(S))$ with $v(S\mid T)=v(S\cup T)-v(T)$, set $T_i=T$, $T\leftarrow T\cup\mathrm{demd}_i$; otherwise exit the loop. Output $T$; pay $\frac{B}{\lambda V_1}v(\mathrm{demd}_i\mid T_i)$ to each $i\in N_2$ with $T\cap G_i\ne\emptyset$, $0$ to the others.
--
--   **Formalization Note** "Some fixed order" is the index order (any fixed order after relabelling players). The demand answer is a selection rule (ties open). Boundary repair: when $V_1=0$ ($\kappa=0$, payment $B/(\lambda V_1)$ undefined) the mechanism outputs $\emptyset$ and pays nothing.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §6, Mechanism Submod-UniBF, p. 32, PDF 33

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-!
# Mechanism Submod-UniBF

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3, §6, Mechanism Submod-UniBF (p. 32, PDF 33).

**Formalization Note.**
* Step 1: uniformly random split, `V₁ = LP*₁ = LP*(U₁)`, `κ = λV₁/B`.
* Step 2 processes the players of `N₂` in the fixed order `0 < 1 < … < k − 1` (any fixed order is
  this one after relabelling the players). The state is the current set `T`, whether the loop is
  still running, and for each processed player `i` the pair `(demd_i, T_i)`. Player `i ∈ N₂` is
  processed if the loop is running and `v(T ∪ G_i) ≤ λV₁`; then
  `demd_i ∈ argmax_{S ⊆ G_i} (v(S | T) − κ c_i(S))` with `v(S | T) = v(S ∪ T) − v(T)` (a selection
  rule, ties open), `T_i = T`, `T ← T ∪ demd_i`. Otherwise the loop exits.
* Step 3: output `T`; pay `(B/(λV₁)) v(demd_i | T_i)` to each `i ∈ N₂` with `T ∩ G_i ≠ ∅`, `0`
  to the others.
* **Boundary repair:** when `V₁ = 0`, `κ = 0` and the payment `B/(λV₁)` is undefined; the
  mechanism then outputs `∅` and pays nothing.
-/

open Finset

/-- The state of the loop in step 2. -/
structure SubmodState (n k : ℕ) where
  T : Finset (Fin n)
  active : Bool
  record : Fin k → Option (Finset (Fin n) × Finset (Fin n))

/-- `V₁ = LP*₁`. -/
noncomputable def submodV1 {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (ω : Split k) : ℝ :=
  lpStar owner v B c (U1 owner ω)

/-- Specification of the demand answer: whenever `V₁ > 0`, `dsel ω i T c ⊆ G_i` maximizes
`v(S ∪ T) − v(T) − (λV₁/B) c_i(S)` over `S ⊆ G_i`. -/
def IsSubmodDSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B lam : ℝ)
    (dsel : Split k → Fin k → Finset (Fin n) → Profile n k → Finset (Fin n)) : Prop :=
  ∀ ω i T c, InClass C c → 0 < submodV1 owner v B c ω →
    dsel ω i T c ⊆ G owner i ∧
    ∀ S, S ⊆ G owner i →
      v (S ∪ T) - v T - lam * submodV1 owner v B c ω / B * c i S ≤
        v (dsel ω i T c ∪ T) - v T - lam * submodV1 owner v B c ω / B * c i (dsel ω i T c)

/-- One iteration of step 2 for player `i`. -/
noncomputable def submodStep {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B lam : ℝ)
    (dsel : Split k → Fin k → Finset (Fin n) → Profile n k → Finset (Fin n))
    (ω : Split k) (c : Profile n k) (st : SubmodState n k) (i : Fin k) : SubmodState n k :=
  if ω i = true ∧ st.active = true then
    if v (st.T ∪ G owner i) ≤ lam * submodV1 owner v B c ω then
      ⟨st.T ∪ dsel ω i st.T c, true, Function.update st.record i (some (dsel ω i st.T c, st.T))⟩
    else ⟨st.T, false, st.record⟩
  else st

/-- The state after step 2. -/
noncomputable def submodRun {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B lam : ℝ)
    (dsel : Split k → Fin k → Finset (Fin n) → Profile n k → Finset (Fin n))
    (ω : Split k) (c : Profile n k) : SubmodState n k :=
  (List.finRange k).foldl (submodStep owner v B lam dsel ω c) ⟨∅, true, fun _ => none⟩

/-- Mechanism Submod-UniBF on the split `ω` (allocation and payments). -/
noncomputable def submodMech {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B lam : ℝ)
    (dsel : Split k → Fin k → Finset (Fin n) → Profile n k → Finset (Fin n)) (ω : Split k) :
    DetMech n k :=
  ⟨fun c => if 0 < submodV1 owner v B c ω then (submodRun owner v B lam dsel ω c).T else ∅,
   fun c i => by
    classical
    exact if 0 < submodV1 owner v B c ω ∧ ω i = true ∧
        (submodRun owner v B lam dsel ω c).T ∩ G owner i ≠ ∅ then
      match (submodRun owner v B lam dsel ω c).record i with
      | some (D, Ti) => B / (lam * submodV1 owner v B c ω) * (v (D ∪ Ti) - v Ti)
      | none => 0
    else 0⟩

end MultidimBFM


