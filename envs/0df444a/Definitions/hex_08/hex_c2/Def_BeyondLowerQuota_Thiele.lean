-- Prove2me | Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
-- name    : BeyondLowerQuota_Thiele
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:06.143311+00:00
-- url     : https://prove2.me/theorems/08c29758-410d-599b-bcaa-f57b125b54f5
-- title:
--   Definitions 4–6 — weight functions, simple and composite Thiele rules (finite or infinite), PAV, SLAV, Adams-AV
-- statement:
--   **Definition 4.** A weight function is $w:\mathbb N_{>0}\to\mathbb R_{\ge0}$ with $w(s)\ge w(s+1)$. With $\mathrm{score}_w(A_i,W)=\sum_{s=1}^{|A_i\cap W|}w(s)$ and $\mathrm{score}_w(A,W)=\sum_{j\in N}\mathrm{score}_w(A_j,W)$, the simple Thiele rule is $F_w(A,k)=\arg\max_{W\in P_k(C)}\mathrm{score}_w(A,W)$ (all maximizers). For $w_1,w_2$, $(F_{w_2}\circ F_{w_1})(A,k)=\arg\max_{W\in F_{w_1}(A,k)}\mathrm{score}_{w_2}(A,W)$. For a sequence $\boldsymbol w=(w_1,w_2,\dots)$ of length $\ell\in\mathbb N_{>0}\cup\{\infty\}$ the $\ell$-composite Thiele rule is $F_{\boldsymbol w}(A,k)=\bigcap_{i=1}^{\ell}(F_{w_i}\circ\dots\circ F_{w_1})(A,k)$.
--
--   **PAV** is the simple Thiele rule with $w=(1,1/2,1/3,\dots)$; **SLAV** (Definition 5) the one with $w=(1,1/3,1/5,\dots)$; **Adams-AV** (Definition 6) the 2-composite rule with $w_1=(1,0,0,\dots)$ and $w_2=(1,1,1/2,1/3,\dots)$. Observation 24 uses the vector $(n\cdot k,1,1/2,1/3,\dots)$.
--
--   **Formalization Note** A weight function is a function `ℕ → ℝ` of which only the values at $s\ge1$ are used; the normalization $w(1)=1$ is not imposed. A sequence is `(len : ℕ∞, w : ℕ → ℕ → ℝ)` with $0<$ `len`; the paper's $w_j$ is `w (j-1)` and only the first `len` functions are used. Stage $0$ is $P_k(C)$ and stage $j+1$ maximizes $\mathrm{score}_{w_{j+1}}$ over stage $j$.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Definitions 4–6, printed pp. 5–6, PDF pp. 6–7; Observation 24, PDF p. 30

import Mathlib
import Definitions.hex_ee.hex_32.Def_BeyondLowerQuota_Election

/-!
# Weight functions, simple and composite Thiele rules, PAV, SLAV and Adams-AV
(arXiv:2606.19968v1, Definitions 4–6, printed pp. 5–6, PDF pp. 6–7; Observation 24, PDF p. 30)
-/

namespace BeyondLowerQuota

/-- **Definition 4** (PDF p. 6): a weight function `w : ℕ_{>0} → ℝ_{≥0}` with `w(s) ≥ w(s + 1)` for
every `s ∈ ℕ_{>0}`.

**Formalization Note** `w` is a function `ℕ → ℝ`; only its values at `s ≥ 1` are used (the value
at `0` is ignored by `weightScore`). The normalization `w(1) = 1` is optional in the paper and is
not imposed. -/
def IsWeightFunction (w : ℕ → ℝ) : Prop :=
  (∀ s : ℕ, 1 ≤ s → 0 ≤ w s) ∧ ∀ s : ℕ, 1 ≤ s → w (s + 1) ≤ w s

/-- `∑_{s=1}^{t} w(s)`, the score a voter with `t` approved committee members contributes. -/
def weightScore (w : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ Finset.Icc 1 t, w s

/-- A sequence `𝒘 = (w_1, w_2, …)` of weight functions of length `ℓ ∈ ℕ_{>0} ∪ {∞}`
(Definition 4, PDF p. 6). The `j`-th function of the paper is `w (j - 1)`; only the first `len`
functions matter. -/
def IsCompositeThieleSeq (len : ℕ∞) (w : ℕ → ℕ → ℝ) : Prop :=
  0 < len ∧ ∀ j : ℕ, (j : ℕ∞) < len → IsWeightFunction (w j)

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- `arg max_{W ∈ S} f(W)` as a set. -/
def argmaxOn (S : Set (Finset C)) (f : Finset C → ℝ) : Set (Finset C) :=
  {W | W ∈ S ∧ ∀ W' ∈ S, f W' ≤ f W}

namespace Election

variable (E : Election V C)

/-- `score_w(A, W) = ∑_{j ∈ N} ∑_{s=1}^{|A_j ∩ W|} w(s)` (Definition 4, PDF p. 6). -/
def thieleScore (w : ℕ → ℝ) (W : Finset C) : ℝ := ∑ i : V, weightScore w (E.sat W i)

/-- `P_k(C)`, the committees of size exactly `k`. -/
def sizeKCommittees : Set (Finset C) := {W | W.card = E.k}

/-- `(F_{w_j} ∘ ⋯ ∘ F_{w_1})(A, k)` (Definition 4, PDF p. 6): stage `0` is `P_k(C)` and stage
`j + 1` maximizes `score_{w_{j+1}}` (Lean: `w j`) over stage `j`. -/
def thieleStage (w : ℕ → ℕ → ℝ) : ℕ → Set (Finset C)
  | 0 => E.sizeKCommittees
  | j + 1 => argmaxOn (thieleStage w j) (E.thieleScore (w j))

/-- The **`ℓ`-composite Thiele rule** `F_𝒘(A, k) = ⋂_{i=1}^{ℓ} (F_{w_i} ∘ ⋯ ∘ F_{w_1})(A, k)` for a
sequence of length `ℓ = len ∈ ℕ_{>0} ∪ {∞}` (Definition 4, PDF p. 6). For finite `ℓ` it equals the
last stage; for `ℓ = ∞` it is the intersection of all finite stages. -/
def compositeThiele (len : ℕ∞) (w : ℕ → ℕ → ℝ) : Set (Finset C) :=
  {W | ∀ j : ℕ, (j : ℕ∞) < len → W ∈ E.thieleStage w (j + 1)}

/-- The **simple (1-composite) Thiele rule** `F_w(A, k) = arg max_{W ∈ P_k(C)} score_w(A, W)`
(Definition 4, PDF p. 6). -/
def thieleRule (w : ℕ → ℝ) : Set (Finset C) := E.compositeThiele 1 (fun _ => w)

end Election

/-- Chamberlin–Courant weights `(1, 0, 0, …)` (PDF p. 7). -/
noncomputable def ccWeight (s : ℕ) : ℝ := if s ≤ 1 then 1 else 0

/-- The second Adams-AV vector `w₂ = (1, 1, 1/2, 1/3, …)`, i.e. `w₂(1) = 1` and
`w₂(s) = 1/(s − 1)` for `s ≥ 2` (Definition 6, PDF p. 7). -/
noncomputable def adamsSecondWeight (s : ℕ) : ℝ := if s ≤ 1 then 1 else 1 / ((s : ℝ) - 1)

/-- PAV weights `w(s) = 1/s`, i.e. `(1, 1/2, 1/3, …)` (PDF p. 7). -/
noncomputable def pavWeight (s : ℕ) : ℝ := 1 / (s : ℝ)

/-- Sainte-Laguë-AV weights `w(s) = 1/(2s − 1)`, i.e. `(1, 1/3, 1/5, …)` (Definition 5, PDF p. 7). -/
noncomputable def slavWeight (s : ℕ) : ℝ := 1 / (2 * (s : ℝ) - 1)

/-- The sequence `(w₁, w₂) = ((1, 0, 0, …), (1, 1, 1/2, 1/3, …))` of Adams-AV (Definition 6,
PDF p. 7), as a sequence indexed from `0`; it is used with length `2`. -/
noncomputable def adamsAVSeq (j : ℕ) : ℕ → ℝ := if j = 0 then ccWeight else adamsSecondWeight

/-- The vector `w = (n·k, 1, 1/2, 1/3, …)` of Observation 24 (PDF p. 30). -/
noncomputable def obs24Weight (n k : ℕ) (s : ℕ) : ℝ :=
  if s ≤ 1 then (n : ℝ) * (k : ℝ) else 1 / ((s : ℝ) - 1)

namespace Election

variable (E : Election V C)

/-- **Adams-AV** (Definition 6, PDF p. 7): the 2-composite Thiele rule given by
`w₁ = (1, 0, 0, …)` and `w₂ = (1, 1, 1/2, 1/3, …)`. -/
noncomputable def adamsAV : Set (Finset C) := E.compositeThiele 2 adamsAVSeq

/-- **Sainte-Laguë-AV (SLAV)** (Definition 5, PDF p. 7): the simple Thiele rule with
`w = (1, 1/3, 1/5, …)`. -/
noncomputable def slav : Set (Finset C) := E.thieleRule slavWeight

/-- **Proportional AV (PAV)** (PDF p. 7): the simple Thiele rule with `w = (1, 1/2, 1/3, …)`. -/
noncomputable def pav : Set (Finset C) := E.thieleRule pavWeight

end Election

/-- The composite Thiele rule of `(len, w)` as a rule on all instances. -/
def compositeThieleRule (len : ℕ∞) (w : ℕ → ℕ → ℝ) : RuleMap :=
  ⟨fun _ _ _ _ _ _ E => E.compositeThiele len w⟩

/-- Adams-AV as a rule on all instances. -/
noncomputable def adamsAVRule : RuleMap := ⟨fun _ _ _ _ _ _ E => E.adamsAV⟩

/-- SLAV as a rule on all instances. -/
noncomputable def slavRule : RuleMap := ⟨fun _ _ _ _ _ _ E => E.slav⟩

end BeyondLowerQuota


