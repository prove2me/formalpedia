-- Prove2me | Definitions.hex_a3.hex_46.Def_DynApproxIdx_Main_PhaseReplay
-- name    : DynApproxIdx_Main_PhaseReplay
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T12:06:02.889189+00:00
-- url     : https://prove2.me/theorems/a3466178-f3f8-5448-b3d3-fabf5918070c
-- title:
--   Two-phase replay histories, simulated random tapes, and restricted lifetime budgets
-- statement:
--   For a fixed stream of text operations, let $N_i=\max(|T_i|,2^k)$ after the first $i$ operations, and let $q(s)=\lceil s/8\rceil$. A replay history starts at a boundary $u$ with scale $s=N_u$ and can continue into a second phase starting at $v\in[u,u+q(s)]$. Its history has at most $2s+q(s)+q(N_v)$ operations and begins with insertions through operation $s$ or the end of the history. Once those insertions have completed, its size either equals $s$ during padding, or agrees with an external prefix size between $u$ and $v+q(N_v)$.
--
--   A replay instance also records a word width sufficient for its history, the external prefix at which it is active, and a map from the external random tape to the simulated tape. The map preserves the uniform product law at the simulated width. The deterministic lifetime budget is the time and space predicate of the fixed-scale contract evaluated along this history.
--
--   These objects describe what must be shown about a simulated index before its restricted guarantees can be used in the live or background role.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Definition 3.3 and §3.2, pp. 14–16; Appendix A, pp. 56–57 (PDF 58–59), especially Rebuilding, Scheduling, and Length and history.

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex

namespace DynApproxIdx.Main

/-- Size after i operations; the operation numbered i+1 sees this text. -/
def prefixSize (k : ℕ) (σ : List Op) (i : ℕ) : ℕ :=
  max (textAt σ i).length (2 ^ k)

/-- Length of the phase that starts at size s (Appendix A). -/
def phaseLength (s : ℕ) : ℕ := (s + 7) / 8

/-- Combinatorial data about one restricted history, before converting the phase
length estimates into the numerical bounds of Definition 3.3. The second boundary
may coincide with the first for an instance used within just one phase. -/
structure PhaseHistory (k : ℕ) (σ : List Op) (start pivot : ℕ) (τ : List Op) : Prop where
  ordered : start ≤ pivot
  nextPhase : pivot ≤ start + phaseLength (prefixSize k σ start)
  valid : ValidSeq τ
  count : τ.length ≤ 2 * prefixSize k σ start + phaseLength (prefixSize k σ start) +
    phaseLength (prefixSize k σ pivot)
  inserts : ∀ i < min (prefixSize k σ start) τ.length, ∃ p x, τ[i]? = some (.ins p x)
  sizes : ∀ i, prefixSize k σ start ≤ i → i ≤ τ.length →
    prefixSize k τ i = prefixSize k σ start ∨
      ∃ r, start ≤ r ∧ r ≤ pivot + phaseLength (prefixSize k σ pivot) ∧
        prefixSize k τ i = prefixSize k σ r

/-- A fixed restricted workload and its simulated coin tape. The workload and its
phase boundaries are fixed independently of the external tape. -/
structure PhaseReplay (k : ℕ) (σ : List Op) (d w i : ℕ) where
  start : ℕ
  pivot : ℕ
  history : List Op
  schedule : PhaseHistory k σ start pivot history
  activeFrom : start ≤ i
  activeUntil : i ≤ pivot + phaseLength (prefixSize k σ pivot)
  bits : ℕ
  width : d * Nat.clog 2 (prefixSize k σ start + maxLen k history + maxWord history + 3) ≤ bits
  tape : (ℕ → BitVec w) → (ℕ → BitVec bits)
  law : MeasureTheory.MeasurePreserving tape (DynBrooks.coinMeasure w) (DynBrooks.coinMeasure bits)

/-- The deterministic lifetime budget appearing in RestrictedIndex. -/
def phaseWithin (c : ℝ) (e : ℕ) (K : ℝ) (R : DynBrooks.Program) (k s : ℕ)
    (τ : List Op) {v : ℕ} (η : ℕ → BitVec v) : Prop :=
  let L := Real.logb 2 s
  let F := c ^ k * L ^ k / (Nat.factorial k : ℝ)
  let T : ℕ → ℝ := fun j => match j with
    | 0 => K * s
    | p + 1 => K * (F + queryCharge k τ p) * L ^ e
  ∀ j ≤ τ.length, WithinBounds R η [k, s] (τ.map Op.words) j (T j) (K * s * F * L ^ e)

end DynApproxIdx.Main


