-- Prove2me | Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex
-- name    : DynApproxIdx_Main_RestrictedIndex
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T11:52:57.88765+00:00
-- url     : https://prove2.me/theorems/a45867af-4355-57bf-9f37-823a1b1eef85
-- title:
--   Fixed-scale dynamic approximate text indexing on a bounded sequence of operations
-- statement:
--   Fix an error budget $k\ge 1$ and a scale $s\ge 2^k$. An instance receives $k,s$ as its initial words. Its workload is a valid prefix of at most $4s$ operations, starting with insertions through operation $s$. After these insertions, the size parameter $n=\max(|T|,2^k)$ must stay between $s/2$ and $3s$. Prefixes ending before the $s$-th insertion are also permitted.
--
--   Write $L=\log_2 s$ and $F=c^kL^k/k!$. Preprocessing has budget $Ks$. The budget for a subsequent operation is $K(F+q)L^e$, where $q=0$ for an update. For a query, $q$ is the pattern length plus the reporting cost: zero for a one-occurrence query, the number of occurrences for all mismatches, and $3^k$ times that number for all edits. The space budget is $KsFL^e$ at every step.
--
--   For a fixed workload at a sufficient word width, the probability of exceeding any budget during the entire instance is at most $s^{-b}$. Every completed answer must be correct on every tape, the instance completes almost surely, and its space bound holds on every tape. The lifetime event and the last two resource guarantees record the properties of the construction used for rebuilding in §3.2 and Appendices A–B.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Definition 3.3 and §3.2, pp. 14–16 (PDF 16–18); §9, pp. 46–48; Appendices A–B, pp. 56–58.

import Mathlib
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

namespace DynApproxIdx.Main

/-- Definition 3.3, (R2)–(R3), including prefixes of the initial insertions. -/
def RestrictedSeq (k s : ℕ) (σ : List Op) : Prop :=
  ValidSeq σ ∧ 2 ^ k ≤ s ∧ σ.length ≤ 4 * s ∧
  (∀ i < min s σ.length, ∃ p x, σ[i]? = some (.ins p x)) ∧
  ∀ i, s ≤ i → i ≤ σ.length →
    let n := max (textAt σ i).length (2 ^ k)
    s ≤ 2 * n ∧ n ≤ 3 * s

/-- Query cost in addition to the index lookup term. -/
noncomputable def queryCharge (k : ℕ) (σ : List Op) (i : ℕ) : ℝ :=
  match σ[i]? with
  | some (.qry κ pat) =>
    (pat.length : ℝ) + match κ with
      | .oneH | .oneE => 0
      | .allH => ((OccH k pat (textAt σ i)).ncard : ℝ)
      | .allE => (3 : ℝ) ^ k * ((PMEdits.Main.Occ k pat (textAt σ i)).ncard : ℝ)
  | _ => 0

/-- A fixed-scale instance is initialized with the words k and s. The good event
covers the entire bounded lifetime, as in §3.2 and Appendix B. -/
def RestrictedIndex (c : ℝ) (e : ℕ) (b : ℝ) (R : DynBrooks.Program) (K : ℝ) (d : ℕ) : Prop :=
  0 < K ∧ ∀ k : ℕ, 1 ≤ k → ∀ s σ, RestrictedSeq k s σ →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
      let L := Real.logb 2 s
      let F := c ^ k * L ^ k / (Nat.factorial k : ℝ)
      let S := K * s * F * L ^ e
      let T : ℕ → ℝ := fun j => match j with
        | 0 => K * s
        | i + 1 => K * (F + queryCharge k σ i) * L ^ e
      let ops := σ.map Op.words
      (∀ ω : ℕ → BitVec w, ∀ i κ pat out, σ[i]? = some (.qry κ pat) →
        opOutput R ω [k, s] ops (i + 1) = some out → AnswerOK k pat (textAt σ i) out κ) ∧
      (∀ᵐ ω ∂(DynBrooks.coinMeasure w), ∀ j ≤ σ.length, opTime R ω [k, s] ops j ≠ ⊤) ∧
      (∀ (ω : ℕ → BitVec w) (j : ℕ), j ≤ σ.length → ∀ state,
        opStart R ω [k, s] ops j = some state → ∀ t : ℕ, (t : ℕ∞) ≤ DynBrooks.time R ω state →
        LeReal (usedCells (DynBrooks.run R ω state t)) S) ∧
      DynBrooks.coinMeasure w {ω | ¬ ∀ j ≤ σ.length, WithinBounds R ω [k, s] ops j (T j) S}
        ≤ ENNReal.ofReal ((s : ℝ) ^ (-b))

end DynApproxIdx.Main


