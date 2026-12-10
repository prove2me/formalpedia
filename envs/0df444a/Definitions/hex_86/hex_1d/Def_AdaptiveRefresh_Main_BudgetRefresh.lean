-- Prove2me | Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
-- name    : AdaptiveRefresh_Main_BudgetRefresh
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-10T00:48:47.137507+00:00
-- url     : https://prove2.me/theorems/861d364f-862c-5385-9f68-617bd3991b78
-- title:
--   Confidence-parameterized refresh process for Theorem 4.1
-- statement:
--   The reference process uses the declared capacity and sampling multiplier. Its good event requires termination, prefix refresh counts, and a predicate on completed outputs in the sampled branch. Empty inputs and sampling probability one use exact storage.
-- source:
--   Probst Gutenberg, Yeh, and Zöcklein, Adaptive Sparsifier Revisited, Theorem 4.1 and Section 4. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw

open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main

noncomputable def budgetSamplingRate (K m : ℕ) (η Δ : ℝ) : ℝ :=
  min 1 (10 ^ 4 * (K : ℝ) * Δ⁻¹ * η⁻¹ ^ 2 * (1 + ((max 2 m).log2 : ℝ)) ^ 2)

noncomputable def budgetRefreshStep (K m n : ℕ) (G₀ : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (s : RefreshState n) : RefreshState n := by
  classical
  let Δ := initialMaxDegree n G₀
  let p := budgetSamplingRate K m η Δ
  let x := ω i
  exact if s.stopped then s else match s.pending with
  | e :: es =>
    let H := if x < p then s.H ++ [{e with weight := p⁻¹}] else s.H
    {s with transient := s.transient ++ [e], H := H, pending := es, variance := fun v => s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0, history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}
  | [] =>
    match counterChoice Δ exact s with
    | some u => contract u true exact x s
    | none => match degreeChoice η Δ s with
      | some u => contract u false exact x s
      | none =>
        if t ≤ s.deletions then {s with stopped := true} else
          let hist : History :=
            (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]), s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)
          match S hist with
          | (1 :: id :: [], []) =>
            match s.live.find? (fun e => e.id = id) with
            | none => {s with stopped := true}
            | some e =>
              if hu : e.u < n then
                let s' := {s with live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1, history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}
                contract ⟨e.u, hu⟩ false exact x s'
              else {s with stopped := true}
          | _ => {s with stopped := true}

noncomputable def budgetRefreshRun (K m n : ℕ) (G₀ : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) : ℕ → RefreshState n
  | 0 => {live := G₀, pending := G₀, stopped := G₀.isEmpty}
  | i + 1 => budgetRefreshStep K m n G₀ η t exact S ω i (budgetRefreshRun K m n G₀ η t exact S ω i)


def budgetReferenceGood (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (Q : Graph → Graph → Prop) : Set (ℕ → ℝ) :=
  {ω | G.isEmpty = true ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1 ∨ (by
       let run := budgetRefreshRun K m n G η T false S ω
       exact (run (8 * (G.length + 1)^2)).stopped = true ∧
       ∀ i, (run i).refreshes ≤ 2 * (run i).deletions + 3 ∧
         (Completed η (initialMaxDegree n G) false (run i) → Q (run i).live (run i).H))}

noncomputable def budgetFailureHalf (m : ℕ) (c : ℝ) : ℝ :=
  Real.rpow (max 2 m : ℕ) (-c) / 2

end AdaptiveRefresh.Main


