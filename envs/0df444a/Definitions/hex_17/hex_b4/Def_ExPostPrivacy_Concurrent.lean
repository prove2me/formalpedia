-- Prove2me | Definitions.hex_17.hex_b4.Def_ExPostPrivacy_Concurrent
-- name    : ExPostPrivacy_Concurrent
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T04:05:18.494385+00:00
-- url     : https://prove2.me/theorems/17b4a316-186f-5134-bb72-9a7a976d7211
-- title:
--   Concurrent transcripts and the optimal sequential privacy bound
-- statement:
--   Use a public sequence of addressed requests. A query to component $i$ passes it only its earlier request and answer pairs in order. For $k$ possibly unequal budgets define the optimal sequential failure allowance at a chosen total privacy parameter $E$ by the subset formula of Murtagh and Vadhan.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Definitions 2.6–2.7 and Theorem 1, p. 5. Murtagh and Vadhan, Theorem 1.5, https://arxiv.org/pdf/1507.03113#page=3

import Definitions.hex_de.hex_04.Def_PrivInfoHier_Main_Model
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP

namespace ExPostPrivacy
open MeasureTheory PrivInfoHier.Main Finset
noncomputable section

variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y] {k n : ℕ}

def addresses (h : Hist (Fin k × R) Y n × (Fin k × R)) : (Fin n → Fin k) × Fin k :=
  (fun j => (h.1 j).1.1, h.2.1)

def dispatch (P : Fin k → Process X R Y) (a : (Fin n → Fin k) × Fin k)
    (h : Hist (Fin k × R) Y n × (Fin k × R)) : Mechanism X Y :=
  let js := (List.finRange n).filter (fun j => a.1 j == a.2)
  (P a.2).rule js.length ((fun i => ((h.1 (js.get i)).1.2, (h.1 (js.get i)).2)), h.2.2)

def concurrent (P : Fin k → Process X R Y) : Process X (Fin k × R) Y where
  rule _ h := dispatch P (addresses h) h
  measurable_law m x := by
    let H := Hist (Fin k × R) Y m × (Fin k × R)
    have ha : Measurable (fun h : H => addresses h) := by
      unfold addresses
      exact (measurable_pi_lambda _ (fun j =>
        ((measurable_pi_apply j).comp measurable_fst).fst.fst)).prodMk measurable_snd.fst
    have hd : Measurable (fun p : ((Fin m → Fin k) × Fin k) × H =>
        (dispatch P p.1 p.2).law x) := by
      apply measurable_from_prod_countable_right
      intro a
      let js := (List.finRange m).filter (fun j => a.1 j == a.2)
      have hf : Measurable (fun h : H =>
          ((fun i : Fin js.length => ((h.1 (js.get i)).1.2, (h.1 (js.get i)).2)), h.2.2)) := by
        refine (measurable_pi_lambda _ (fun i => ?_)).prodMk measurable_snd.snd
        have hj : Measurable (fun h : H => h.1 (js.get i)) :=
          (measurable_pi_apply _).comp measurable_fst
        exact hj.fst.snd.prodMk hj.snd
      exact ((P a.2).measurable_law js.length x).comp hf
    exact hd.comp (ha.prodMk measurable_id)

def optimalDelta (ε δ : Fin k → ℝ) (E : ℝ) : ℝ :=
  let r := ∏ i, (1 - δ i)
  let Z := ∏ i, (1 + Real.exp (ε i))
  1 - r + r / Z * ∑ S ∈ (univ : Finset (Fin k)).powerset,
    max (Real.exp (∑ i ∈ S, ε i) - Real.exp (E + ∑ i ∈ Sᶜ, ε i)) 0

end
end ExPostPrivacy


