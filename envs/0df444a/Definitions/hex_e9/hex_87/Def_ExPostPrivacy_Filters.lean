-- Prove2me | Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters
-- name    : ExPostPrivacy_Filters
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T04:03:02.208642+00:00
-- url     : https://prove2.me/theorems/e9874513-a420-561b-bead-ee4c0e00f7af
-- title:
--   Finite bills and the Rogers stopping rules
-- statement:
--   Define the first $m$ request and answer pairs, their realized bill, the concentrated filter, and the Brownian and mixed exhaustion tests. In the mixed test, Equation (4) requires every admitted conditional choice to fit the remaining budget.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 2, Lemmas 5.1 and 6.2, Equations (3)–(5) and Theorem 6

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

open PrivInfoHier.Main
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

def front (P : Process X R Y) (A : RequestStrategy R Y) (m : ℕ) (x : X) :=
  (interLaw P A x).map (fun w (i : Fin m) => w i.val)

def bill (c : Charge R Y) (m : ℕ) (h : Hist R Y m) :=
  ∑ i : Fin m, c.val i.val
    ((fun j => h (j.castLT (lt_trans j.isLt i.isLt))), (h i).1) (h i).2

def zGate (r d : Rate R Y) (ε δ β : ℝ) : Gate R Y :=
  fun n w => convert (quote r n w) β ≤ ε ∧ quote d n w ≤ δ

def brownGate (c : Charge R Y) (ρ : ℝ) : Gate R Y :=
  fun n w => paid c n w ≠ ρ

def mixedGate (c : Charge R Y) (d : Rate R Y) (ρ δ : ℝ) : Gate R Y :=
  fun n w => brownGate c ρ n w ∧ quote d n w ≤ δ

def Fits (P : Process X R Y) (x x' : X) (c : Charge R Y) (r d : Rate R Y)
    (ρ δ : ℝ) : Prop :=
  ∃ H : Process X R Y, ∀ n w, allowed (mixedGate c d ρ δ) n w →
    let h := context n w
    let M := (P.rule n h).law
    let L := (H.rule n h).law
    (Good (M x) (M x') (L x) (L x') (r.val n h) (d.val n h) ∧
      (∀ y, c.val n h y = r.val n h) ∧ paid c n w + r.val n h ≤ ρ) ∨
    (r.val n h = 0 ∧ d.val n h = 0 ∧
      ∃ u, BNR (M x) (M x') (c.val n h) u ∧ paid c n w + u ≤ ρ)

end
end ExPostPrivacy


