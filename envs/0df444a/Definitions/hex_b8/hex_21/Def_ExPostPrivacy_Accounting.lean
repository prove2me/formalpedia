-- Prove2me | Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting
-- name    : ExPostPrivacy_Accounting
-- status  : Definition
-- author  : @madhavs
-- created : 2026-12-12T04:02:36.640137+00:00
-- url     : https://prove2.me/theorems/b8211777-424a-59da-8459-af689f8740e0
-- title:
--   History-dependent budgets and stopped interaction laws
-- statement:
--   Use the published request process and Rényi divergence to model good conditional laws, exception weights, reservations, actual costs and two filtering rules. Encode the full stopped Brownian report measurably in the answer space.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Definitions 2.4, 3.1 and 5.1, §§5–6

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement
import Definitions.hex_de.hex_04.Def_PrivInfoHier_Main_Model
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy

namespace ExPostPrivacy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

open PrivInfoHier.Main ZCDPtoGDP.Sharp

variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

def PairZ (P Q : Measure Y) (ρ : ℝ) : Prop :=
  ∀ a : ℝ, 1 < a → renyiDiv a P Q ≤ ((ρ*a : ℝ) : EReal) ∧
    renyiDiv a Q P ≤ ((ρ*a : ℝ) : EReal)

def Good (P Q U V : Measure Y) (ρ δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ ENNReal.ofReal (1-δ) • U ≤ P ∧ ENNReal.ofReal (1-δ) • V ≤ Q ∧
    PairZ U V ρ

def Approx (P Q : Measure Y) (ρ δ : ℝ) : Prop :=
  ∃ U V : Measure Y, IsProbabilityMeasure U ∧ IsProbabilityMeasure V ∧ Good P Q U V ρ δ

structure Rate (R Y : Type) [MeasurableSpace R] [MeasurableSpace Y] where
  val : (n : ℕ) → Hist R Y n × R → ℝ
  meas : ∀ n, Measurable (val n)
  pos : ∀ n h, 0 ≤ val n h

structure Charge (R Y : Type) [MeasurableSpace R] [MeasurableSpace Y] where
  val : (n : ℕ) → Hist R Y n × R → Y → ℝ
  meas : ∀ n, Measurable (Function.uncurry (val n))
  pos : ∀ n h y, 0 ≤ val n h y

def context (n : ℕ) (w : Path R Y) : Hist R Y n × R := (fun i => w i.val, (w n).1)

def paid (c : Charge R Y) (n : ℕ) (w : Path R Y) :=
  ∑ i ∈ range n, c.val i (context i w) (w i).2

def quote (r : Rate R Y) (n : ℕ) (w : Path R Y) :=
  ∑ i ∈ range (n+1), r.val i (context i w)

abbrev Gate (R Y : Type) := ℕ → Path R Y → Prop

def allowed (g : Gate R Y) (n : ℕ) (w : Path R Y) : Prop := ∀ i ≤ n, g i w

open Classical in
def mask (g : Gate R Y) (w : Path R Y) (n : ℕ) : (R × Y) ⊕ Unit :=
  if allowed g n w then Sum.inl (w n) else Sum.inr ()

def output (P : Process X R Y) (A : RequestStrategy R Y) (g : Gate R Y) (x : X) :=
  (interLaw P A x).map (mask g)

def shared (c : Charge R Y) (u d : Rate R Y) (ρ δ : ℝ) : Gate R Y :=
  fun n w => paid c n w < ρ ∧ paid c n w + u.val n (context n w) ≤ ρ ∧ quote d n w ≤ δ

def BNR (P Q : Measure Y) (c : Y → ℝ) (u : ℝ) : Prop :=
  ∃ (m : ℕ) (t : Schedule) (μ : Measure (Trace m)) (s : Stop m) (k : ℕ)
    (a b : Vec m) (f : Report m → Y) (j : Y → Report m),
    BrownianPath t μ ∧ (∀ w, s.index w ≤ k) ∧ u = 1/(2*t.t k) ∧ square (a-b) ≤ 1 ∧
    Measurable f ∧ Measurable j ∧ Function.LeftInverse j f ∧
    P = (s.law μ a).map f ∧ Q = (s.law μ b).map f ∧
    ∀ w, c (f (s.observe w)) = 1/(2*t.t (s.index w))

def Joint (P : Process X R Y) (x x' : X) (c : Charge R Y) (u d : Rate R Y)
    (ρ δ : ℝ) : Prop :=
  ∃ H : Process X R Y, ∀ n w, allowed (shared c u d ρ δ) n w →
    let h := context n w
    let M := (P.rule n h).law
    let L := (H.rule n h).law
    (Good (M x) (M x') (L x) (L x') (u.val n h) (d.val n h) ∧
      ∀ y, c.val n h y = u.val n h) ∨
    (d.val n h = 0 ∧ L x = M x ∧ L x' = M x' ∧
      BNR (M x) (M x') (c.val n h) (u.val n h))

def convert (ρ β : ℝ) := ρ + 2 * Real.sqrt (ρ * Real.log (1/β))

def separate (c : Charge R Y) (r d b : Rate R Y) (ε δ E D β : ℝ) : Gate R Y :=
  fun n w => convert (quote r n w) β ≤ ε ∧ quote d n w ≤ δ ∧ paid c n w < E ∧ quote b n w ≤ D

def EitherKind (P : Process X R Y) (x x' : X) (c : Charge R Y) (r d b : Rate R Y)
    (E : ℝ) (g : Gate R Y) : Prop :=
  ∃ H : Process X R Y, ∀ n w, allowed g n w →
    let h := context n w
    let M := (P.rule n h).law
    let L := (H.rule n h).law
    (Good (M x) (M x') (L x) (L x') (r.val n h) (d.val n h) ∧
      b.val n h = 0 ∧ ∀ y, c.val n h y = 0) ∨
    (r.val n h = 0 ∧ d.val n h = 0 ∧ L x = M x ∧ L x' = M x' ∧
      Certified (fun i j => (i = x ∧ j = x') ∨ (i = x' ∧ j = x)) M (c.val n h) (b.val n h) ∧
      ∀ y, paid c n w + c.val n h y ≤ E)

def crossing (P : Process X R Y) (A : RequestStrategy R Y) (x x' : X)
    (c : Charge R Y) (γ β : ℝ) : Set (Path R Y) :=
  {w | ∃ n : ℕ,
    let a := paid c (n+1) w
    let M := prefixLaw (interLaw P A) n
    (M x').rnDeriv (M x) (clip n w) ≤ ENNReal.ofReal (Real.exp (-(a + mix (2*a) γ β)))}

end
end ExPostPrivacy


