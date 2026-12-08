-- Prove2me | Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol
-- name    : FermiLindbladLearn_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:28.263381+00:00
-- url     : https://prove2.me/theorems/f42a6213-40b0-551e-aaa7-1d1a64d2021a
-- title:
--   Even block settings, Born law, access models (pair-block, idle-ancilla, separate-query) and nonadaptive protocols
-- statement:
--   The experiment model of Assumptions 5.1 and 5.4. A sample on $M$ modes is a setting: a preassigned time, a product over disjoint blocks of even eigenstate preparations $(1\pm\Gamma_A)$ (maximally mixed elsewhere) and the measurement of commuting even monomials on disjoint blocks; the outcome law is the Born rule under the actual channel. Access predicates: pair-block access (two-mode even preparations and axis measurements, singleton parities), the idle-ancilla access of Appendix D ($m$ ancillary modes after the system, vertical input pairs, two-mode measurements), and the separate-query access of Remark 7.5 (one idle marker, one even monomial prepared and one measured on $S\cup\{x_{\mathrm{mark}}\}$, $|S|\le k$). A nonadaptive protocol is a fixed list of $N$ samples with settings drawn independently and uniformly from finite seed sets, followed by a classical output map; the module defines its success probability, time window, total evolution time, number of distinct times, support region and readout count, and expectations and i.i.d. probabilities of single-sample statistics.
--
--   **Formalization Note** The protocol is chosen before the unknown generator and depends only on the supplied inputs; evolution under $e^{t\mathcal L}$ on all $M$ modes (with $\mathcal L$ the fermionic extension when idle modes are present) is the only access to the generator.
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Assumption 5.1, p. 13; eq. (39), p. 13; Assumption 5.4, p. 14; Propositions 5.5, 6.3, pp. 15, 20; Appendix D, pp. 42–43; Remark 7.5, p. 29; Proposition F.1, p. 46

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Even block experiments, access models and nonadaptive learning protocols

Möbus, Stilck França, Rouzé, arXiv:2610.00448v1: Assumption 5.1 (experimental access and sample
accounting, p. 13), eq. (39), Assumption 5.4 (statistical observation model, p. 14), the pair-block
operations of Proposition 5.5 / 6.3 (pp. 15, 20), the idle-ancilla pair operations of Appendix D
(pp. 42–43), and the separate-query access of Remark 7.5 / Proposition F.1 (pp. 29, 46).

A single sample (one channel use on a freshly prepared full system of `M` modes) is described by
a `Setting`: a preassigned evolution time, an input state that is a product over disjoint blocks
of even eigenstate preparations `(1 + σ Γ_A)` (normalized; maximally mixed on every other mode),
and the measurement of commuting even monomials `Γ_B` on disjoint blocks (outcomes `±1`; unmeasured
blocks record the canonical outcome). The Born law of the outcome (Assumption 5.4) is computed
from the actual channel `e^{tL}`. A protocol is a fixed finite list of samples whose settings are
drawn independently and uniformly from finite seed sets (nonadaptive, settings independent of the
unknown generator), followed by a classical output map of all records.
-/

noncomputable section

namespace FermiLindbladLearn

open LindbladTolerant.Testing

variable {M : ℕ}

/-- The sign `(−1)^σ`: `false ↦ +1`, `true ↦ −1`. -/
def bsign (σ : Bool) : ℂ := if σ then -1 else 1

/-- One sample's preparation-and-measurement setting on `M` modes. `prep` lists the prepared
blocks `(b, A, σ)` (eigenstate `(1 + (−1)^σ Γ_A)` of the even monomial `Γ_A`, `A ⊆ ℳ(b)`), `meas`
lists the measured blocks `(b, B)` (measurement of `Γ_B`). -/
structure Setting (M : ℕ) where
  /-- the preassigned evolution time -/
  time : ℝ
  /-- prepared blocks `(b, A, σ)` -/
  prep : Finset (Finset (Fin M) × Lab M × Bool)
  /-- measured blocks `(b, B)` -/
  meas : Finset (Finset (Fin M) × Lab M)

/-- Outcomes: one bit per block (`false = +1`, `true = −1`); blocks that are not measured carry
`false`. -/
abbrev Outcome (M : ℕ) : Type := Finset (Fin M) → Bool

/-- The input state `2^{−M} ∏_{(b,A,σ)} (1 + (−1)^σ Γ_A)` (a product of commuting even operators on
disjoint blocks, maximally mixed elsewhere). -/
def prepState (s : Setting M) : MOp M :=
  ((2 : ℂ) ^ M)⁻¹ • (s.prep.toList.map (fun x => 1 + bsign x.2.2 • Gam M x.2.1)).prod

/-- The POVM element `∏_{(b,B)} (1 + y_b Γ_B)/2` of the outcome `y`. -/
def povmElt (s : Setting M) (y : Outcome M) : MOp M :=
  (s.meas.toList.map (fun x => (1 / 2 : ℂ) • (1 + bsign (y x.1) • Gam M x.2))).prod

/-- The Born probability of outcome `y` for setting `s` under the channel `Φ`
(Assumption 5.4); outcomes that are not canonical on unmeasured blocks have probability `0`. -/
def bornProb (Φ : SOp M) (s : Setting M) (y : Outcome M) : ℝ :=
  if ∀ b, y b = true → b ∈ s.meas.image Prod.fst then
    (povmElt s y * app Φ (prepState s)).trace.re
  else 0

/-- `Γ_A` is an even block operation on the block `b`: `A ⊆ ℳ(b)`, `A ≠ ∅`, `π(A) = 0`. -/
def EvenOn (b : Finset (Fin M)) (A : Lab M) : Prop := A ⊆ Mset b ∧ A ≠ ∅ ∧ par A = 0

/-- Prepared blocks are pairwise disjoint, and so are measured blocks, and every operation is an
even block operation. -/
def WellFormed (s : Setting M) : Prop :=
  (∀ x ∈ s.prep, EvenOn x.1 x.2.1) ∧ (∀ x ∈ s.meas, EvenOn x.1 x.2) ∧
  (∀ x ∈ s.prep, ∀ y ∈ s.prep, x ≠ y → Disjoint x.1 y.1) ∧
  (∀ x ∈ s.meas, ∀ y ∈ s.meas, x ≠ y → Disjoint x.1 y.1)

/-- Pair-block access (Propositions 5.5 and 6.3): two-mode even preparations `(1 + S R)/4` and
even-axis measurements on pairs of modes, and singleton parity eigenstates `(1 + σ Z_j)/2` and
parity measurements on single modes. -/
def PairBlockSetting (s : Setting M) : Prop :=
  WellFormed s ∧ (∀ x ∈ s.prep, 1 ≤ x.1.card ∧ x.1.card ≤ 2) ∧
    ∀ x ∈ s.meas, 1 ≤ x.1.card ∧ x.1.card ≤ 2

/-- Every prepared and every measured block of the setting lies inside some member of the family
`Ws`: the geometric protocols run their pair-block frames only on the extended blocks
`W(S) = S ∪ X₁(S) ∪ X₂(S) ∪ X₃(S)` of the marker assignment (Proposition 6.3, Assumptions 6.1 and
C.1), which is what makes them "local" (Assumption 5.1: "the geometric protocol uses
bounded-diameter blocks"). -/
def BlocksWithin (Ws : Set (Finset (Fin M))) (s : Setting M) : Prop :=
  (∀ x ∈ s.prep, ∃ W ∈ Ws, x.1 ⊆ W) ∧ ∀ x ∈ s.meas, ∃ W ∈ Ws, x.1 ⊆ W

/-- Idle-ancilla pair access of Appendix D on `m` system modes followed by `m` idle ancillary
modes: input pairs are the vertical pairs `{j_sys, j_aux}`; measured blocks are pairs of modes. -/
def AncSetting (m : ℕ) (s : Setting (m + m)) : Prop :=
  WellFormed s ∧
  (∀ x ∈ s.prep, ∃ j : Fin m, x.1 = {Fin.castAdd m j, Fin.natAdd m j}) ∧
  ∀ x ∈ s.meas, x.1.card = 2

/-- Separate-query access of Remark 7.5 (one idle external marker after the `m` system modes, the
local Gaussian access of Proposition F.1): at most one prepared and one measured even monomial,
both supported on `S ∪ {x_mark}` for a set `S` of at most `k` system modes. -/
def SepSetting (m k : ℕ) (s : Setting (m + 1)) : Prop :=
  WellFormed s ∧ s.prep.card ≤ 1 ∧ s.meas.card ≤ 1 ∧
  ∃ S : Finset (Fin m), S.card ≤ k ∧
    (∀ x ∈ s.prep, x.1 ⊆ S.map Fin.castSuccEmb ∪ {Fin.last m}) ∧
    ∀ x ∈ s.meas, x.1 ⊆ S.map Fin.castSuccEmb ∪ {Fin.last m}

/-! ## Nonadaptive protocols -/

/-- A nonadaptive protocol with outputs in `Out`: `N` samples; sample `i` draws its seed uniformly
from `Fin (nSeed i)` (independently of all other samples) and runs the setting `setting i seed`;
`output` maps the records (seed and outcome of every sample) to the estimate. The protocol is
fixed before the unknown generator and depends only on the supplied inputs. -/
structure Protocol (M : ℕ) (Out : Type) where
  /-- number of samples -/
  N : ℕ
  /-- size of the uniform seed set of each sample -/
  nSeed : Fin N → ℕ
  /-- the setting run by sample `i` with seed `ω` -/
  setting : (i : Fin N) → Fin (nSeed i) → Setting M
  /-- the classical output map -/
  output : ((i : Fin N) → Fin (nSeed i) × Outcome M) → Out

/-- The records of a protocol: seed and outcome of each sample. -/
abbrev Protocol.Record {Out : Type} (P : Protocol M Out) : Type :=
  (i : Fin P.N) → Fin (P.nSeed i) × Outcome M

/-- The probability that the output of `P` satisfies `E` when every sample evolves under the
generator `L` (on all `M` modes) for its preassigned time: independent uniform seeds, Born-rule
outcomes for `e^{tL}` (Assumptions 5.1, 5.4). -/
def succProb {Out : Type} (P : Protocol M Out) (L : SOp M) (E : Out → Prop) : ℝ :=
  ∑ ρ : P.Record,
    (∏ i : Fin P.N, ((P.nSeed i : ℝ)⁻¹ *
      bornProb (evolution L (P.setting i (ρ i).1).time) (P.setting i (ρ i).1) (ρ i).2)) *
      (if E (P.output ρ) then 1 else 0)

/-- Post-processing of the output. -/
def Protocol.mapOut {Out Out' : Type} (P : Protocol M Out) (f : Out → Out') : Protocol M Out' :=
  { P with output := fun ρ => f (P.output ρ) }

/-- Every setting of `P` satisfies the access predicate `acc`. -/
def Protocol.Uses {Out : Type} (P : Protocol M Out) (acc : Setting M → Prop) : Prop :=
  ∀ i ω, acc (P.setting i ω)

/-- Every evolution time lies in `[0, T]` (each sample is one uninterrupted evolution, no control). -/
def Protocol.TimesIn {Out : Type} (P : Protocol M Out) (T : ℝ) : Prop :=
  ∀ i ω, 0 ≤ (P.setting i ω).time ∧ (P.setting i ω).time ≤ T

/-- The total evolution time `T_evol = Σ_i t_i` of every realization is at most `τ` (eq. (39)). -/
def Protocol.TotalTimeLE {Out : Type} (P : Protocol M Out) (τ : ℝ) : Prop :=
  ∀ ω : (i : Fin P.N) → Fin (P.nSeed i), ∑ i, (P.setting i (ω i)).time ≤ τ

/-- The number of distinct evolution times used by `P`. -/
def Protocol.numTimes {Out : Type} (P : Protocol M Out) : ℕ :=
  ((Finset.univ : Finset (Σ i : Fin P.N, Fin (P.nSeed i))).image
    (fun x => (P.setting x.1 x.2).time)).card

/-- Every block prepared or measured by `P` lies in the region `B` (all other modes maximally
mixed and unmeasured). -/
def Protocol.SupportedIn {Out : Type} (P : Protocol M Out) (B : Finset (Fin M)) : Prop :=
  ∀ i ω, (∀ x ∈ (P.setting i ω).prep, x.1 ⊆ B) ∧ ∀ x ∈ (P.setting i ω).meas, x.1 ⊆ B

/-- Every sample of `P` has at most `r` local readouts (measured blocks). -/
def Protocol.ReadoutsLE {Out : Type} (P : Protocol M Out) (r : ℕ) : Prop :=
  ∀ i ω, (P.setting i ω).meas.card ≤ r

/-! ## Single-sample statistics -/

/-- The expectation of a single-sample statistic `f(ω, y)` when the seed `ω` is uniform on the
finite set `Ωs` and the outcome `y` follows the Born rule for `setting ω` under the channel `Φ`. -/
def seedExpect {Ω : Type} (Ωs : Finset Ω) (setting : Ω → Setting M) (Φ : SOp M)
    (f : Ω → Outcome M → ℝ) : ℝ :=
  (Ωs.card : ℝ)⁻¹ * ∑ ω ∈ Ωs, ∑ y : Outcome M, bornProb Φ (setting ω) y * f ω y

/-- The probability that a statistic of `N` independent samples (seeds uniform on `Ωs`, Born
outcomes under `Φ`) satisfies `E`. -/
def iidProb {Ω : Type} [Fintype Ω] (Ωs : Finset Ω) (setting : Ω → Setting M) (Φ : SOp M)
    (N : ℕ) (E : (Fin N → Ω × Outcome M) → Prop) : ℝ :=
  ∑ ρ : Fin N → Ω × Outcome M,
    (∏ i : Fin N, (if (ρ i).1 ∈ Ωs then (Ωs.card : ℝ)⁻¹ else 0) *
      bornProb Φ (setting (ρ i).1) (ρ i).2) * (if E ρ then 1 else 0)

end FermiLindbladLearn


