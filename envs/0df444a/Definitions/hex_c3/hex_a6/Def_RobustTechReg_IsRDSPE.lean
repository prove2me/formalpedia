-- Prove2me | Definitions.hex_c3.hex_a6.Def_RobustTechReg_IsRDSPE
-- name    : RobustTechReg_IsRDSPE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:06.839486+00:00
-- url     : https://prove2.me/theorems/c3a63db6-535d-5545-be56-02046f32f5d6
-- title:
--   The R&D arms race: public histories, closed-loop strategies, play and subgame-perfect equilibrium
-- statement:
--   Example 2 and Online Appendix III.1 (p. 12). Firms $i=1,\dots,n$ share the learning process $\mathcal F$; firm $i$'s payoff is $U_i(1,l)=\beta_iV(1,l_i)$ if the technology is safe and $U_i(0,l)=V(0,\max l)$ if it is dangerous, minus the tax $\varphi_{l_i}$. A **public history** records, for each firm, whether it is still developing or the level at which it stopped; the subgame after a history starts at the last recorded stopping level. A **strategy** assigns to each history a planned stopping level $\ge$ that start level, as a function of the outcome $\omega$; play proceeds in rounds: among the active firms those with the earliest plan stop at that level, the history is updated and the remaining firms re-plan from the same level (instantaneous responses). A profile is **admissible** if from every history the induced stopping levels are $\mathcal F$-stopping levels. A **subgame-perfect equilibrium** is an admissible profile of valid strategies such that at every history (on or off the path) and for every firm still developing there, no admissible deviation of that firm raises its expected payoff on any event of $\mathcal F_{t}$, $t$ the level at which the subgame starts. The representative firm's payoff is $U_1(1,l)=\beta_1V(1,l)$, $U_1(0,l)=V(0,l)$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix III.1, p. 12

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome

set_option autoImplicit false
set_option warn.classDefReducibility false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- A **public history** of the R&D arms race among the `k` firms (Online Appendix III.1, p. 12):
for each firm, `none` if it is still developing and `some l` if it stopped at level `l`. -/
abbrev RDHist (L : TechSpace) (k : ℕ) : Type := Fin k → Option L.Lvl

/-- The level at which the subgame after history `h` starts: the last recorded stopping level
(the lowest technology level if nobody has stopped). -/
noncomputable def RDHist.level {n : ℕ} (h : RDHist L (n + 1)) : L.Lvl :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (h i).getD L.bot)

/-- The initial history: every firm is still developing. -/
def RDHist.start (L : TechSpace) (k : ℕ) : RDHist L k := fun _ => none

/-- A **strategy profile** of the arms race: after each public history `h`, firm `i` plans to stop
at the level `σ i h ω`, given the public information `ω`. Plans are revised whenever the history
changes, so strategies condition on the agents' common learning process and on the stopping
behaviour of the other firms, including responses at the same level ("instantaneous responses",
Online Appendix III.1, p. 12, after Simon and Stinchcombe (1989)). -/
abbrev RDProfile (L : TechSpace) (Ω : Type*) (k : ℕ) : Type _ :=
  Fin k → RDHist L k → Ω → L.Lvl

open Classical in
/-- One round of play: among the active firms, those whose current plan is the earliest stop at
that level; the others continue, and the history records the new stops. -/
noncomputable def rdStep {n : ℕ} (σ : RDProfile L Ω (n + 1)) (ω : Ω) (h : RDHist L (n + 1)) :
    RDHist L (n + 1) :=
  if hA : (Finset.univ.filter (fun i => h i = none)).Nonempty then
    fun i => if h i = none ∧
        σ i h ω = (Finset.univ.filter (fun i => h i = none)).inf' hA (fun j => σ j h ω)
      then some ((Finset.univ.filter (fun i => h i = none)).inf' hA (fun j => σ j h ω)) else h i
  else h

/-- The **stopping levels** `(ℓ_1, …, ℓ_k)` reached by the profile `σ` from the history `h`
(each round stops at least one active firm, so `k` rounds end the game). -/
noncomputable def rdPlay {n : ℕ} (σ : RDProfile L Ω (n + 1)) (h : RDHist L (n + 1)) (ω : Ω) :
    Fin (n + 1) → L.Lvl :=
  fun i => (((rdStep σ ω)^[n + 1] h) i).getD L.bot

/-- Firm `i`'s realized payoff in the arms race net of the mechanism (Example 2, p. OA-12):
`U_i(1, l) = β_i · V(1, l_i)` if the technology is safe (private benefit),
`U_i(0, l) = V(0, max l)` if it is dangerous (common disaster), minus the tax `φ_{l_i}`. -/
noncomputable def rdPayoff {n : ℕ} (M : Model Ω) (β : Fin (n + 1) → ℝ) (φ : L.Lvl → Ω → EReal)
    (i : Fin (n + 1)) (ℓ : Fin (n + 1) → L.Lvl) (ω : Ω) : EReal :=
  ((if M.θ ω = 1 then β i * M.v.good (ℓ i)
    else M.v.bad ((Finset.univ.sup' Finset.univ_nonempty ℓ : L.Lvl) : ℝ) : ℝ) : EReal) - φ (ℓ i) ω

/-- A strategy never plans to stop before the level at which the current subgame starts. -/
def RDValidStrategy {n : ℕ} (s : RDHist L (n + 1) → Ω → L.Lvl) : Prop :=
  ∀ h ω, h.level ≤ s h ω

/-- A profile is **admissible** for the learning process `F` if, from every history, the stopping
levels it induces are `F`-stopping levels (strategies are adapted to `F` augmented with the
public stopping history). -/
def RDAdmissible {n : ℕ} (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (σ : RDProfile L Ω (n + 1)) :
    Prop :=
  ∀ h i, IsStopLevel F (fun ω => rdPlay σ h ω i)

/-- `σ ∈ SPE(F, φ)`: a **subgame-perfect equilibrium** of the arms race with learning process `F`,
mechanism `φ` and benefit weights `β` (Online Appendix III.1, p. 12): at every public history `h`
(on or off the path) and for every firm `i` still developing there, no admissible deviation of `i`
raises its expected payoff conditional on the information `F_{level h}` at which the subgame
starts (written as: on every event `B ∈ F_{level h}`). -/
def IsRDSPE {n : ℕ} (S : Setting M L) (F : Learning S) (φ : L.Lvl → Ω → EReal)
    (β : Fin (n + 1) → ℝ) (σ : RDProfile L Ω (n + 1)) : Prop :=
  (∀ i, RDValidStrategy (σ i)) ∧ RDAdmissible F.F σ ∧
    ∀ (h : RDHist L (n + 1)) (i : Fin (n + 1)), h i = none →
      ∀ s' : RDHist L (n + 1) → Ω → L.Lvl, RDValidStrategy s' →
        RDAdmissible F.F (Function.update σ i s') →
        ∀ B : Set Ω, MeasurableSet[F.F h.level] B →
          eExp M.P (B.indicator (fun ω => rdPayoff M β φ i (rdPlay (Function.update σ i s') h ω) ω))
            ≤ eExp M.P (B.indicator (fun ω => rdPayoff M β φ i (rdPlay σ h ω) ω))

/-- The representative firm's payoff `U_1(1, l) = β_1 · V(1, l)`, `U_1(0, l) = V(0, l)`. -/
def repFirmPayoff (v : StatePayoff) (b : ℝ) : StatePayoff := ⟨fun l => b * v.good l, v.bad⟩

end RobustTechReg


