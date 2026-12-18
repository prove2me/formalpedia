-- Prove2me | Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel
-- name    : KidneyCore_RandomCompatibilityModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:29:11.510374+00:00
-- url     : https://prove2.me/theorems/8f406f12-6ee4-5474-b7e0-20f708462170
-- title:
--   Finite-group random directed compatibility model
-- statement:
--   Original vertices have one of finitely many groups. For distinct real donors and utility-bearing targets in groups $a,b$, the directed arc is an independent Bernoulli event of probability $p_{ab}$; self-arcs are absent. Dummy donors of unpaired patients have zero outgoing group probabilities to real patients, while arcs into the dummy patient of an existing altruist are deterministic. The parameters record $g=|\Phi|$ and the exact least positive probability $p$. `IsRemarkTwoInstance` pins down the Remark 2 family: $A$ owns $k$ altruists, each $B_i$ owns $k$ pairs, arcs exist exactly between distinct vertices at least one of which is an altruist.
--
--   **Formalization Note.** Independence is stated for every finite family of distinct ordered-pair arc events. A realization produces a partition exchange economy with fixed owners, patient/altruist flags, and cycle bound.
-- source:
--   arXiv:2602.10725v2, Random compatibility model (Section 2)

import Definitions.hex_ed.hex_12.Def_KidneyCore_CompatibilityGraph

namespace KidneyCore

open MeasureTheory

/-- The finite-group random compatibility model. Random arcs target utility-bearing patients;
arcs into dummy patients of existing altruists are deterministic. -/
structure RandomCompatibilityModel (Org V Φ Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  probability : μ Set.univ = 1
  owner : V → Org
  utilityBearing : V → Prop
  hasRealDonor : V → Prop
  group : V → Φ
  arcProb : Φ → Φ → ℝ
  edge : Ω → V → V → Prop
  cycleBound : ℕ
  cycleBound_ge_two : 2 ≤ cycleBound
  no_self_arc : ∀ ω v, ¬ edge ω v v
  altruists_have_donors : ∀ v, ¬ utilityBearing v → hasRealDonor v
  deterministic_dummy_target :
    ∀ u v, u ≠ v → ¬ utilityBearing v → ∀ ω, edge ω u v
  dummy_donor_only_targets_dummy :
    ∀ u v, u ≠ v → ¬ hasRealDonor u → utilityBearing v → ∀ ω, ¬ edge ω u v
  dummy_donor_group_zero :
    ∀ u, ¬ hasRealDonor u → ∀ b, arcProb (group u) b = 0
  random_arc_probability :
    ∀ u v, u ≠ v → hasRealDonor u → utilityBearing v →
      μ {ω | edge ω u v} = ENNReal.ofReal (arcProb (group u) (group v))
  arc_prob_range : ∀ a b, 0 ≤ arcProb a b ∧ arcProb a b ≤ 1
  independent_random_arcs :
    ∀ S : Finset (V × V),
      (∀ e ∈ S, e.1 ≠ e.2 ∧ hasRealDonor e.1 ∧ utilityBearing e.2) →
      μ {ω | ∀ e ∈ S, edge ω e.1 e.2} =
        ∏ e ∈ S, μ {ω | edge ω e.1 e.2}

namespace RandomCompatibilityModel

variable {Org V Φ Ω : Type*} [MeasurableSpace Ω]

/-- The realized partition exchange economy. -/
def economyAt (M : RandomCompatibilityModel Org V Φ Ω) (ω : Ω) : Economy Org V where
  graph := ⟨M.edge ω, M.cycleBound, M.cycleBound_ge_two⟩
  owner := M.owner
  utilityBearing := M.utilityBearing
  hasRealDonor := M.hasRealDonor

/-- The parameters have `g` groups, cycle bound `Δ`, and `p` is exactly the least positive
group-to-group arc probability. -/
def HasParameters [Finite Φ] (M : RandomCompatibilityModel Org V Φ Ω)
    (g : ℕ) (p : ℝ) (Δ : ℕ) : Prop :=
  Nat.card Φ = g ∧ M.cycleBound = Δ ∧ 0 < p ∧ p ≤ 1 ∧
    (∀ a b, 0 < M.arcProb a b → p ≤ M.arcProb a b) ∧
    ∃ a b, M.arcProb a b = p

end RandomCompatibilityModel

/-- The logarithmic real bound used in the finite-size theorems. -/
noncomputable def logarithmicBound (C : ℝ) (m : ℕ) : ℝ :=
  C * Real.log (m + 2 : ℝ)

/-- Failure probability `(m+2)⁻⁴`, represented in `ℝ≥0∞`. -/
noncomputable def fourthPowerTail (m : ℕ) : ENNReal := ((m + 2 : ENNReal)⁻¹) ^ 4

/-- Failure probability `(m+2)⁻³`. -/
noncomputable def thirdPowerTail (m : ℕ) : ENNReal := ((m + 2 : ENNReal)⁻¹) ^ 3

/-- The deterministic two-group compatibility description in Remark 2: precisely the cross-group
arcs are present between distinct vertices (the two directions both have probability one). -/
def HasDeterministicTwoGroupRepresentation {Org V : Type*} (E : Economy Org V) : Prop :=
  ∃ group : V → Fin 2, ∀ u v, u ≠ v →
    (E.graph.edge u v ↔ ¬ E.utilityBearing v ∨
      (E.hasRealDonor u ∧ group u ≠ group v))

/-- The explicit family in Remark 2 (PDF p. 9). Organization `0` is `A`, owning `k` existing
altruistic donors and no patient; each of the other `k + 1` organizations `Bᵢ` owns `k`
donor-patient pairs. Every altruistic donor is compatible with every patient, every donor is
compatible with every altruist's dummy patient, and there is no compatibility between two pairs.
The cycle bound is arbitrary. -/
def IsRemarkTwoInstance (k : ℕ)
    (E : Economy (Fin (k + 2)) (Fin (k ^ 2 + 2 * k))) : Prop :=
  Nat.card {v : Fin (k ^ 2 + 2 * k) // E.owner v = 0} = k ∧
  (∀ v, E.owner v = 0 → ¬ E.utilityBearing v) ∧
  (∀ i : Fin (k + 2), i ≠ 0 →
    Nat.card {v : Fin (k ^ 2 + 2 * k) // E.owner v = i} = k ∧
    ∀ v, E.owner v = i → E.utilityBearing v) ∧
  (∀ v, E.hasRealDonor v) ∧
  ∀ u v, E.graph.edge u v ↔ (u ≠ v ∧ (¬ E.utilityBearing u ∨ ¬ E.utilityBearing v))

/-- `⌈K log(m+2)⌉` as a natural threshold. -/
noncomputable def logarithmicThreshold (K : ℝ) (m : ℕ) : ℕ :=
  Int.toNat ⌈K * Real.log (m + 2 : ℝ)⌉

end KidneyCore


