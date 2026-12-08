-- Prove2me | Definitions.hex_6b.hex_4e.Def_TCS500_Target_7447
-- name    : TCS500_Target_7447
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:01:01.43204+00:00
-- url     : https://prove2.me/theorems/6b4e751d-8cb7-585a-bd28-56939e925c4d
-- title:
--   Online reinforcement learning and policy spanning capacity · formal model (TCS-7447)
-- statement:
--   Formal definitions for the TCS-7447 problem on Online reinforcement learning and policy spanning capacity. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-7447. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-7447

import Definitions.hex_db.hex_52.Def_TCS500_B_Interactive

set_option autoImplicit true

namespace Atlas500.B.Extended
open Atlas500.B MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open Classical
def learnsInEpisodes {H s} (policies : Finset (@PolicyF H s)) (init : Fin (s 0)) (ε : ℝ) (t : ℕ) : Prop :=
  ∃ (A : Behavior s t) (O : (Fin t → Visits s) → Vec t → policies → ℝ),
    online A ∧ (∀ e, (∀ π, Measurable (fun z => O e z π)) ∧ ∀ z, distribution (O e z)) ∧
    ∀ M : MDP s, M.valid →
      (∑ e : Fin t → Visits s, let law := fun j : Fin t => M.reward ((e j).1 (Fin.last H)) ((e j).2 (Fin.last H))
        ∫ r : Vec t, (∏ j, transitions M init (e j).1 (e j).2 *
          ∏ h, (if (e j).2 h then A j h e r else 1-A j h e r))*
          (∑ π : policies, O e r π*indicator (∀ other∈policies, value M init other≤value M init π.val+ε))
          ∂(Measure.pi law)) ≥ 2/3
end
end Atlas500.B.Extended

namespace Atlas500.B.Extended
noncomputable section
open Classical

/-- A common deterministic transition table for all policies in a given layer model. -/
abbrev DeterministicDynamics {H : ℕ} (s : Layers H) :=
  (j : Fin H) → Fin (s j.castSucc) → Bool → Fin (s j.succ)

/-- State-action pairs reached at one stage by running each listed policy from
the fixed start under the same deterministic transition table. -/
def spannedPairs {H : ℕ} {s : Layers H} (policies : Finset (PolicyF s))
    (start : Fin (s 0)) (dynamics : DeterministicDynamics s) (stage : Fin (H+1)) :
    Finset (Fin (s stage) × Bool) :=
  Finset.univ.filter fun pair =>
    ∃ policy ∈ policies, ∃ path : Path s, path 0 = start ∧
      (∀ j : Fin H, path j.succ =
        dynamics j (path j.castSucc) (policy j.castSucc (path j.castSucc))) ∧
      (path stage, policy stage (path stage)) = pair

/-- Spanning capacity maximizes the number of such pairs over one common
deterministic environment and one stage. Training itself permits stochastic MDPs. -/
def policySpanningCapacity {H : ℕ} {s : Layers H} (policies : Finset (PolicyF s))
    (start : Fin (s 0)) : ℕ :=
  Finset.univ.sup fun dynamics : DeterministicDynamics s =>
    Finset.univ.sup fun stage : Fin (H+1) =>
      (spannedPairs policies start dynamics stage).card

/-- TCS-7447. Is a polynomial in the horizon, spanning capacity and logarithm
of the number of policies always enough for proper agnostic online learning
with additive error 1/100 and success probability at least 2/3? -/
def tcs7447PolynomialEpisodes : Prop :=
  ∃ coefficient exponent : ℕ, 0 < coefficient ∧
    ∀ (H : ℕ) (s : Layers H) (policies : Finset (PolicyF s)) (start : Fin (s 0)),
      (∀ i, 0 < s i) → policies.Nonempty →
      ∃ episodes : ℕ,
        episodes ≤ coefficient *
          ((H+1) + policySpanningCapacity policies start + policies.card.log2 + 1)^exponent ∧
        learnsInEpisodes policies start (1/100) episodes

end
end Atlas500.B.Extended

noncomputable def TCS500_Target_7447 : Prop := Atlas500.B.Extended.tcs7447PolynomialEpisodes


