-- Prove2me | solution 1 for MixedPB.mixed_run_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:02:45.949012+00:00
-- url     : https://prove2.me/submissions/1473319d-0c79-46df-bfd3-e644a363f835

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace MixedUnique

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma len (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ) (S U : Finset P)
    (h : MixedRun I rules budgets S U) : rules.length = budgets.length := by
  induction h with
  | nil S => rfl
  | cons R B rs bs S T U _ _ ih => simp [ih]

lemma uniq (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ) (S U U' : Finset P)
    (h : MixedRun I rules budgets S U) (h' : MixedRun I rules budgets S U') : U = U' := by
  induction h generalizing U' with
  | nil S => cases h'; rfl
  | cons R B rs bs S T U hstep _ ih =>
      cases h' with
      | cons _ _ _ _ _ T' _ hstep' hrest' =>
          have hT : T' = T := by rw [hstep, hstep']
          rw [hT] at hrest'
          exact ih U' hrest'

lemma ex (I : Instance n P) : ∀ (rules : List (VotingRule n P)) (budgets : List ℝ) (S : Finset P),
    rules.length = budgets.length → ∃ U, MixedRun I rules budgets S U := by
  intro rules
  induction rules with
  | nil =>
      intro budgets S h
      cases budgets with
      | nil => exact ⟨S, MixedRun.nil S⟩
      | cons b bs => simp at h
  | cons R rs ih =>
      intro budgets S h
      cases budgets with
      | nil => simp at h
      | cons b bs =>
          obtain ⟨U, hU⟩ := ih bs (R I b S) (by simpa using h)
          exact ⟨U, MixedRun.cons R b rs bs S _ U rfl hU⟩

end MixedUnique

open MixedUnique in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ) (P₀ : Finset P) :
    (rules.length = budgets.length ↔ ∃ Pstar, MixedRun I rules budgets P₀ Pstar) ∧
    ∀ Pstar Pstar', MixedRun I rules budgets P₀ Pstar →
      MixedRun I rules budgets P₀ Pstar' → Pstar = Pstar' :=
  ⟨⟨ex I rules budgets P₀, fun ⟨U, hU⟩ => len I rules budgets P₀ U hU⟩,
    fun U U' hU hU' => uniq I rules budgets P₀ U U' hU hU'⟩
