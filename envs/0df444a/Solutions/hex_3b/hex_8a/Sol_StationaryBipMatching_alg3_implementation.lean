-- Prove2me | solution 1 for StationaryBipMatching.alg3_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:38.465711+00:00
-- url     : https://prove2.me/submissions/f04cb6e1-04a5-4722-806c-8b108ac83c85

import Definitions.hex_81.hex_4d.Def_StationaryBipMatching_RAMU3
import Theorems.hex_20.hex_ec.Thm_StationaryBipMatching_rule_policy_admissible
import Theorems.hex_b4.hex_c1.Thm_StationaryBipMatching_proposal_rule_measurable
namespace SBMRam
open StationaryBipMatching DynStochMatching.Reward
variable {m k : ℕ}
theorem ruleHistory_congr (M : Market m k) (R1 R2 : Rule m k)
    (h : ∀ j L u, L.Pairwise (fun a b => a.1 < b.1) → R1 j L u = R2 j L u) (ω : RandomSeeds) :
    ∀ q, ruleHistory M R1 ω q = ruleHistory M R2 ω q
  | 0 => rfl
  | q+1 => by
    simp only [ruleHistory]
    rw [ruleHistory_congr M R1 R2 h ω q]
    split
    · rfl
    · rename_i j _
      rw [h j _ _ ?_]
      apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
      intro a a' hlt b hb b' hb'
      have ka : b.1 = a := by
        revert hb; split
        · split <;> simp_all <;> (rintro rfl; rfl)
        · simp
      have ka' : b'.1 = a' := by
        revert hb'; split
        · split <;> simp_all <;> (rintro rfl; rfl)
        · simp
      rw [ka, ka']; exact hlt
lemma prog_rule_eq (O : ConvexOracle) (M : Market m k) (j : Fin k) (L : List (ℕ × Fin m)) (u : ℕ → ℝ)
    (hL : L.Pairwise (fun a b => a.1 < b.1)) :
    programRule O progA [] M j L u = M.proposalRule (M.pOff (xOpt O M)) j L u := by
  unfold programRule
  have hex : ∃ f, (run O progA f f (decisionInput M [] j L u)).isSome := by
    obtain ⟨t, n, h, -⟩ := a3_run O M j L u (max (stepsA m k L.length) (SB m k + 1)) (le_max_left _ _)
      (le_max_right _ _)
    exact ⟨_, by rw [h]; rfl⟩
  rw [dif_pos hex]
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  set F := max (Nat.find hex) (max (stepsA m k L.length) (SB m k + 1)) with hF
  obtain ⟨t, n, hrun, hout⟩ := a3_run O M j L u F
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h2 := run_mono' O progA F (le_max_left (Nat.find hex) (max (stepsA m k L.length) (SB m k + 1)))
    (run_budget_mono O progA (le_max_left (Nat.find hex) (max (stepsA m k L.length) (SB m k + 1))) (Nat.find hex) _ _ hr0)
  rw [hrun] at h2
  rw [hr0, ← h2]
  exact hout hL
lemma poly_bound (m k n : ℕ) :
    stepsA m k n ≤ 2000 * (m + k + n + 1) ^ 4 ∧ SB m k + 1 ≤ 2000 * (m + k + n + 1) ^ 4 := by
  set T := m + k + n + 1 with hT
  have hm : m ≤ T := by omega
  have hk : k ≤ T := by omega
  have hn : n ≤ T := by omega
  have h1 : 1 ≤ T := by omega
  have h2 : T ≤ T^2 := by nlinarith
  have h3 : T^2 ≤ T^3 := by nlinarith
  have h4 : T^3 ≤ T^4 := by nlinarith
  have s1 : stepsA m k n ≤ stepsA T T T := by unfold stepsA; gcongr
  have s2 : SB m k ≤ SB T T := by unfold SB; gcongr
  constructor
  · refine le_trans s1 ?_
    unfold stepsA; ring_nf; nlinarith
  · refine le_trans (Nat.add_le_add_right s2 1) ?_
    unfold SB; ring_nf; nlinarith
theorem alg3_main : ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
    ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ x : LPSol m k,
      M.IsTLPoffOptimal x ∧ admissible M.toInstance (programPolicy O P [] M) ∧
      M.gain (programPolicy O P [] M) = M.gain (M.alg3Policy x) := by
  refine ⟨progA, ⟨2000, 4, fun O m k M params hp j L u _ => ?_⟩, fun O m k M => ⟨xOpt O M, xOpt_opt O M, ?_⟩⟩
  · have : params = [] := List.eq_nil_of_length_eq_zero hp
    subst this
    obtain ⟨b1, b2⟩ := poly_bound m k L.length
    obtain ⟨t, n, h, -⟩ := a3_run O M j L u _ b1 b2
    exact ⟨t, n, h⟩
  · have hpol : programPolicy O progA [] M = M.alg3Policy (xOpt O M) := by
      unfold programPolicy Market.alg3Policy rulePolicy
      funext e ω
      rw [ruleHistory_congr M _ _ (fun j L u hL => prog_rule_eq O M j L u hL) ω]
    rw [hpol]
    exact ⟨rule_policy_admissible M _ (proposal_rule_measurable M _), rfl⟩
end SBMRam
open StationaryBipMatching DynStochMatching.Reward
theorem solution : ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
    ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ x : LPSol m k,
      M.IsTLPoffOptimal x ∧ admissible M.toInstance (programPolicy O P [] M) ∧
      M.gain (programPolicy O P [] M) = M.gain (M.alg3Policy x) := SBMRam.alg3_main
