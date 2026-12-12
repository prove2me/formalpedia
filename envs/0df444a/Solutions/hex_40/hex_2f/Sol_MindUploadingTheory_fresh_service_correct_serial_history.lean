-- Prove2me | solution 1 for MindUploadingTheory.fresh_service_correct_serial_history
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:03:37.420137+00:00
-- url     : https://prove2.me/submissions/3013a1c1-d9e4-40dd-8ec1-16f601b8c61a

import Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
open scoped BigOperators
open MindUploadingTheory

theorem solution {S I O : Type}
    (F : S → I → S × O) (epoch : ℕ) (s : S) (requests : List (ℕ × I)) :
    let accepted := mutFreshInputs epoch requests
    let result := mutFreshRun F (epoch, s) requests
    let reference := mutReferenceRun F s accepted
    result.1.1 = epoch + accepted.length ∧
    result.1.2 = reference.1 ∧
    result.2.filterMap (fun reply => reply.map Prod.fst) =
      List.range' epoch accepted.length ∧
    result.2.filterMap (fun reply => reply.map Prod.snd) = reference.2 ∧
    (result.2.filterMap (fun reply => reply.map Prod.fst)).Nodup := by
  intro accepted result reference
  have key : ∀ (rs : List (ℕ × I)) (e : ℕ) (s : S),
      (mutFreshRun F (e, s) rs).1.1 = e + (mutFreshInputs e rs).length ∧
      (mutFreshRun F (e, s) rs).1.2 = (mutReferenceRun F s (mutFreshInputs e rs)).1 ∧
      (mutFreshRun F (e, s) rs).2.filterMap (fun reply => reply.map Prod.fst) =
        List.range' e (mutFreshInputs e rs).length ∧
      (mutFreshRun F (e, s) rs).2.filterMap (fun reply => reply.map Prod.snd) =
        (mutReferenceRun F s (mutFreshInputs e rs)).2 := by
    intro rs
    induction rs with
    | nil => intro e s; simp [mutFreshRun, mutFreshInputs, mutReferenceRun]
    | cons r rs ih =>
      intro e s
      by_cases hc : r.1 = e
      · obtain ⟨a1, a2, a3, a4⟩ := ih (e + 1) (F s r.2).1
        simp only [mutFreshRun, mutFreshStep, mutFreshInputs, hc, if_true, mutReferenceRun,
          List.filterMap_cons, Option.map_some, List.length_cons]
        refine ⟨by rw [a1]; omega, a2, ?_, by rw [a4]⟩
        rw [a3, List.range'_succ]
      · obtain ⟨a1, a2, a3, a4⟩ := ih e s
        simp only [mutFreshRun, mutFreshStep, mutFreshInputs, hc, if_false,
          List.filterMap_cons, Option.map_none]
        exact ⟨a1, a2, a3, a4⟩
  obtain ⟨a1, a2, a3, a4⟩ := key requests epoch s
  refine ⟨a1, a2, a3, a4, ?_⟩
  rw [a3]; exact List.nodup_range'


