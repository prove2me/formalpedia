-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:23:11.279933+00:00
-- url     : https://prove2.me/submissions/7786e071-8506-475c-8ac0-249d991e5469

import Theorems.hex_35.hex_a1.Thm_STOC2027BoolCSP_Approximation_theorem_1_1_pipeline_machine
import Theorems.hex_25.hex_3f.Thm_STOC2027BoolCSP_Approximation_pipeline_guarantee
import Theorems.hex_9a.hex_7b.Thm_STOC2027BoolCSP_Approximation_eq_32_solver_correct
import Theorems.hex_fd.hex_15.Thm_STOC2027BoolCSP_Approximation_lemma_7_2_score_factor_error
import Theorems.hex_5d.hex_2a.Thm_STOC2027BoolCSP_Approximation_lemma_7_3_sampler_coupling

open STOC2027BoolCSP.Approximation

theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P Q : Polynomial ℕ),
      ∀ (I : Instance) (ε : ℚ), I.IsMaxkCSP k → 0 < ε →
        ∃ out : (Fin (P.eval (1 + (requestCode I ε).length + precBits ε)) → Bool) → List Bool,
          (∀ s, Mach.HaltsWithin (requestCode I ε) (List.ofFn s)
              (Q.eval (1 + (requestCode I ε).length + precBits ε)) (out s) ∧
            (out s).length = I.n) ∧
          (alpha k - ε) * I.opt ≤
            (∑ s, I.val (decodeAssignment I.n (out s))) /
              2 ^ (P.eval (1 + (requestCode I ε).length + precBits ε)) := by
  obtain ⟨Mach, Q, hM⟩ := theorem_1_1_pipeline_machine k hk
  refine ⟨Mach, randPoly k, Q, fun I ε hI hε => ?_⟩
  have hg := pipeline_guarantee k hk (fun C τ => SDPSolver.sdpSolve C τ) (scoreFactor k)
    Sampler.sampleOut (fun C hC τ h0 h1 => eq_32_solver_correct k hk C hC τ h0 h1)
    (fun N B hB hd μ h0 h1 => lemma_7_2_score_factor_error k hk N B hB hd μ h0 h1)
    (fun b hb => lemma_7_3_sampler_coupling b hb) I ε hI hε
  refine ⟨fun s => pipelineOut k (fun C τ => SDPSolver.sdpSolve C τ) (scoreFactor k)
    Sampler.sampleOut I ε (List.ofFn s), fun s => ⟨hM I ε hI hε s, hg.1 _⟩, hg.2⟩
