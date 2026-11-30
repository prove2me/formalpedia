-- Prove2me | solution 1 for BosonicLearn.adaptive_scheme_collective
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-13T04:38:30.439771+00:00
-- url     : https://prove2.me/submissions/6d78bc84-874f-4058-b250-9a98f6c2ec6f

import Mathlib
import Definitions.hex_94.hex_56.Def_BosonicLearn_transcriptLaw
import Definitions.hex_c2.hex_32.Def_BosonicLearn_FockPOVM
import Definitions.hex_71.hex_38.Def_WildeQIT_Schumacher_tensorPow
import Theorems.hex_09.hex_ea.Thm_BosonicLearn_fockPOVM_postprocess
import Theorems.hex_e2.hex_8d.Thm_BosonicLearn_adaptive_scheme_product_povm
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicLearn

theorem solution {n N : ℕ} {O : Type} [MeasurableSpace O]
    (S : AdaptiveScheme n N O) (est : Kernel (Fin N → O) (State (Occupation (Fin n))))
    (hest : IsMarkovKernel est) :
    ∃ E : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n))),
      ∀ ρ : State (Occupation (Fin n)),
        E.law (WildeQIT.Schumacher.tensorPow N ρ.coefficients) =
          (transcriptLaw S ρ.coefficients).bind est := by
  -- the scheme as one POVM on the `N` copies, with the transcript as outcome
  obtain ⟨M, hM⟩ := adaptive_scheme_product_povm S
  -- the estimator applied to the transcript
  obtain ⟨E, hE⟩ := fockPOVM_postprocess M est hest
  refine ⟨E, fun ρ => ?_⟩
  rw [hE]
  -- on `ρ^{⊗N}` the law of `M` is the transcript law
  have h := hM (fun _ => ρ.coefficients) (fun _ => ρ.density)
  have h' : M.law (WildeQIT.Schumacher.tensorPow N ρ.coefficients) = transcriptLaw S ρ.coefficients := h
  rw [h']
