-- Prove2me | Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
-- name    : CVQKD_TraceClass_TraceNormSandwich
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:34.40349+00:00
-- url     : https://prove2.me/theorems/57c33316-a7c8-59b8-81ac-85cd30f83174
-- title:
--   CVQKD definitions for TraceClass / TraceNormSandwich
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNormSandwich` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Algebra and square-root-column trace expansion for retained-register measurement sandwiches in the actual Hermitian trace norm. Specifically, it provides `positive_hasSum_sandwich_trace`, `sandwichMap_comp` (2 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNormSandwich` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormSandwich.lean#L15-L30

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Algebra and square-root-column trace expansion for retained-register
measurement sandwiches in the actual Hermitian trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {H G L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem sandwichMap_comp (A : G →L[ℂ] L) (B : H →L[ℂ] G) (T : HermitianTC H) :
    sandwichMap A (sandwichMap B T) = sandwichMap (A ∘L B) T := by
  apply operator_injective
  simp only [sandwichMap_operator, sandwich, adjoint_comp, comp_assoc]

/-- The positive output trace is the sum of energies of the literal square-root
columns after applying the retained-register map. -/
theorem positive_hasSum_sandwich_trace {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : HermitianTC H} (hT : Positive T) (A : H →L[ℂ] G) :
    HasSum (fun i => ‖A (CFC.sqrt (operator T) (b i))‖ ^ 2)
      (realTrace (sandwichMap A T)) := by
  have h := (traceCLM (H := G)).continuous.continuousAt.tendsto.comp
    ((sandwichCLM A).continuous.continuousAt.tendsto.comp (columnApprox_tendsto b hT))
  simpa only [Function.comp_def, columnApprox, map_sum, sandwichCLM, LinearMap.mkContinuous_apply,
    sandwichMap_rankOneHermitian, traceCLM, rankOneHermitian_trace,
    HasSum, SummationFilter.unconditional] using h

end CVQKD.TraceClass.HermitianTC


