-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiscriminantUnit.discr_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:40:27.019751+00:00
-- url     : https://prove2.me/submissions/04e49f5c-6819-41c8-a92e-5631ffc7c11c

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour
import Theorems.hex_4a.hex_ce.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_trace_field
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscriminantUnit
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (h : IsCMExt F E σ) (bs : Module.Basis (Fin 2) F E) :
    algebraMap F E (Algebra.discr F ⇑bs) = (bs 0 * σ (bs 1) - bs 1 * σ (bs 0)) ^ 2 := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, map_sub, map_mul, trace_field h]
  ring
