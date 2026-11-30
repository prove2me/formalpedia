-- Prove2me | solution 1 for GlobalTheory.T.scalar_hermitian_trace_and_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T04:33:41.603843+00:00
-- url     : https://prove2.me/submissions/b7388258-2c93-40a8-9003-2a5c972f5e11

import Mathlib
import Definitions.hex_e8.hex_aa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ScalarHermitianTraceAndUnit
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_9d.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ScalarHermitianTraceAndUnitStatement
import Theorems.hex_b3.hex_a4.Thm_GlobalTheory_CompanionTheory_SW_BB_ScalTrace_trace_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [Field E] [Algebra F E], (1 / 2 : F) ≠ 0 → Module.finrank F E = 2 → ∀ (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R] (β : F), algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) ((hermScal R σ (algebraMap F R β) : Matrix (Fin 1) (Fin 1) (R ⊗[F] E)) 0 0) = algebraMap F R β ∧ (β ≠ 0 → IsUnit ((hermScal R σ (algebraMap F R β) : Matrix (Fin 1) (Fin 1) (R ⊗[F] E))).det) := by
  first | exact @GlobalTheory.CompanionTheory.SW.BB.ScalTrace.trace_det | exact GlobalTheory.CompanionTheory.SW.BB.ScalTrace.trace_det | (intros; apply GlobalTheory.CompanionTheory.SW.BB.ScalTrace.trace_det <;> assumption)
end _root_.GlobalTheory.T
