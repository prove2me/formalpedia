-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.isSigmaCompact_of_isOpen_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:38:18.153178+00:00
-- url     : https://prove2.me/submissions/d5311459-d5e3-4a7f-a090-2a2ee5837c09

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_12.hex_73.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open TopologicalSpace
variable {m n : ℕ}
theorem _root_.solution {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) :
    IsSigmaCompact U := by
  rw [isSigmaCompact_iff_sigmaCompactSpace]
  haveI := hU.locallyCompactSpace
  infer_instance
