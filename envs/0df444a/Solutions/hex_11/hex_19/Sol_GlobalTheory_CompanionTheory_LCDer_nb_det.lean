-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.nb_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:14.637771+00:00
-- url     : https://prove2.me/submissions/b4566844-e12a-470c-9cee-21ebfc4f2db5

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution {M M' : complexMatrix3} (h : M' ∈ nb M) : (Matrix.of M').det ≠ 0 := h.1
end GlobalTheory.CompanionTheory.LCDer
