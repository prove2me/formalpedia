-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SecFubini.blk_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:26:57.552536+00:00
-- url     : https://prove2.me/submissions/dcce8319-138d-4ba3-911a-04abe877c1c1

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C
theorem solution (x : Fin 2 → ℂ) : blk x = nb x + blk 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blk, nb]
