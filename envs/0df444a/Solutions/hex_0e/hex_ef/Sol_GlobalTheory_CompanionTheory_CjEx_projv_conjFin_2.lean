-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CjEx.projv_conjFin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:33.879336+00:00
-- url     : https://prove2.me/submissions/83e50a09-bc24-4860-bab3-bab3cdf13499

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CjEx
open PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (v : PlF E) (x : Af E) :
    projv v (conjFin (IsCMField.complexConj E).toRingEquiv x) = cj v (projv v x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
