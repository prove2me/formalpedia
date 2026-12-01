-- Prove2me | solution 2 for GlobalTheory.T.iwahori_unipotent_datum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T03:53:53.51536+00:00
-- url     : https://prove2.me/submissions/72a42bc0-8ebd-4d0c-a57f-4aaed6257f1e

import Mathlib
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_f6.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatumStatement
import Theorems.hex_0d.hex_b6.Thm_GlobalTheory_CompanionTheory_IwUnit_iwahoriU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
set_option maxHeartbeats 1000000
theorem solution : PositivityTheory.SphericalProduct.IwahoriU := by
  first
  | exact GlobalTheory.CompanionTheory.IwUnit.iwahoriU
  | (intros; exact GlobalTheory.CompanionTheory.IwUnit.iwahoriU)
  | (apply GlobalTheory.CompanionTheory.IwUnit.iwahoriU <;> first | assumption | infer_instance)
