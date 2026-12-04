-- Prove2me | solution 1 for GlobalTheory.T.degree_pairing_identity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:52:34.402495+00:00
-- url     : https://prove2.me/submissions/785cb5b3-f53b-4aca-af5f-0fd32353334b

import Mathlib
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fd.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentityStatement
import Theorems.hex_6f.hex_b1.Thm_GlobalTheory_CompanionTheory_DegPairingProof_degPairing_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
theorem solution : WedgeF → WedgeI → MulF → MulI → PairF → PairI → SzFin → FinSupp → LogAbsBasic → ConjPlaces → DegBasisG → Radical → DegPairing := by
  first | exact @GlobalTheory.CompanionTheory.DegPairingProof.degPairing_of | (intros; apply GlobalTheory.CompanionTheory.DegPairingProof.degPairing_of <;> all_goals assumption)
