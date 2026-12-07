-- Prove2me | solution 1 for GlobalTheory.T.elliptic_local_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:42.313945+00:00
-- url     : https://prove2.me/submissions/851d1e14-a147-4774-adbc-1d13c4d694e2

import Mathlib
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticLocalIdentity
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_f7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticLocalIdentityStatement
import Theorems.hex_ae.hex_a1.Thm_GlobalTheory_CompanionTheory_EllLoc_ellLocal
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EllLocal := by
  first | exact @GlobalTheory.CompanionTheory.EllLoc.ellLocal | exact GlobalTheory.CompanionTheory.EllLoc.ellLocal | (intros; apply GlobalTheory.CompanionTheory.EllLoc.ellLocal <;> assumption)
end _root_.GlobalTheory.T
