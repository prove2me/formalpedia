-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.pVecU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:18:36.498665+00:00
-- url     : https://prove2.me/submissions/c4d1b886-e9e1-4867-b62f-b5df1b3498b6

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_2b.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LevEraseLe
import Definitions.hex_18.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MemLevUpdateOfErase
import Theorems.hex_dc.hex_f0.Thm_UpperTheory_Reformulated_B_Grk2_pVecU_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal UpperTheory.Gal.CertificateRingHomMap
open GlobalTheory.LFun (KGL)
open GlobalTheory.CongL (SatU)
open GlobalTheory.Cong (Apart)
open scoped Classical
namespace UpperTheory.Gal.CertificateRingHomMap
theorem _root_.solution :
    UpperTheory.Gal.CertificateRingHomMap.NbhdU → UpperTheory.Gal.CertificateRingHomMap.StepAt → UpperTheory.Gal.CertificateRingHomMap.SphType → UpperTheory.Gal.CertificateRingHomMap.LocComm → UpperTheory.Gal.CertificateRingHomMap.VecU :=
  _root_.UpperTheory.Reformulated.B.Grk2.pVecU_of
end UpperTheory.Gal.CertificateRingHomMap
