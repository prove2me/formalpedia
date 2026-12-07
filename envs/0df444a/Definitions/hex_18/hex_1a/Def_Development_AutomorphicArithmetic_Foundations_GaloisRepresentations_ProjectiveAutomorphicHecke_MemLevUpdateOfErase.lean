-- Prove2me | Definitions.hex_18.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MemLevUpdateOfErase
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MemLevUpdateOfErase
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:44.243475+00:00
-- url     : https://prove2.me/theorems/181a0155-d8f0-54c5-8135-a9fd705b4efa
-- title:
--   Mem Lev Update Of Erase
-- statement:
--   Definitions and structural lemmas for Mem Lev Update Of Erase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MemLevUpdateOfErase.lean

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_2b.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LevEraseLe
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end UpperTheory.Gal.CertificateRingHomMap


