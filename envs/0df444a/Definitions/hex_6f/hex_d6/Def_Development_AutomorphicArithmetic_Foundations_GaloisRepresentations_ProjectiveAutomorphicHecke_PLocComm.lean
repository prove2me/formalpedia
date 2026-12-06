-- Prove2me | Definitions.hex_6f.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PLocComm
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PLocComm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:47.610093+00:00
-- url     : https://prove2.me/theorems/6fd6baff-d3ca-53ee-8891-55959d349261
-- title:
--   PLoc Comm
-- statement:
--   Definitions and structural lemmas for PLoc Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PLocComm.lean

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal UpperTheory.Gal.CertificateRingHomMap
open scoped Classical
namespace UpperTheory.Gal.CertificateRingHomMap.LocalCommutativity
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end UpperTheory.Gal.CertificateRingHomMap.LocalCommutativity


