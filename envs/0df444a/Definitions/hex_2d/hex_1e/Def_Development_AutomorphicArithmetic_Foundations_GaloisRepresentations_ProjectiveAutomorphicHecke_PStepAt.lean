-- Prove2me | Definitions.hex_2d.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PStepAt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PStepAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:45.260866+00:00
-- url     : https://prove2.me/theorems/2d1e64a7-c555-531b-8814-62f8ce08ddeb
-- title:
--   PStep At
-- statement:
--   Definitions and structural lemmas for PStep At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PStepAt.lean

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
noncomputable section
namespace UpperTheory.Gal.CertificateRingHomMap.LevelShrinking
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def CJ {w : Plc E} (J : Subgroup (GLw n w)) : Subgroup (UA E n) := locU n w ⊓ J.comap (cLoc w)
end UpperTheory.Gal.CertificateRingHomMap.LevelShrinking
end


