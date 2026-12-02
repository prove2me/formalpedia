-- Prove2me | Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:06.343966+00:00
-- url     : https://prove2.me/theorems/aa612e09-10ce-5a84-b328-25aad8424d1c
-- title:
--   Htat Hens
-- statement:
--   Definitions and structural lemmas for Htat Hens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHens.lean

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
section PiLocalization₂
variable {R : Type} [CommRing R] [IsDomain R] {S : Type} [CommRing S] [Algebra R S] [Algebra.Etale R S]
end PiLocalization₂
namespace etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
variable [IsIntegrallyClosed R]
end etaleColimit
end PositivityTheory.HtPt.Htat.Hens
namespace PositivityTheory.HtPt.Htat
end PositivityTheory.HtPt.Htat


