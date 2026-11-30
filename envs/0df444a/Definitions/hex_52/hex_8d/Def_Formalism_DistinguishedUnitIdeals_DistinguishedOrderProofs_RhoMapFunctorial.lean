-- Prove2me | Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:14:08.773062+00:00
-- url     : https://prove2.me/theorems/528dfac3-a3a9-4cbc-b5a2-97a3e0da4774
-- title:
--   Rho Map Functorial
-- statement:
--   Shared Lean imports for Rho Map Functorial from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. The local proof tactics are expanded in the checked theorem files.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.E
open PowerSeries
namespace IdempotentNormalFormsRhoFacts
section basic
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]
end basic
section lat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
variable {L}
end lat
section hom
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')
end hom
end IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts
namespace IdempotentNormalFormsRhoFacts
end IdempotentNormalFormsRhoFacts
end Formalism.ExponentWindows.E


