-- Prove2me | Definitions.hex_f2.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricCuspidalMultiplicityOneOfTwisted
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricCuspidalMultiplicityOneOfTwisted
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:36:51.681001+00:00
-- url     : https://prove2.me/theorems/f29e6caf-a83c-4b58-a241-16dde3b9c5fe
-- title:
--   Isobaric Cuspidal Multiplicity One Of Twisted
-- statement:
--   Definitions and structural lemmas for Isobaric Cuspidal Multiplicity One Of Twisted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsobaricCuspidalMultiplicityOneOfTwisted.lean

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.RowClose
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
end GlobalTheory.RowClose


