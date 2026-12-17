-- Prove2me | Definitions.hex_58.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentNumberFieldEndomorphismsTateModStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentNumberFieldEndomorphismsTateModStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:02:31.522875+00:00
-- url     : https://prove2.me/theorems/58f6cfff-ecde-5e63-9cb2-323adbcfb3a0
-- title:
--   Linear Independent Number Field Endomorphisms Tate Mod Statement
-- statement:
--   Definitions and structural lemmas for Linear Independent Number Field Endomorphisms Tate Mod Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentNumberFieldEndomorphismsTateModStatement.lean

import Mathlib
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentNumberFieldEndomorphismsTateMod
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory


