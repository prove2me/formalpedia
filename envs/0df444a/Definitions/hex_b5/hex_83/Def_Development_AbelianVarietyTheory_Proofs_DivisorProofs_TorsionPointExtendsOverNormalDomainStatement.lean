-- Prove2me | Definitions.hex_b5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointExtendsOverNormalDomainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointExtendsOverNormalDomainStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:44:33.97602+00:00
-- url     : https://prove2.me/theorems/b5830cf4-f16a-596f-b13a-5e9765f3c99f
-- title:
--   Torsion Point Extends Over Normal Domain Statement
-- statement:
--   Definitions and structural lemmas for Torsion Point Extends Over Normal Domain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointExtendsOverNormalDomainStatement.lean

import Mathlib
import Definitions.hex_e6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointExtendsOverNormalDomain
import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
open GlobalTheory.Poinc.Tors


