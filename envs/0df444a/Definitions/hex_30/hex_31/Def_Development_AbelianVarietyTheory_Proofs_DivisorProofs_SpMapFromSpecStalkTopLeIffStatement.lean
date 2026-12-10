-- Prove2me | Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFromSpecStalkTopLeIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFromSpecStalkTopLeIffStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T16:58:44.116901+00:00
-- url     : https://prove2.me/theorems/30312f2e-fb1f-5e50-b5ff-555d01db10ec
-- title:
--   Sp Map From Spec Stalk Top Le Iff Statement
-- statement:
--   Definitions and structural lemmas for Sp Map From Spec Stalk Top Le Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpMapFromSpecStalkTopLeIffStatement.lean

import Mathlib
import Definitions.hex_63.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFromSpecStalkTopLeIff
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory


