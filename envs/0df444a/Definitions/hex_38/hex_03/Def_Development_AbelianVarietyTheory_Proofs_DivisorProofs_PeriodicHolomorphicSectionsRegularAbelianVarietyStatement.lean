-- Prove2me | Definitions.hex_38.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicSectionsRegularAbelianVarietyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicSectionsRegularAbelianVarietyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:47.694398+00:00
-- url     : https://prove2.me/theorems/3803b805-e740-5cca-a0e6-52da211c51ee
-- title:
--   Periodic Holomorphic Sections Regular Abelian Variety Statement
-- statement:
--   Definitions and structural lemmas for Periodic Holomorphic Sections Regular Abelian Variety Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicHolomorphicSectionsRegularAbelianVarietyStatement.lean

import Mathlib
import Definitions.hex_ad.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicSectionsRegularAbelianVariety
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


