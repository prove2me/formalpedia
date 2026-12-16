-- Prove2me | Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechClassOfQuasiPeriodicHolomorphicCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechClassOfQuasiPeriodicHolomorphicCoverStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:16:03.694226+00:00
-- url     : https://prove2.me/theorems/313ec6da-4fa3-5c36-b8b3-e87220e5368c
-- title:
--   Exists Cech Class Of Quasi Periodic Holomorphic Cover Statement
-- statement:
--   Definitions and structural lemmas for Exists Cech Class Of Quasi Periodic Holomorphic Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechClassOfQuasiPeriodicHolomorphicCoverStatement.lean

import Mathlib
import Definitions.hex_7b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechClassOfQuasiPeriodicHolomorphicCover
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


