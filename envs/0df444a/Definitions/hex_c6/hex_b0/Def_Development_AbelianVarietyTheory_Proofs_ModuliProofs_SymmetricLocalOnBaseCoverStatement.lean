-- Prove2me | Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymmetricLocalOnBaseCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymmetricLocalOnBaseCoverStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:28:33.244994+00:00
-- url     : https://prove2.me/theorems/c6b05730-6e34-441c-8b90-ad73b6b219ef
-- title:
--   Symmetric Local On Base Cover Statement
-- statement:
--   Definitions and structural lemmas for Symmetric Local On Base Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymmetricLocalOnBaseCoverStatement.lean

import Mathlib
import Definitions.hex_5d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymmetricLocalOnBaseCover
import Definitions.hex_42.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHom
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM


