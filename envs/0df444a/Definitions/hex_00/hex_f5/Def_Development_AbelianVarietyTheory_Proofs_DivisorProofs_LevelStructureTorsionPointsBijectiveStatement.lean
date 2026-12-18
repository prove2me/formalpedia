-- Prove2me | Definitions.hex_00.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureTorsionPointsBijectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureTorsionPointsBijectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:09:58.21913+00:00
-- url     : https://prove2.me/theorems/00f5c60c-9e27-56ec-8422-00b9b4c6da7b
-- title:
--   Level Structure Torsion Points Bijective Statement
-- statement:
--   Definitions and structural lemmas for Level Structure Torsion Points Bijective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureTorsionPointsBijectiveStatement.lean

import Mathlib
import Definitions.hex_0e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureTorsionPointsBijective
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory


