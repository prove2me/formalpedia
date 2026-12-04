-- Prove2me | Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIsoStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:09:17.746157+00:00
-- url     : https://prove2.me/theorems/5bb1c7a7-cfcc-506a-9cbd-1063a3f83bbf
-- title:
--   Pushforward Hom Adjunction Iso Statement
-- statement:
--   Definitions and structural lemmas for Pushforward Hom Adjunction Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushforwardHomAdjunctionIsoStatement.lean

import Mathlib
import Definitions.hex_6b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIso
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory


