-- Prove2me | Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsheafOfStructureTorsionQuotientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsheafOfStructureTorsionQuotientStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:04:41.074063+00:00
-- url     : https://prove2.me/theorems/e1c023f2-4a8d-50ac-888c-8d107f6f4301
-- title:
--   Subsheaf Of Structure Torsion Quotient Statement
-- statement:
--   Definitions and structural lemmas for Subsheaf Of Structure Torsion Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsheafOfStructureTorsionQuotientStatement.lean

import Mathlib
import Definitions.hex_00.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsheafOfStructureTorsionQuotient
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


