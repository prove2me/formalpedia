-- Prove2me | Definitions.hex_b3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingExistsOfCubeTheoremStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingExistsOfCubeTheoremStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:31:54.182259+00:00
-- url     : https://prove2.me/theorems/b372ed47-7fba-5fba-8677-4c300155ce05
-- title:
--   Weil Pairing Exists Of Cube Theorem Statement
-- statement:
--   Definitions and structural lemmas for Weil Pairing Exists Of Cube Theorem Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingExistsOfCubeTheoremStatement.lean

import Mathlib
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingExistsOfCubeTheorem
import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory


