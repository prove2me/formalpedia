-- Prove2me | Definitions.hex_17.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationVectorBundleAbelianPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationVectorBundleAbelianPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:30:07.306325+00:00
-- url     : https://prove2.me/theorems/1736ed9b-ce93-592d-8891-034df0c0745f
-- title:
--   Polarization Vector Bundle Abelian Pullback Statement
-- statement:
--   Definitions and structural lemmas for Polarization Vector Bundle Abelian Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationVectorBundleAbelianPullbackStatement.lean

import Mathlib
import Definitions.hex_d0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationVectorBundleAbelianPullback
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


