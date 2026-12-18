-- Prove2me | Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantFourierPartsBoundedClassMinimaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantFourierPartsBoundedClassMinimaStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:32:23.983492+00:00
-- url     : https://prove2.me/theorems/d4992d1f-581f-57a3-8b3a-5c96b386bc58
-- title:
--   Theta Constant Fourier Parts Bounded Class Minima Statement
-- statement:
--   Definitions and structural lemmas for Theta Constant Fourier Parts Bounded Class Minima Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantFourierPartsBoundedClassMinimaStatement.lean

import Mathlib
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantFourierPartsBoundedClassMinima
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


