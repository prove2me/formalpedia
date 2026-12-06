-- Prove2me | Definitions.hex_41.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortSeriesBoundCoprimeTorsionMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortSeriesBoundCoprimeTorsionMulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:39:42.508326+00:00
-- url     : https://prove2.me/theorems/415e7d08-8880-513c-a6a6-397636826e12
-- title:
--   Short Series Bound Coprime Torsion Mul Statement
-- statement:
--   Definitions and structural lemmas for Short Series Bound Coprime Torsion Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortSeriesBoundCoprimeTorsionMulStatement.lean

import Mathlib
import Definitions.hex_49.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortSeriesBoundCoprimeTorsionMul
import Mathlib
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
noncomputable section


