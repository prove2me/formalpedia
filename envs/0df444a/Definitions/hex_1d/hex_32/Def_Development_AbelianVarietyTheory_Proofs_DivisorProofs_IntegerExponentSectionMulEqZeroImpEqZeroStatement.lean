-- Prove2me | Definitions.hex_1d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionMulEqZeroImpEqZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionMulEqZeroImpEqZeroStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T12:34:11.243486+00:00
-- url     : https://prove2.me/theorems/1d329c66-3458-553a-b59c-b934edb1821c
-- title:
--   Integer Exponent Section Mul Eq Zero Imp Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Integer Exponent Section Mul Eq Zero Imp Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegerExponentSectionMulEqZeroImpEqZeroStatement.lean

import Mathlib
import Definitions.hex_1f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionMulEqZeroImpEqZero
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep


