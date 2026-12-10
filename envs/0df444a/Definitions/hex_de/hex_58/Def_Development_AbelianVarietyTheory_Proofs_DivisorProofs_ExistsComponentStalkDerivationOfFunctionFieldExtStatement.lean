-- Prove2me | Definitions.hex_de.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentStalkDerivationOfFunctionFieldExtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentStalkDerivationOfFunctionFieldExtStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T16:52:15.7307+00:00
-- url     : https://prove2.me/theorems/de58e0c8-b2ef-57bd-8211-b5677f7d15ba
-- title:
--   Exists Component Stalk Derivation Of Function Field Ext Statement
-- statement:
--   Definitions and structural lemmas for Exists Component Stalk Derivation Of Function Field Ext Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComponentStalkDerivationOfFunctionFieldExtStatement.lean

import Mathlib
import Definitions.hex_fc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComponentStalkDerivationOfFunctionFieldExt
import Definitions.hex_d9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapCompStalkAlg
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


