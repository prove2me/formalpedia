-- Prove2me | Definitions.hex_d8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldExtendFunctionFieldDerivatioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldExtendFunctionFieldDerivatioStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T14:31:19.313483+00:00
-- url     : https://prove2.me/theorems/d895d8af-29a7-5ad7-80e2-f9a932e3a00e
-- title:
--   Exists Log Vector Field Extend Function Field Derivatio Statement
-- statement:
--   Definitions and structural lemmas for Exists Log Vector Field Extend Function Field Derivatio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldExtendFunctionFieldDerivatioStatement.lean

import Mathlib
import Definitions.hex_69.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldExtendFunctionFieldDerivatio
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPairDForm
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


