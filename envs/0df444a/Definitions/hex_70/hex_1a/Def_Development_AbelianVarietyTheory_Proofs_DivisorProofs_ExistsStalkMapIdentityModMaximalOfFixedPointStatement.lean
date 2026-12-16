-- Prove2me | Definitions.hex_70.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkMapIdentityModMaximalOfFixedPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkMapIdentityModMaximalOfFixedPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:47:40.268663+00:00
-- url     : https://prove2.me/theorems/701a3a78-0b24-502d-b7e9-5fb0f7adad8a
-- title:
--   Exists Stalk Map Identity Mod Maximal Of Fixed Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Stalk Map Identity Mod Maximal Of Fixed Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStalkMapIdentityModMaximalOfFixedPointStatement.lean

import Mathlib
import Definitions.hex_52.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkMapIdentityModMaximalOfFixedPoint
import Definitions.hex_be.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrvEqSelf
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


