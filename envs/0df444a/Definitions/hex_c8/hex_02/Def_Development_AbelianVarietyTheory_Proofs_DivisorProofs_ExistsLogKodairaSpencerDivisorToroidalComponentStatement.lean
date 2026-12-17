-- Prove2me | Definitions.hex_c8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogKodairaSpencerDivisorToroidalComponentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogKodairaSpencerDivisorToroidalComponentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:55:27.815682+00:00
-- url     : https://prove2.me/theorems/c80225f0-cd6f-5c1e-a402-b48f9a7a89d6
-- title:
--   Exists Log Kodaira Spencer Divisor Toroidal Component Statement
-- statement:
--   Definitions and structural lemmas for Exists Log Kodaira Spencer Divisor Toroidal Component Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogKodairaSpencerDivisorToroidalComponentStatement.lean

import Mathlib
import Definitions.hex_80.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogKodairaSpencerDivisorToroidalComponent
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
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


