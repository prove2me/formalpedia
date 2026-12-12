-- Prove2me | Definitions.hex_78.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerWedgeFrameChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerWedgeFrameChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:50.439103+00:00
-- url     : https://prove2.me/theorems/78a49b30-0a24-522d-8259-31e30d82f09d
-- title:
--   Log Kodaira Spencer Wedge Frame Change
-- statement:
--   Definitions and structural lemmas for Log Kodaira Spencer Wedge Frame Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogKodairaSpencerWedgeFrameChange.lean

import Mathlib
import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFrameApply
import Definitions.hex_dc.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormDerivationDetPairingChangeMatrixStatement
import Definitions.hex_07.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFrameChangeBalancedTensorsCmTypeStatement
import Definitions.hex_54.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointLogKodairaSpencerFrameChangeStatement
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
set_option autoImplicit false
noncomputable section


