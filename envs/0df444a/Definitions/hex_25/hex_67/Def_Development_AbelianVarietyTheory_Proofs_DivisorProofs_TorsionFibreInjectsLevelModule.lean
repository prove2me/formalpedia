-- Prove2me | Definitions.hex_25.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreInjectsLevelModule
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFibreInjectsLevelModule
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:02:05.006853+00:00
-- url     : https://prove2.me/theorems/256774ff-4a93-5487-a4a8-b462150b17c4
-- title:
--   Torsion Fibre Injects Level Module
-- statement:
--   Definitions and structural lemmas for Torsion Fibre Injects Level Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFibreInjectsLevelModule.lean

import Definitions.hex_59.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaCompOfIsGrpPullback
import Definitions.hex_61.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassTorsionPointLocalSchemeStatement
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointClassMulEqAddStatement
import Definitions.hex_30.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointClassAtStalkSmulActionStatement
import Definitions.hex_6c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTorsionPointClassAtStalkEqStatement
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointClassImageEqLevelActionStatement
import Definitions.hex_74.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelSectionOfIdealTorsionAtGeometricPointStatement
import Definitions.hex_1b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSectionInjectiveAtGeometricPointStatement
import Definitions.hex_6e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSectionAddAtGeometricPointStatement
import Definitions.hex_60.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelSectionSmulAtGeometricPointStatement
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
open scoped CategoryTheory.Obj
attribute [local instance] CategoryTheory.Hom.group
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelMod)
open MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Semi
namespace GlobalTheory.TorsSpec
end GlobalTheory.TorsSpec
namespace GlobalTheory.EqvAct
end GlobalTheory.EqvAct


