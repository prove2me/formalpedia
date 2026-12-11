-- Prove2me | Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassTorsionPointLocalScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassTorsionPointLocalScheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:47:22.605282+00:00
-- url     : https://prove2.me/theorems/1526e6a9-4f08-54b9-aa78-50a2e49a2093
-- title:
--   Exists Class Torsion Point Local Scheme
-- statement:
--   Definitions and structural lemmas for Exists Class Torsion Point Local Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassTorsionPointLocalScheme.lean

import Mathlib
import Definitions.hex_3f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGeometricGenericPointStalkOfFlatStatement
import Definitions.hex_61.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantGeometricGenericPointSpecDomainStatement
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFormallyUnramifiedOfEqAtClosedPointStatement
import Definitions.hex_59.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaCompOfIsGrpPullback
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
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
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelMod)
open MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Semi
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsSpec
end GlobalTheory.TorsSpec


