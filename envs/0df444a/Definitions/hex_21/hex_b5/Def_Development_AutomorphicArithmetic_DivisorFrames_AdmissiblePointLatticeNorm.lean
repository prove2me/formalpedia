-- Prove2me | Definitions.hex_21.hex_b5.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointLatticeNorm
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointLatticeNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:52:06.27952+00:00
-- url     : https://prove2.me/theorems/21b5e42e-35fd-5610-aafb-59c68e57fe49
-- title:
--   Admissible Point Lattice Norm
-- statement:
--   Definitions and structural lemmas for Admissible Point Lattice Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdmissiblePointLatticeNorm.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_d0.hex_bf.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissiblePointDiscreteValuation
import Definitions.hex_0f.hex_45.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLevelAbelianMaps
import Definitions.hex_93.hex_01.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactTangent
import Definitions.hex_62.hex_e3.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleLevelMatch
import Definitions.hex_c1.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelUnfoldingMetric
import Definitions.hex_15.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelFlagCompactPoint
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_55.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedImmersionBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical
section
open GlobalTheory.ShFam.Pad.Pull GlobalTheory.LieMet MonObj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv actR)
attribute [local instance] Over.cartesianMonoidalCategory
end


