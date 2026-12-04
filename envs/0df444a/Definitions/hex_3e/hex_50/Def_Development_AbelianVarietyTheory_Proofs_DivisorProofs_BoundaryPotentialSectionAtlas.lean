-- Prove2me | Definitions.hex_3e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionAtlas
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionAtlas
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:54:51.732013+00:00
-- url     : https://prove2.me/theorems/3e508b41-92da-5ceb-95b9-0c15e9e3a1dc
-- title:
--   Boundary Potential Section Atlas
-- statement:
--   Definitions and structural lemmas for Boundary Potential Section Atlas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialSectionAtlas.lean

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_62.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotentialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O GlobalTheory.LogResCurv Filter Topology
open scoped ENNReal
namespace GlobalTheory.SNCCompBound
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
end GlobalTheory.SNCCompBound


