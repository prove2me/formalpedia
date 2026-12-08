-- Prove2me | Definitions.hex_f5.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTensorPower
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTensorPower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T17:20:10.557251+00:00
-- url     : https://prove2.me/theorems/f58f98a9-8692-5ccb-9de6-0e7ced19bec5
-- title:
--   Herm Rep Tensor Power
-- statement:
--   Definitions and structural lemmas for Herm Rep Tensor Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepTensorPower.lean

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_A3oneOfFactSplitOfCountCont
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Theorems.hex_e0.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_powLine_a_f9bfe1b1482d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
namespace GlobalTheory.CompanionTheory.MPDict.PowRep
open GlobalTheory.CuspDim.IsoPow
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet (powLine powLine_a constLine)
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
end GlobalTheory.CompanionTheory.MPDict.PowRep


