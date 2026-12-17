-- Prove2me | Definitions.hex_3a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickLevelSymplecticGeometricPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickLevelSymplecticGeometricPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:58:41.842318+00:00
-- url     : https://prove2.me/theorems/3a3e8049-ce67-522a-8a6c-6d2ed32dfa10
-- title:
--   Zarhin Trick Level Symplectic Geometric Points
-- statement:
--   Definitions and structural lemmas for Zarhin Trick Level Symplectic Geometric Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinTrickLevelSymplecticGeometricPoints.lean

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_80.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinProductLevelStructureEqMkPointStatement
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinSymplecticTransferBijectiveModStatement
import Definitions.hex_1e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyBijectiveOnTorsionCoprimeDegreeStatement
import Definitions.hex_72.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinProductMkPointBasicFactsStatement
import Definitions.hex_2e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingDiagonalZarhinBundleEqZetaPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
noncomputable section
namespace GlobalTheory.ZarhinFam
end GlobalTheory.ZarhinFam


