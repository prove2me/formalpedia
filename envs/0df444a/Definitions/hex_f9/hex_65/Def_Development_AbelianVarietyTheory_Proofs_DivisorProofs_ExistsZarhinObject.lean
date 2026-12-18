-- Prove2me | Definitions.hex_f9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinObject
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinObject
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:13:45.194962+00:00
-- url     : https://prove2.me/theorems/f96591f7-98f4-50a9-9787-f50cf4d9a4b5
-- title:
--   Exists Zarhin Object
-- statement:
--   Definitions and structural lemmas for Exists Zarhin Object, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinObject.lean

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_dd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinData
import Definitions.hex_0a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinSymplecticTransferStatement
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinBundleRigidifiedSymmetricStatement
import Definitions.hex_42.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinBundlePrincipalStatement
import Definitions.hex_d9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderIsRingActionOnProductStatement
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderActionRosatiAdjointStatement
import Definitions.hex_03.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinLevelAdditiveKilledByLevelStatement
import Definitions.hex_2d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickLevelSymplecticGeometricPointsStatement
import Definitions.hex_f5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinProductRelationAlgebraicClausesStatement
import Definitions.hex_16.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinBundleIsomorphism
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
namespace GlobalTheory.ZarhinFam
end GlobalTheory.ZarhinFam


