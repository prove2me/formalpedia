-- Prove2me | Definitions.hex_96.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaWeightPartValueDependsTraitLabelsClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaWeightPartValueDependsTraitLabelsClass
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:56:36.562482+00:00
-- url     : https://prove2.me/theorems/96392523-33b6-56b4-9c95-8a2a5a35ae85
-- title:
--   Theta Weight Part Value Depends Trait Labels Class
-- statement:
--   Definitions and structural lemmas for Theta Weight Part Value Depends Trait Labels Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaWeightPartValueDependsTraitLabelsClass.lean

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
import Definitions.hex_8a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabOntoAndKer
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongModOfMkEq
import Definitions.hex_72.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupLabellingTransportGaloisConjugateStatement
import Definitions.hex_bf.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisAutConjugateFieldPointsCoverStatement
import Definitions.hex_33.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisPermutesWeightPartsUpToRootsStatement
import Definitions.hex_05.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartDependsOnLabelModStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.GSum
end GlobalTheory.Poinc.GSum


