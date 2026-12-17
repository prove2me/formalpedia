-- Prove2me | solution 1 for GlobalTheory.TorsionCommPairing.unitOn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:11:04.860756+00:00
-- url     : https://prove2.me/submissions/63c65940-c56d-4924-bcd0-2a0bd7e35f4b

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_ae.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilCommutatorPairingTorsionGeometricPoint
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBimultiplicativeWeilPairingTorsionAxes
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionCommPairing
open GlobalTheory.CechPic
namespace GlobalTheory.TorsionCommPairing
theorem _root_.solution {R : Type} [CommRing R] (a b : Rˣ) : unitOn (a * b) = unitOn a * unitOn b :=
  map_mul _ a b
end GlobalTheory.TorsionCommPairing
