-- Prove2me | Definitions.hex_73.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatSymbolMemMaximalIdealOfKodairaSpencerZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatSymbolMemMaximalIdealOfKodairaSpencerZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:35:38.827777+00:00
-- url     : https://prove2.me/theorems/73a94b6e-2d9e-5b83-b71c-5b47f064eadd
-- title:
--   Heat Symbol Mem Maximal Ideal Of Kodaira Spencer Zero
-- statement:
--   Definitions and structural lemmas for Heat Symbol Mem Maximal Ideal Of Kodaira Spencer Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatSymbolMemMaximalIdealOfKodairaSpencerZero.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_c6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerChangeOfTangentFrame
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerOfCommutingHeatOperatorsRaynaudStatement
import Definitions.hex_4d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTanAtGTv
import Definitions.hex_c5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBasisOfIntFrame
import Definitions.hex_2e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTangentBasisOfRaynaudBasisStatement
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUniqueOverChartAbelianLocusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KSZeroMod
end GlobalTheory.KSZeroMod


