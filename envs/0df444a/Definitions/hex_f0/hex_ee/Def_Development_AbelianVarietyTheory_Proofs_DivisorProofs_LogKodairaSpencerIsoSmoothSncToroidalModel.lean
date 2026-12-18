-- Prove2me | Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerIsoSmoothSncToroidalModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerIsoSmoothSncToroidalModel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:08:18.883088+00:00
-- url     : https://prove2.me/theorems/f0eea806-a712-5605-b567-15d533f82b5c
-- title:
--   Log Kodaira Spencer Iso Smooth Snc Toroidal Model
-- statement:
--   Definitions and structural lemmas for Log Kodaira Spencer Iso Smooth Snc Toroidal Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogKodairaSpencerIsoSmoothSncToroidalModel.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveOfInjectiveModMaximal
import Definitions.hex_81.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerRegularFramedAffineStatement
import Definitions.hex_16.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidChartDualNumberDeformation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerInjectiveModMaximalIdealStatement
import Definitions.hex_15.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizedModuleRes
import Definitions.hex_2c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricBalancedTensorsFiniteProjectiveRankDimStatement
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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LogKSAssembly
end GlobalTheory.LogKSAssembly


