-- Prove2me | Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogVectorFieldMemMaxIdealSmulOfVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogVectorFieldMemMaxIdealSmulOfVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:19:44.199484+00:00
-- url     : https://prove2.me/theorems/5923f740-b10c-5cdd-9502-1be505bbd88c
-- title:
--   Log Vector Field Mem Max Ideal Smul Of Vanishing
-- statement:
--   Definitions and structural lemmas for Log Vector Field Mem Max Ideal Smul Of Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogVectorFieldMemMaxIdealSmulOfVanishing.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageOfClosedPoint
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Definitions.hex_c8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqLogDerivationExtendLocalizationAw
import Definitions.hex_67.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqOfLogDerivationExtendEq
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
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
namespace GlobalTheory.LogBack
section Algebra
open IsLocalRing GlobalTheory.LogDerProj GlobalTheory.LogBasis
end Algebra
section Geometry
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.LogBasis GlobalTheory.LogDerProj GlobalTheory.ZH.CrdCalc
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
end Geometry
end GlobalTheory.LogBack
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
open GlobalTheory.LocM GlobalTheory.PolFan ReciprocityTheory.AnForm.R
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartDer


