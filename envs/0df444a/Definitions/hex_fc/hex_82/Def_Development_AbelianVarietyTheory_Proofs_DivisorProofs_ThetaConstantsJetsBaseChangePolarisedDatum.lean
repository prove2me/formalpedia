-- Prove2me | Definitions.hex_fc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsBaseChangePolarisedDatum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsBaseChangePolarisedDatum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T19:05:21.417165+00:00
-- url     : https://prove2.me/theorems/fc824fe5-8f25-5666-8aca-1c551f4a8c27
-- title:
--   Theta Constants Jets Base Change Polarised Datum
-- statement:
--   Definitions and structural lemmas for Theta Constants Jets Base Change Polarised Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsJetsBaseChangePolarisedDatum.lean

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumBaseChangeThetaJets
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.MBLow.JetBCGen
open TrivSqZeroExt
end GlobalTheory.MBLow.JetBCGen
namespace GlobalTheory.MBLow.JetBCGen
open GlobalTheory.ThetaPtMove
end GlobalTheory.MBLow.JetBCGen
namespace GlobalTheory.MBLow.JetBCGen
open GlobalTheory.MBLow.JetBC
end GlobalTheory.MBLow.JetBCGen
namespace GlobalTheory.MBLow.JetBCGen
open GlobalTheory.MBLow.JetBC GlobalTheory.ThetaPtMove GlobalTheory.ConstFam GlobalTheory.GlobalLift
end GlobalTheory.MBLow.JetBCGen
namespace GlobalTheory.MBLow.JetBCGen
open TrivSqZeroExt
end GlobalTheory.MBLow.JetBCGen
namespace GlobalTheory.MBLow.JetBCGen
open GlobalTheory.MBLow.JetBC GlobalTheory.ThetaPtMove GlobalTheory.ConstFam GlobalTheory.GlobalLift GlobalTheory.ZH.ThetaData
end GlobalTheory.MBLow.JetBCGen
namespace GlobalTheory.MBLow.JetBCGen
open GlobalTheory.MBLow.JetBC GlobalTheory.ThetaPtMove GlobalTheory.ZH.ThetaData
end GlobalTheory.MBLow.JetBCGen


