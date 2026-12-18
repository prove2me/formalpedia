-- Prove2me | Definitions.hex_2b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLiftsToThetaSetupModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLiftsToThetaSetupModel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:47:45.615785+00:00
-- url     : https://prove2.me/theorems/2bccc71e-b408-52f0-9f1e-21938e0167f9
-- title:
--   Unitary Trait Lifts To Theta Setup Model
-- statement:
--   Definitions and structural lemmas for Unitary Trait Lifts To Theta Setup Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTraitLiftsToThetaSetupModel.lean

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_29.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPointStatement
import Definitions.hex_46.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLiftThetaSetupModelAfterExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
namespace GlobalTheory.UPoinc
end GlobalTheory.UPoinc


