-- Prove2me | Definitions.hex_31.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilLagrangianOfLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilLagrangianOfLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:49:26.573519+00:00
-- url     : https://prove2.me/theorems/31c6d9d6-30e0-5525-a147-7a698654ec1d
-- title:
--   Fil Lagrangian Of Local
-- statement:
--   Definitions and structural lemmas for Fil Lagrangian Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FilLagrangianOfLocal.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationOfOrthogonalPerfectPairing
import Definitions.hex_c3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationsOrthogonalLineBundlePairingProdu
import Definitions.hex_cc.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamLocallyFreeHodgeDegenerates
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HTLagr
end GlobalTheory.HTLagr


