-- Prove2me | Definitions.hex_cc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationPsiCoordEqUnitMulProdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationPsiCoordEqUnitMulProdStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:44:02.759144+00:00
-- url     : https://prove2.me/theorems/cc758010-52d6-537b-a29f-6c8dc48c9583
-- title:
--   Tensor Degeneration Psi Coord Eq Unit Mul Prod Statement
-- statement:
--   Definitions and structural lemmas for Tensor Degeneration Psi Coord Eq Unit Mul Prod Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDegenerationPsiCoordEqUnitMulProdStatement.lean

import Mathlib
import Definitions.hex_8c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationPsiCoordEqUnitMulProd
import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_fd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitTauCoordinateAddNsmulFirstVariable
import Definitions.hex_4b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefiningDegenerationDataTauCoordinateUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam


