-- Prove2me | Definitions.hex_db.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHeatOperatorsAbelianLocus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHeatOperatorsAbelianLocus
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:23:46.984964+00:00
-- url     : https://prove2.me/theorems/db8326be-51ec-5d0b-b70c-f9c2eb5e81ac
-- title:
--   Exists Local Heat Operators Abelian Locus
-- statement:
--   Definitions and structural lemmas for Exists Local Heat Operators Abelian Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHeatOperatorsAbelianLocus.lean

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSSymmAbLocus
import Definitions.hex_cf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapDualMapCompEq
import Definitions.hex_c5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDlogAddCoboundaryAbLocus
import Definitions.hex_29.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeatV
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatV
open GlobalTheory.KS
end GlobalTheory.HeatV


