-- Prove2me | Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnramifiedExtensionGroupLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnramifiedExtensionGroupLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:26.406835+00:00
-- url     : https://prove2.me/theorems/a4744eab-8c59-5702-b6b6-057864450694
-- title:
--   Finite Unramified Extension Group Lift
-- statement:
--   Definitions and structural lemmas for Finite Unramified Extension Group Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnramifiedExtensionGroupLift.lean

import Mathlib
import Definitions.hex_f8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigLBCubical
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfMumfordBundleIsoUniversalStatement
import Definitions.hex_32.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleOfEtale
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PolBundleLoc
open GlobalTheory.PolRoot
end GlobalTheory.PolBundleLoc


