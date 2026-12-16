-- Prove2me | Definitions.hex_2f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidifiedSymmetricLineBundleGroupPullback
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidifiedSymmetricLineBundleGroupPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:42.436481+00:00
-- url     : https://prove2.me/theorems/2f43867e-c49d-5296-9582-26112b650eee
-- title:
--   Rigidified Symmetric Line Bundle Group Pullback
-- statement:
--   Definitions and structural lemmas for Rigidified Symmetric Line Bundle Group Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RigidifiedSymmetricLineBundleGroupPullback.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory.LN GlobalTheory
open scoped CategoryTheory.Obj
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RigSymBaseChange
end GlobalTheory.RigSymBaseChange


