-- Prove2me | Definitions.hex_2f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamValTauAdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamValTauAdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:19:26.942759+00:00
-- url     : https://prove2.me/theorems/2f80a556-7059-5e3d-878a-f4f2aa1e5d28
-- title:
--   Lam Val Tau Add
-- statement:
--   Definitions and structural lemmas for Lam Val Tau Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LamValTauAdd.lean

import Mathlib
import Definitions.hex_a6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnifAfterFin
import Definitions.hex_9d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8invTranspose
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLaws
import Definitions.hex_b7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoValueOneZeroFirstFactor
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
section
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.LamRigid GlobalTheory.LamBiext
namespace GlobalTheory.MumfordE8Bimultiplicative
end GlobalTheory.MumfordE8Bimultiplicative
end
open GlobalTheory.Mum GlobalTheory.Mum.E8Ring
namespace GlobalTheory.MumfordE8Bimultiplicative
end GlobalTheory.MumfordE8Bimultiplicative


