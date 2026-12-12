-- Prove2me | Definitions.hex_69.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedSymmetricOfSymmetricFieldExtensionPull
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedSymmetricOfSymmetricFieldExtensionPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:41:19.288983+00:00
-- url     : https://prove2.me/theorems/694ed184-6fad-5bb8-9906-35336d81e378
-- title:
--   Rigidified Symmetric Of Symmetric Field Extension Pull
-- statement:
--   Definitions and structural lemmas for Rigidified Symmetric Of Symmetric Field Extension Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedSymmetricOfSymmetricFieldExtensionPull.lean

import Mathlib
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_33.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RigidifiedSymmetricKernelTrivialDescendFieldExt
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
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
namespace GlobalTheory.Mum.GenDesc
end GlobalTheory.Mum.GenDesc


