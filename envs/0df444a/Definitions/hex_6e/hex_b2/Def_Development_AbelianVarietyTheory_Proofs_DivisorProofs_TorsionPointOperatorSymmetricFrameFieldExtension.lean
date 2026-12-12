-- Prove2me | Definitions.hex_6e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:16:08.127561+00:00
-- url     : https://prove2.me/theorems/6eb2bcf8-903a-56fb-a4c3-33b11e3a5c11
-- title:
--   Torsion Point Operator Symmetric Frame Field Extension
-- statement:
--   Definitions and structural lemmas for Torsion Point Operator Symmetric Frame Field Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointOperatorSymmetricFrameFieldExtension.lean

import Mathlib
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Desc
noncomputable section
namespace GlobalTheory.Mum.Desc
open GlobalTheory.FieldBaseChange
end GlobalTheory.Mum.Desc


