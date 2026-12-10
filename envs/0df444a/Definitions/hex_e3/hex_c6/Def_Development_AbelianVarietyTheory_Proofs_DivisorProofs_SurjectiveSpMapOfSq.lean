-- Prove2me | Definitions.hex_e3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveSpMapOfSq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveSpMapOfSq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T08:43:47.265233+00:00
-- url     : https://prove2.me/theorems/e3c6151b-a3b1-5315-98bd-652f20af0a3a
-- title:
--   Surjective Sp Map Of Sq
-- statement:
--   Definitions and structural lemmas for Surjective Sp Map Of Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveSpMapOfSq.lean

import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt


