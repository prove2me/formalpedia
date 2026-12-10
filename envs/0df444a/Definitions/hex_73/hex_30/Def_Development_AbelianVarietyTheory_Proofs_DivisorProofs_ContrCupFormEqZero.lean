-- Prove2me | Definitions.hex_73.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContrCupFormEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContrCupFormEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T11:38:31.715206+00:00
-- url     : https://prove2.me/theorems/7330c0ce-3fd7-540f-86ce-9cc631259b3c
-- title:
--   Contr Cup Form Eq Zero
-- statement:
--   Definitions and structural lemmas for Contr Cup Form Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContrCupFormEqZero.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorContractionTwoCochainProductStatement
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
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt


