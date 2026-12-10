-- Prove2me | Definitions.hex_37.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeIsIsoOfMonoSameDimension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeIsIsoOfMonoSameDimension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:53:47.759815+00:00
-- url     : https://prove2.me/theorems/37d15b53-c850-53d6-8070-e4a9a6ac8c1f
-- title:
--   Abelian Scheme Is Iso Of Mono Same Dimension
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Is Iso Of Mono Same Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeIsIsoOfMonoSameDimension.lean

import Mathlib
import Definitions.hex_69.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfIsClosedImmersion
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbMonoIsoAny
open GlobalTheory.NearFibreIso GlobalTheory.DenseFibreIso
end GlobalTheory.AbMonoIsoAny


