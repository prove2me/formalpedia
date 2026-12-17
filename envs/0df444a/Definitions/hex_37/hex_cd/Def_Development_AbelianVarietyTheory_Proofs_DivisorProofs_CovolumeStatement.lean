-- Prove2me | Definitions.hex_37.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:15:22.853504+00:00
-- url     : https://prove2.me/theorems/37cdbfd6-39cf-5512-b0a0-62c51b5278cf
-- title:
--   Covolume Statement
-- statement:
--   Definitions and structural lemmas for Covolume Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeStatement.lean

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_2e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousPolysTangentBasis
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
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.DetHT
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DetHT.Covol
open Matrix GlobalTheory.LineNorm
end GlobalTheory.DetHT.Covol


