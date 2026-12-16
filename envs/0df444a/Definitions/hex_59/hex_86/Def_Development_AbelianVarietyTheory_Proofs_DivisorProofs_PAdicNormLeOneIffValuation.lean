-- Prove2me | Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicNormLeOneIffValuation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:15:19.352752+00:00
-- url     : https://prove2.me/theorems/5986937d-6a6f-5c98-9562-e74723b58c96
-- title:
--   PAdic Norm Le One Iff Valuation
-- statement:
--   Definitions and structural lemmas for PAdic Norm Le One Iff Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicNormLeOneIffValuation.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
open scoped NNReal
namespace GlobalTheory.PlaceNorm
end GlobalTheory.PlaceNorm


