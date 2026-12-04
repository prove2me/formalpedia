-- Prove2me | Definitions.hex_03.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemSpanFormsOfMulMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemSpanFormsOfMulMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:40:15.15559+00:00
-- url     : https://prove2.me/theorems/03b1e779-f525-5595-b5e3-388fd544bce2
-- title:
--   Smul Mem Span Forms Of Mul Mem
-- statement:
--   Definitions and structural lemmas for Smul Mem Span Forms Of Mul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemSpanFormsOfMulMem.lean

import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.LogDR
set_option autoImplicit false
namespace GlobalTheory.LogDR
end GlobalTheory.LogDR


