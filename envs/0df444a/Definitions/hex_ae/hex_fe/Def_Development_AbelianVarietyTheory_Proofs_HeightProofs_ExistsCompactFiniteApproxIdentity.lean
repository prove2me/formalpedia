-- Prove2me | Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:20:10.067314+00:00
-- url     : https://prove2.me/theorems/aefe7898-27a0-5adc-90f9-a225116b06d0
-- title:
--   Exists Compact Finite Approx Identity
-- statement:
--   Definitions and structural lemmas for Exists Compact Finite Approx Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCompactFiniteApproxIdentity.lean

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfOrthKfin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
noncomputable section
namespace GlobalTheory.KFinApprox
end GlobalTheory.KFinApprox


