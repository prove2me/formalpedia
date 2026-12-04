-- Prove2me | Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:11.583207+00:00
-- url     : https://prove2.me/theorems/bc0ff2de-ce2f-5453-981f-48bc02449ef7
-- title:
--   Cont Diff On Chart Schur Complement Extension
-- statement:
--   Definitions and structural lemmas for Cont Diff On Chart Schur Complement Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
namespace GlobalTheory.SchurExt.SmoothPart
section Calc
variable {K : Type} [NormedCommRing K] [NormedAlgebra ℝ K] [CompleteSpace K]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
end Calc
section Maps
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) {m r : ℕ}
end Maps
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {m r : ℕ}
end GlobalTheory.SchurExt.SmoothPart
namespace GlobalTheory.SchurExt
end GlobalTheory.SchurExt


