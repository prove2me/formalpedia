-- Prove2me | Definitions.hex_dc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantSchwartzMemSpanLatticeIndicators
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantSchwartzMemSpanLatticeIndicators
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:36.140157+00:00
-- url     : https://prove2.me/theorems/dc0f376b-be2d-5ee8-b735-f2993d1ecfb4
-- title:
--   Invariant Schwartz Mem Span Lattice Indicators
-- statement:
--   Definitions and structural lemmas for Invariant Schwartz Mem Span Lattice Indicators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantSchwartzMemSpanLatticeIndicators.lean

import Mathlib
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanIndicatorLowerSetsFinitePoset
import Definitions.hex_4a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGLOfSpanRangeEqLocalRing
import Definitions.hex_9a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
namespace GlobalTheory.GenUnr
variable {O : Type} [CommRing O]
noncomputable def red (I : Ideal O) (r : ℕ) : (Fin r → O) →ₗ[O] (Fin r → O ⧸ I) :=
  ((Ideal.Quotient.mkₐ O I).toLinearMap).compLeft (Fin r)
noncomputable def rowSpan {n r : ℕ} (I : Ideal O) (z : Matrix (Fin n) (Fin r) O) :
    Submodule O (Fin r → O ⧸ I) :=
  Submodule.span O (Set.range fun i => red I r (z i))
end GlobalTheory.GenUnr
namespace GlobalTheory.GenUnr
open Matrix
variable {O : Type} [CommRing O]
end GlobalTheory.GenUnr
namespace GlobalTheory.GenUnr
open Matrix
end GlobalTheory.GenUnr
namespace GlobalTheory.GenUnr
open Matrix
end GlobalTheory.GenUnr


