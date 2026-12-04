-- Prove2me | Definitions.hex_71.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceEstimateScaledProductSpanLattice
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceEstimateScaledProductSpanLattice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:54:52.277476+00:00
-- url     : https://prove2.me/theorems/71b3de88-6396-52e4-9a45-53d67566dabe
-- title:
--   Trace Estimate Scaled Product Span Lattice
-- statement:
--   Definitions and structural lemmas for Trace Estimate Scaled Product Span Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceEstimateScaledProductSpanLattice.lean

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.TraceConjugationCover
open scoped BigOperators
def trBound {l : ℕ} [Fact l.Prime] {a m : ℕ} (t : Fin m → Finset (Matrix (Fin a) (Fin a) (Om l))) : ℝ :=
  ∑ k, ∑ x ∈ t k, ‖x.trace‖
end GlobalTheory.TraceConjugationCover
namespace GlobalTheory
end GlobalTheory
end


