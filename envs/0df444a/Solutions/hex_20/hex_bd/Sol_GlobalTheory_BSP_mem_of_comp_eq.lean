-- Prove2me | solution 1 for GlobalTheory.BSP.mem_of_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:28:03.796714+00:00
-- url     : https://prove2.me/submissions/9f9699f6-1a10-4993-9e25-09da79b16242

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_e6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanSingletonClosedOfBoundedTorsionStatement
import Definitions.hex_71.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNonZeroDivisorsOfInvertibleSpanSingletonStatement
import Definitions.hex_c3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomPowerSeriesOfRankOneImageStatement
import Definitions.hex_d3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesRingHomOfIsAdicCompleteStatement
import Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorLiftOfIsAdicCompleteStatement
import Definitions.hex_71.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorRingHomEqOfSubMemStatement
import Definitions.hex_4e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinHomOfUniformizerFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution {S A : Type} [CommRing S] [CommRing A] {I : Ideal A} (σ : S →+* A)
    (τ : S →+* A ⧸ I) (heq : (Ideal.Quotient.mk I).comp σ = τ) {E : S} (hE : τ E = 0) (a : S)
    (ha : a ∈ Ideal.span {E}) : σ a ∈ I := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, heq, map_mul, hE, mul_zero]
end GlobalTheory.BSP
