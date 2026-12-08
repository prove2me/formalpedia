-- Prove2me | solution 1 for GlobalTheory.Petersson.lie_mem_withSmoothings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:41:10.24317+00:00
-- url     : https://prove2.me/submissions/b4f87fde-1c25-4d80-b188-38f4f308e893

import Mathlib
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Theorems.hex_b8.hex_af.Thm_GlobalTheory_Petersson_le_withSmoothings
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_61.hex_70.Thm_GlobalTheory_AutGrowth_isTest_dens
import Theorems.hex_e8.hex_00.Thm_GlobalTheory_AutGrowth_lieD_smoothing
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CuspRep.lie_apply



set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Petersson
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ω : HChar E} {φ ψ F : GA E a → ℂ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure]
open GlobalTheory.CuspQuot GlobalTheory.AutGrowth
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] {α β : Lie E a → ℂ}
namespace GlobalTheory.Petersson
theorem _root_.solution {π : CuspSub E a} (X : Lie E a) {φ : Sm E a} (h : φ ∈ withSmoothings π) :
    lie E a X φ ∈ withSmoothings π := by
  refine (sup_le (fun ψ hψ => le_withSmoothings π (π.stable (.lie X) ψ hψ)) (Submodule.span_le.2 ?_) :
    withSmoothings π ≤ (withSmoothings π).comap (lie E a X)) h
  rintro F ⟨f, ψ, hf, hψ, e⟩
  refine Submodule.mem_sup_right (Submodule.subset_span ⟨dens X f, ψ, isTest_dens X hf, hψ, funext fun g => ?_⟩)
  rw [CuspRep.lie_apply, e]
  exact lieD_smoothing volume hf ψ.2 X g
end GlobalTheory.Petersson
