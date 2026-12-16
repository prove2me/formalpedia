-- Prove2me | solution 1 for GlobalTheory.HCFGL.finiteDimensional_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:26:49.690383+00:00
-- url     : https://prove2.me/submissions/1149a5f0-4c24-4e78-8660-140fc2ea4e34

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMemStatement
import Definitions.hex_af.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunctionStatement
import Definitions.hex_ba.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsFixedLevelKtypesStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFormsSpanLevelStatement
import Definitions.hex_e8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessTotallyComplexGLProof
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a9.hex_0d.Thm_GlobalTheory_T_finiteDimensional_cuspForms_fixedLevel_Ktypes
import Theorems.hex_21.hex_37.Thm_GlobalTheory_T_finiteDimensional_forms_span_level
import Theorems.hex_0f.hex_e3.Thm_GlobalTheory_T_harishChandraFiniteFormsGL_single_char_span_mem
import Theorems.hex_c2.hex_69.Thm_GlobalTheory_T_harishChandra_uniform_smoothing_test_function


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
open GlobalTheory GlobalTheory.HCFGL
namespace GlobalTheory.HCFGL
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (ih : ∀ b < a, ∀ L : Subgroup (GL (Fin b) (Af E)), IsOpen (L : Set (GL (Fin b) (Af E))) →
      ∀ W : Submodule ℂ (Kinf E b → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E b) → ℂ), X.Finite →
      ∀ N : ℕ, FiniteDimensional ℂ (Submodule.span ℂ (formsGL E b L W X N)))
    (L : Subgroup (GL (Fin a) (Af E))) (hL : IsOpen (L : Set (GL (Fin a) (Af E))))
    (W : Submodule ℂ (Kinf E a → ℂ)) (hW : FiniteDimensional ℂ W) (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) :
    FiniteDimensional ℂ (Submodule.span ℂ (formsGL E a L W {χ} N)) := by
  obtain ⟨n, T, hT⟩ := GlobalTheory.T.finiteDimensional_forms_span_level E a ih L hL W hW χ N
  obtain ⟨α, hα, hrep⟩ := GlobalTheory.T.harishChandra_uniform_smoothing_test_function E a L hL W hW χ N (MeasureTheory.Measure.addHaar) inferInstance
  have hQ := GlobalTheory.T.finiteDimensional_cuspForms_fixedLevel_Ktypes E a L hL W hW χ N MeasureTheory.Measure.addHaar inferInstance α hα hrep
  set P := Submodule.span ℂ (formsGL E a L W {χ} N)
  set Q := Submodule.span ℂ {φ | φ ∈ formsGL E a L W {χ} N ∧ IsCuspidal φ.1}
  have h1 : (P.map T).FG := IsNoetherian.noetherian _
  have h2 : (P ⊓ LinearMap.ker T).FG := by
    have hle : P ⊓ LinearMap.ker T ≤ Q := by
      intro φ hφ
      have hS := GlobalTheory.T.harishChandraFiniteFormsGL_single_char_span_mem E a L W χ N φ hφ.1
      exact Submodule.subset_span ⟨hS, hT φ hS hφ.2⟩
    haveI := Submodule.finiteDimensional_of_le hle
    exact (Submodule.fg_iff_finiteDimensional _).2 inferInstance
  exact Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker T h1 h2)
end GlobalTheory.HCFGL
