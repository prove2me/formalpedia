-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.locSpan_openInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:00:45.671331+00:00
-- url     : https://prove2.me/submissions/a23a2532-edb3-4a6e-9920-7a7c307d1edf

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_30.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanKernelSpanCuspFormRightInvariantOpen
import Theorems.hex_8b.hex_8b.Thm_GlobalTheory_JSW_MirSemi_OpenInv_rt_mem_openInv
import Theorems.hex_3f.hex_50.Thm_GlobalTheory_JSW_MirSemi_OpenInv_kerInf_mem_openInv
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_JSW_MirSemi_OpenInv_mem_openInv_of_mem
import Theorems.hex_35.hex_28.Thm_GlobalTheory_JSW_MirSemi_locSpan_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open GlobalTheory.JSW.MirSemi.OpenInv
namespace GlobalTheory.JSW.MirSemi
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (π : CuspSub E a) (φ : Sm E a), φ ∈ π.V →
    ∀ F ∈ GlobalTheory.JSW.MirSemi.locSpan S φ.1, ∃ U : Subgroup (GL (Fin a) (Af E)),
      IsOpen (U : Set (GL (Fin a) (Af E))) ∧ ∀ u ∈ U, ∀ g, F (g * finGL E a u) = F g := by
  intro E _ _ _ a S π φ hφ F hF
  have h := GlobalTheory.JSW.MirSemi.locSpan_le (V := openInv E a) (S := S) (mem_openInv_of_mem hφ)
    (fun F hF h _ => rt_mem_openInv hF h) (fun F hF X _ ν _ k γ _ => kerInf_mem_openInv hF ν k γ) hF
  exact ⟨invSub F, h, fun u hu g => hu g⟩
end GlobalTheory.JSW.MirSemi
