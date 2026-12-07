-- Prove2me | solution 1 for GlobalTheory.ThK.DefCocompact.cocompact_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:11.053704+00:00
-- url     : https://prove2.me/submissions/b8c4ad80-311f-4e45-9a50-bae31d52f929

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicDoubleCosetFinite
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_79.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionTheoryAnisotropicCompactQuotient
import Theorems.hex_32.hex_b1.Thm_GlobalTheory_ThK_DefCocompact_aniso_of_smul
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_ThK_DefCocompact_isHermND_one_smul_map
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_da.hex_fd.Thm_GlobalTheory_CMImag_exists_imag_ne_zero
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_52.hex_69.Thm_GlobalTheory_ThK_DefDcoset_cocompact_of_aniso
import Theorems.hex_73.hex_25.Thm_GlobalTheory_ThK_SqIntHerm_isHermND_smul_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DefCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DefCocompact
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ →
    (∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' → min r s' = 0 →
      ∃ C : Set (UA σ X.J), IsCompact C ∧ ∀ g, ∃ γ ∈ ratU σ X.J, ∃ c ∈ C, g = γ * c) ∧
    ∀ (d r₁ s₁ : ℕ) (W : Spc F E d), W.IsSkew σ B r₁ s₁ → min r₁ s₁ = 0 → (∀ x, form σ W.J x x = 0 → x = 0) ∧
      ∃ C : Set (UA σ W.J), IsCompact C ∧ ∀ h, ∃ γ ∈ ratU σ W.J, ∃ c ∈ C, h = γ * c := by
  intro hKP F E _ _ _ _ _ σ B hB
  have hcm := hB.cm
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  refine ⟨fun n r s' X hX h0 => ?_, fun d r₁ s₁ W hW h0 => ?_⟩
  · exact GlobalTheory.ThK.DefDcoset.cocompact_of_aniso hKP.siegelSetUnitary hcm X.J one_ne_zero (isHermND_one_smul_map hX)
      (aniso_of_smul hcm X.J (B.emb w).1 1 (by rw [one_smul]; exact hX.sig w) h0)
  · have han := aniso_of_smul hcm W.J (B.emb w).1 Complex.I (hW.sig w) h0
    obtain ⟨c, hc, hσc⟩ := GlobalTheory.CMImag.exists_imag_ne_zero F E σ hcm
    exact ⟨han, GlobalTheory.ThK.DefDcoset.cocompact_of_aniso hKP.siegelSetUnitary hcm W.J hc
      (GlobalTheory.ThK.SqIntHerm.isHermND_smul_map F E σ B _ W _ _ hW c hc hσc) han⟩
end GlobalTheory.ThK.DefCocompact
