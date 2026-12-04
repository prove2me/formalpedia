-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.SplitBase.exists_split_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:29.206255+00:00
-- url     : https://prove2.me/submissions/558c3476-55b3-4ef3-8aac-ca2b4b40a347

import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_bb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalTensorProductSwap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2e.hex_6c.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_split
import Theorems.hex_fb.hex_81.Thm_GlobalTheory_AdelicU_nonempty_algHom_of_not_isField
import Theorems.hex_9b.hex_27.Thm_GlobalTheory_AdelicU_splitAlgEquiv_sigR
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.SplitBase
namespace GlobalTheory.CompanionTheory.KFin.SplitBase
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}, IsCMExt F E σ → ∀ (v : HeightOneSpectrum (𝓞 F)), ¬ IsField (Fv F v ⊗[F] E) → ∃ φ : (Fv F v ⊗[F] E) ≃+* Fv F v × Fv F v, (∀ r, φ (sigR (Fv F v) σ r) = (φ r).swap) ∧ ∀ r, r ∈ intLoc F E v ↔ (φ r).1 ∈ v.adicCompletionIntegers F ∧ (φ r).2 ∈ v.adicCompletionIntegers F := by
  intro F E _ _ _ _ _ σ hcm v hnf
  obtain ⟨ψ⟩ := GlobalTheory.AdelicU.nonempty_algHom_of_not_isField (K := Fv F v) (A := Fv F v ⊗[F] E)
    (by rw [Module.finrank_baseChange, hcm.2.2.1]) hnf
  let τ : E →ₐ[F] Fv F v := (ψ.restrictScalars F).comp Algebra.TensorProduct.includeRight
  exact ⟨(GlobalTheory.AdelicU.splitAlgEquiv hcm τ).toRingEquiv, fun r => GlobalTheory.AdelicU.splitAlgEquiv_sigR hcm τ r,
    fun r => GlobalTheory.AdelicU.mem_intLoc_iff_split hcm τ⟩
end GlobalTheory.CompanionTheory.KFin.SplitBase
