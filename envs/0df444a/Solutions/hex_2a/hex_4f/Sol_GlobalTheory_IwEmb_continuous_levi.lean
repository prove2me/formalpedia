-- Prove2me | solution 1 for GlobalTheory.IwEmb.continuous_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:59:48.453122+00:00
-- url     : https://prove2.me/submissions/1dc2cded-295f-4b46-8cdf-9a091dde237e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_f5.hex_38.Thm_GlobalTheory_IwEmb_continuous_leviM
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_IwEmb_continuous_mat
import Theorems.hex_e4.hex_d1.Thm_GlobalTheory_IwEmb_continuous_matInv
import Theorems.hex_9e.hex_da.Thm_GlobalTheory_IwEmb_mat_levi_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_53.hex_9c.Thm_GlobalTheory_StdPar_continuous_mat
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_47.hex_be.Thm_GlobalTheory_UpqTopology_continuous_mat
import Theorems.hex_6c.hex_10.Thm_GlobalTheory_VolPairExists_continuous_mat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem Topology
variable {R0 A : Type} [CommRing R0] [CommRing A] [Algebra R0 A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A} {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}
namespace GlobalTheory.IwEmb
theorem _root_.solution (c : A →ₐ[R0] A) (hc : Continuous c) (J : Matrix (Fin (b + 2)) (Fin (b + 2)) A)
    (J₁ : Matrix (Fin b) (Fin b) A) (hQP : Q * frame x y ι = 1) (m : Aˣ → UG c J₁ → UG c J)
    (hm : ∀ l g₀, (m l g₀).1.1 *ᵥ x = l.1 • x ∧ (m l g₀).1.1 *ᵥ y = c (l⁻¹).1 • y ∧ (m l g₀).1.1 * ι = ι * g₀.1.1) :
    Continuous fun p : Aˣ × UG c J₁ => m p.1 p.2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · have : (Units.val ∘ fun p : Aˣ × UG c J₁ => (m p.1 p.2).1) =
        fun p => leviM x y ι Q p.2.1.1 p.1.1 (c (p.1⁻¹).1) := by
      funext p; exact (mat_levi_inv c J J₁ hQP m hm p.1 p.2).1
    rw [this]
    exact continuous_leviM ((continuous_mat c J₁).comp continuous_snd) (Units.continuous_val.comp continuous_fst)
      (hc.comp (Units.continuous_coe_inv.comp continuous_fst))
  · have : (fun p : Aˣ × UG c J₁ => (((m p.1 p.2).1)⁻¹ : GL (Fin (b + 2)) A).1) =
        fun p => leviM x y ι Q (p.2⁻¹).1.1 (p.1⁻¹).1 (c p.1.1) := by
      funext p; exact (mat_levi_inv c J J₁ hQP m hm p.1 p.2).2
    rw [this]
    exact continuous_leviM ((continuous_matInv c J₁).comp continuous_snd) (Units.continuous_coe_inv.comp continuous_fst)
      (hc.comp (Units.continuous_val.comp continuous_fst))
end GlobalTheory.IwEmb
