-- Prove2me | solution 1 for GlobalTheory.IterBochner.continuous_of_isLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:55:03.456625+00:00
-- url     : https://prove2.me/submissions/0de3d748-1def-489b-b73c-ba45e7a0835e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_3d.hex_c9.Thm_GlobalTheory_IterBochner_isLevi_inv
import Theorems.hex_b4.hex_e9.Thm_GlobalTheory_IterBochner_isTopologicalRing_AE
import Theorems.hex_2f.hex_d2.Thm_GlobalTheory_IterBochner_mat_eq_leviMat
import Theorems.hex_3b.hex_fe.Thm_GlobalTheory_IterBochner_continuous_leviMat
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_16.Thm_GlobalTheory_UnipCT_topFacts
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IterBochner
theorem _root_.solution {n₁ : ℕ} {W : Spc F E (n₁ + 2)} {W₁ : Spc F E n₁} (H : Plane E (n₁ + 2) n₁)
    (s t : Fin (n₁ + 2) → E) (u : Fin (n₁ + 2) → Fin n₁ → E)
    (hdec : ∀ j, Pi.single j (1 : E) = s j • H.x + H.ι *ᵥ u j + t j • H.y)
    (m : (AE F E)ˣ → UA σ W₁.J → UA σ W.J) (hm : ∀ l g, IsLevi H l g (m l g)) :
    Continuous fun p : (AE F E)ˣ × UA σ W₁.J => m p.1 p.2 := by
  haveI := (GlobalTheory.UnipCT.topFacts σ W₁.J).1
  have hM : Continuous fun p : (AE F E)ˣ × UA σ W₁.J => leviMat σ H s t u p.1 p.2 :=
    continuous_leviMat H s t u _ _ continuous_fst continuous_snd
  apply continuous_induced_rng.2
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : ∀ p : (AE F E)ˣ × UA σ W₁.J, ((m p.1 p.2).1 : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) (AE F E)) =
        leviMat σ H s t u p.1 p.2 := fun p => mat_eq_leviMat H s t u hdec p.1 p.2 _ (hm p.1 p.2)
    exact (continuous_congr fun p => (e p).symm).1 hM
  · have e : ∀ p : (AE F E)ˣ × UA σ W₁.J,
        ((((m p.1 p.2).1)⁻¹ : GL (Fin (n₁ + 2)) (AE F E)) : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) (AE F E)) =
        leviMat σ H s t u p.1⁻¹ p.2⁻¹ := fun p =>
      mat_eq_leviMat H s t u hdec p.1⁻¹ p.2⁻¹ _ (isLevi_inv H _ _ _ (hm p.1 p.2))
    haveI := isTopologicalRing_AE (F := F) (E := E)
    have i1 : Continuous fun p : (AE F E)ˣ × UA σ W₁.J => p.1⁻¹ := continuous_inv.comp continuous_fst
    have i2 : Continuous fun p : (AE F E)ˣ × UA σ W₁.J => p.2⁻¹ := continuous_inv.comp continuous_snd
    have i3 : Continuous fun p : (AE F E)ˣ × UA σ W₁.J => leviMat σ H s t u p.1⁻¹ p.2⁻¹ :=
      continuous_leviMat H s t u _ _ i1 i2
    exact (continuous_congr fun p => (e p).symm).1 i3
end GlobalTheory.IterBochner
