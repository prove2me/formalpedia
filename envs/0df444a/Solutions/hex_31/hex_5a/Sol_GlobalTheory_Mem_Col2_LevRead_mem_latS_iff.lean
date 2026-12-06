-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.mem_latS_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:44:18.342848+00:00
-- url     : https://prove2.me/submissions/71e58bfc-ffdb-45ce-b895-a039152c68dd

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_61.hex_79.Thm_GlobalTheory_Mem_Col2_LevRead_tmul_one_mem
import Theorems.hex_33.hex_7e.Thm_GlobalTheory_Mem_Col2_LevRead_one_tmul_mem
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_Mem_Col2_LevRead_valued_natCast
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_2c.hex_86.Thm_GlobalTheory_LocDict_one_tmul_mem
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_ThetaConj_CjF_add
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_44.Thm_GlobalTheory_ZH_RatModel_val_of_notMem
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {L : Submodule (𝓞 E) (Fin n → E)} {T : ℕ} (hT : (T : 𝓞 F) ∉ v.asIdeal)
    (h1 : ∀ x ∈ L, ∀ j, ∃ r : 𝓞 E, x j = r) (h2 : ∀ j, (Pi.single j (T : E) : Fin n → E) ∈ L)
    (y : Fin n → E ⊗[F] v.adicCompletion F) :
    y ∈ latS (F := F) (v.adicCompletion F) (intV E v) L ↔ ∀ b, y b ∈ intV E v := by
  classical
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      intro b
      obtain ⟨r, hr⟩ := h1 z hz b
      show inclE (F := F) (v.adicCompletion F) (z b) ∈ _
      rw [hr]
      exact tmul_one_mem v r
    | zero => exact fun _ => zero_mem _
    | add x y _ _ hx hy => exact fun b => add_mem (hx b) (hy b)
    | smul a x _ hx => exact fun b => mul_mem a.2 (hx b)
  · intro hy
    have hv : Valued.v (T : v.adicCompletion F) = 1 := by
      rw [valued_natCast]
      exact CharValCompare.val_of_notMem hT
    have h0 : (T : v.adicCompletion F) ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
    have hi : (T : v.adicCompletion F)⁻¹ ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv, inv_one]
    have e1 : (1 : E) ⊗ₜ[F] (T : v.adicCompletion F)⁻¹ * inclE (F := F) (v.adicCompletion F) (T : E) = 1 := by
      rw [map_natCast, ← map_natCast (Algebra.TensorProduct.includeRight (R := F) (A := E) (B := v.adicCompletion F))]
      show (1 : E) ⊗ₜ[F] _ * (1 : E) ⊗ₜ[F] _ = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ h0]
      rfl
    have e : y = ∑ j, (⟨_, mul_mem (hy j) (one_tmul_mem (E := E) v hi)⟩ : intV E v) •
        fun i => inclE (F := F) (v.adicCompletion F) ((Pi.single j (T : E) : Fin n → E) i) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · show _ = y i * _ * inclE (F := F) (v.adicCompletion F) ((Pi.single i (T : E) : Fin n → E) i)
        rw [Pi.single_eq_same, mul_assoc, e1, mul_one]
      · intro j _ hj
        show y j * _ * inclE (F := F) (v.adicCompletion F) ((Pi.single j (T : E) : Fin n → E) i) = 0
        rw [Pi.single_eq_of_ne hj.symm, map_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2 j, rfl⟩)
end GlobalTheory.Mem.Col2.LevRead
