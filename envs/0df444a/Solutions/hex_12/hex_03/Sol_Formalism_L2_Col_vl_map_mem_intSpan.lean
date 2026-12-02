-- Prove2me | solution 1 for Formalism.L2.Col.vl_map_mem_intSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:32:03.411791+00:00
-- url     : https://prove2.me/submissions/aead7c84-687e-4eea-8670-67f0eadaffec

import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Theorems.hex_24.hex_98.Thm_Formalism_L2_Col_vl_algebraMap_mem_intW
import Theorems.hex_9c.hex_47.Thm_Formalism_L2_Col_vl_inv_mem_intW
import Theorems.hex_ee.hex_18.Thm_Formalism_L2_Col_vl_word_mem
import Theorems.hex_21.hex_a6.Thm_Formalism_L2_Col_vl_map_smul_ten
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_ea.Thm_Formalism_L2_DIV_lc_ne_zero_of_notMem
import Theorems.hex_81.hex_af.Thm_Formalism_L2_DIV_nb_delStd_eq
import Theorems.hex_3a.hex_dc.Thm_Formalism_L2_DIV_nb_osmul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {ι : Type} [Fintype ι] {n : ℕ} (s : K →+* ℂ)
include hval
namespace Formalism.L2.Col
theorem _root_.solution (w : Pl.Pl) (lam lam' : ι → DomWeight n) (hn : ∀ τ, (lam τ).natW = (lam' τ).natW)
    {G : Pol K ι n} (hG : G ∈ localization₂ (pw w).asIdeal (delStd K lam)) : MvPolynomial.map s G ∈ vlIntSpan s Pl w lam' := by
  obtain ⟨t, ht, htG⟩ := hG
  rw [nb_delStd_eq] at htG
  have key : ∀ H ∈ Submodule.span (𝓞 K) (nbGen fun τ => nbWord K (lam τ).natW), ∀ r ∈ intW Pl w,
      MvPolynomial.map s (r • H) ∈ vlIntSpan s Pl w lam' := by
    intro H hH
    induction hH using Submodule.span_induction with
    | mem H hH =>
      intro r hr
      obtain ⟨f, hf, rfl⟩ := hH
      choose fZ hfZ hfe using fun τ => vl_word_mem (lam τ) (lam' τ) (hn τ) (hf τ)
      refine AddSubgroup.subset_closure ⟨r, fZ, hr, hfZ, ?_⟩
      rw [← vl_map_smul_ten]
      congr 3
      funext τ
      exact (hfe τ).symm
    | zero =>
      intro r _
      rw [smul_zero, map_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro r hr
      rw [smul_add, map_add]
      exact add_mem (hx r hr) (hy r hr)
    | smul a x _ hx =>
      intro r hr
      have e : r • a • x = (r * algebraMap (𝓞 K) K a) • x := by rw [mul_smul, nb_osmul]
      show MvPolynomial.map s (r • a • x) ∈ vlIntSpan s Pl w lam'
      rw [e]
      exact hx _ (mul_mem hr (vl_algebraMap_mem_intW Pl pw hval w a))
  have h0 : algebraMap (𝓞 K) K t ≠ 0 := by
    intro h
    exact lc_ne_zero_of_notMem (pw w) ht (by exact_mod_cast (FaithfulSMul.algebraMap_injective (𝓞 K) K) (h.trans (map_zero _).symm))
  have e : G = (algebraMap (𝓞 K) K t)⁻¹ • (t • G) := by rw [nb_osmul, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [e]
  exact key _ htG _ (vl_inv_mem_intW Pl pw hval w ht)
end Formalism.L2.Col
