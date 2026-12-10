-- Prove2me | solution 1 for Formalism.L2.Ker.md_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T11:48:47.966583+00:00
-- url     : https://prove2.me/submissions/667ea6da-4680-4e88-80c7-13feac9d9945

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Definitions.hex_13.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures
import Theorems.hex_d7.hex_cf.Thm_Formalism_L2_Ker_md_mem_Rm
import Theorems.hex_11.hex_cf.Thm_Formalism_L2_Ker_md_inj
import Theorems.hex_07.hex_6e.Thm_Formalism_L2_Ker_md_fac_off
import Theorems.hex_fa.hex_92.Thm_Formalism_L2_Ker_md_fac_bad
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_1d.hex_da.Thm_Formalism_L2_Ker_hecke_character_product_formula
import Theorems.hex_38.hex_d3.Thm_Formalism_L2_Ker_ml_zFac_support
import Theorems.hex_4e.hex_c0.Thm_Formalism_L2_Ker_twist_product_formula
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {G : ChGlob X R.m}
namespace Formalism.L2.Ker
theorem _root_.solution (hX : X.AbelianUnramifiedExtensionConditions) (hPr : Pr.Ok) (hsel : IsSel X sel) (hg : XiOffG Pr (mu : Chr X.F X.E X.K)) (hT : LawTies W Ch sel mu cst G)
    (i : ℕ) (hi : i < R.m) (x : X.Eˣ) :
    G.σ₀ ((∏ᶠ v, zFac sel (rowSG Pr sel mu) (mUof Ch mu i) ((x : X.E) / star (x : X.E)) v) *
      ∏ P : rowSG Pr sel mu, muAtT Ch sel mu cst i P ((x : X.E) / star (x : X.E))) = (((G.mu0 ⟨i, hi⟩).inf x : ℂˣ) : ℂ) := by
  obtain ⟨eta, hTd⟩ := hT.2.2.1
  have hχ := hTd.mu0 ⟨i, hi⟩
  have hz0 : (x : X.E) / star (x : X.E) ≠ 0 := div_ne_zero x.ne_zero (star_ne_zero.2 x.ne_zero)
  have ha0 : ((Pr.g 0 * Pr.g 1 : ℕ) : 𝓞 X.E) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (hPr.g_prime 0).ne_zero (hPr.g_prime 1).ne_zero
  have hH := hecke_character_product_formula X.F X.E (G.mu0 ⟨i, hi⟩) (divs ((Pr.g 0 * Pr.g 1 : ℕ) : 𝓞 X.E)) (fun P hP => hχ.unr P (fun i' h => hP ((mem_divs ha0 P).2 (by
    push_cast
    fin_cases i'
    · exact Ideal.mul_mem_right _ _ h
    · exact Ideal.mul_mem_left _ _ h)))) x
  have hXi := twist_product_formula X.F X.E X.K S mu x
  set f : HeightOneSpectrum (𝓞 X.F) → ℂˣ := fun v => (muLam G.σ₀ (G.mu0 ⟨i, hi⟩) (mu : Chr X.F X.E X.K) v x)⁻¹ with hf
  have hXi' : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 X.F) => Units.map G.σ₀.toMonoidHom (lamX (mu : Chr X.F X.E X.K) v x)).Finite := by
    refine hXi.1.subset fun v hv h => hv ?_
    show Units.map G.σ₀.toMonoidHom (lamX (mu : Chr X.F X.E X.K) v x) = 1
    rw [show lamX (mu : Chr X.F X.E X.K) v x = 1 from h, map_one]
  have hftot : ∏ᶠ v, f v = (G.mu0 ⟨i, hi⟩).inf x := by
    rw [hf, finprod_inv_distrib]
    have : (fun v => muLam G.σ₀ (G.mu0 ⟨i, hi⟩) (mu : Chr X.F X.E X.K) v x) =
        fun v => lamH (F := X.F) (G.mu0 ⟨i, hi⟩) v x * Units.map G.σ₀.toMonoidHom (lamX (mu : Chr X.F X.E X.K) v x) := rfl
    rw [this, finprod_mul_distrib hH.1 hXi', hH.2, ← MonoidHom.map_finprod _ hXi.1, hXi.2, map_one, mul_one, inv_inv]
  have hfs : (Function.mulSupport f).Finite := by
    refine (hH.1.union hXi').subset fun v hv => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    apply hv
    have h1 : lamH (F := X.F) (G.mu0 ⟨i, hi⟩) v x = 1 := by
      by_contra h; exact hc.1 h
    have h2 : Units.map G.σ₀.toMonoidHom (lamX (mu : Chr X.F X.E X.K) v x) = 1 := by
      by_contra h; exact hc.2 h
    show (lamH (F := X.F) (G.mu0 ⟨i, hi⟩) v x * Units.map G.σ₀.toMonoidHom (lamX (mu : Chr X.F X.E X.K) v x))⁻¹ = 1
    rw [h1, h2, one_mul, inv_one]
  set g : HeightOneSpectrum (𝓞 X.F) → ℂˣ := fun v => if v ∈ RmOf Pr sel mu then 1 else f v with hgd
  set h : HeightOneSpectrum (𝓞 X.F) → ℂˣ := fun v => if v ∈ RmOf Pr sel mu then f v else 1 with hhd
  have hgs : (Function.mulSupport g).Finite := hfs.subset fun v hv hc => hv (by
    show (if v ∈ RmOf Pr sel mu then 1 else f v) = 1
    rw [show f v = 1 from hc, ite_self])
  have hhs : (Function.mulSupport h).Finite := hfs.subset fun v hv hc => hv (by
    show (if v ∈ RmOf Pr sel mu then f v else 1) = 1
    rw [show f v = 1 from hc, ite_self])
  have hsplit : ∏ᶠ v, f v = (∏ᶠ v, g v) * ∏ᶠ v, h v := by
    rw [← finprod_mul_distrib hgs hhs]
    refine finprod_congr fun v => ?_
    show f v = (if v ∈ RmOf Pr sel mu then 1 else f v) * (if v ∈ RmOf Pr sel mu then f v else 1)
    by_cases hv : v ∈ RmOf Pr sel mu
    · rw [if_pos hv, if_pos hv, one_mul]
    · rw [if_neg hv, if_neg hv, mul_one]
  have e1 : G.σ₀ (∏ᶠ v, zFac sel (rowSG Pr sel mu) (mUof Ch mu i) ((x : X.E) / star (x : X.E)) v) = ((∏ᶠ v, g v : ℂˣ) : ℂ) := by
    have a1 := MonoidHom.map_finprod (G.σ₀ : X.K →* ℂ) (ml_zFac_support hsel (rowSG Pr sel mu) (mUof Ch mu i) _ hz0)
    have a2 := MonoidHom.map_finprod (Units.coeHom ℂ) hgs
    refine a1.trans (Eq.trans ?_ a2.symm)
    refine finprod_congr fun v => ?_
    show G.σ₀ (zFac sel (rowSG Pr sel mu) (mUof Ch mu i) ((x : X.E) / star (x : X.E)) v) = (((if v ∈ RmOf Pr sel mu then 1 else f v : ℂˣ)) : ℂ)
    by_cases hv : v ∈ RmOf Pr sel mu
    · rw [if_pos hv]
      unfold zFac
      rw [if_pos (show ∃ P ∈ rowSG Pr sel mu, P.asIdeal.under (𝓞 X.F) = v.asIdeal from hv), map_one, Units.val_one]
    · rw [if_neg hv]
      exact md_fac_off Ch hX hPr hsel hTd i hi x hv
  have e2 : G.σ₀ (∏ P : rowSG Pr sel mu, muAtT Ch sel mu cst i P ((x : X.E) / star (x : X.E))) = ((∏ᶠ v, h v : ℂˣ) : ℂ) := by
    have hsub : Function.mulSupport h ⊆ ↑((rowSG Pr sel mu).image fun P => P.under (𝓞 X.F)) := by
      intro v hv
      by_contra hc
      apply hv
      show (if v ∈ RmOf Pr sel mu then f v else 1) = 1
      rw [if_neg]
      rintro ⟨P, hP, hPv⟩
      apply hc
      rw [Finset.coe_image]
      exact ⟨P, hP, HeightOneSpectrum.ext hPv⟩
    have ecs := Finset.prod_coe_sort (rowSG Pr sel mu) (fun P => h (P.under (𝓞 X.F)))
    rw [finprod_eq_prod_of_mulSupport_subset h hsub, Finset.prod_image (fun P hP P' hP' hh =>
      (md_inj hX.ok hPr hsel hg hP' hP (congrArg HeightOneSpectrum.asIdeal hh))), ← ecs, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun P _ => ?_
    show _ = (((if P.1.under (𝓞 X.F) ∈ RmOf Pr sel mu then f (P.1.under (𝓞 X.F)) else 1 : ℂˣ)) : ℂ)
    rw [if_pos (md_mem_Rm P.2 rfl)]
    exact md_fac_bad hX.ok hPr hsel hg hT i hi P rfl x
  rw [map_mul, e1, e2, ← Units.val_mul, ← hsplit, hftot]
end Formalism.L2.Ker
