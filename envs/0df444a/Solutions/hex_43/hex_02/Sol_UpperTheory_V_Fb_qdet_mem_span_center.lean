-- Prove2me | solution 1 for UpperTheory.V.Fb.qdet_mem_span_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:40:29.068302+00:00
-- url     : https://prove2.me/submissions/c823a4a2-647f-4a94-bed6-6fbd19747529

import Definitions.hex_b5.hex_14.Def_Development_AutomorphicArithmetic_DivisorFrames_MemAdjoinGelfandSupOfCommuteGlGenerators
import Definitions.hex_a9.hex_92.Def_Development_AutomorphicArithmetic_DivisorFrames_GelfandElementMemAdjoinCapelliCoeffs
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Theorems.hex_17.hex_42.Thm_UpperTheory_V_Fb_map_qdet
import Theorems.hex_17.hex_c1.Thm_UpperTheory_V_Fb_glRel_map
import Theorems.hex_5c.hex_82.Thm_UpperTheory_V_Fb_exists_re_im
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2e.hex_4a.Thm_Formalism_REAL_qDetCentral
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.REAL
open scoped TensorProduct
namespace UpperTheory.V.Fb
variable {A ι : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
private theorem qdet_mem (S : Subalgebra ℂ A) (X : Fin n → Fin n → A) (h : ∀ a b, X a b ∈ S) (u : ℂ) :
    qdet X u ∈ S := by
  refine S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.list_prod_mem fun x hx => ?_)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  refine S.add_mem ?_ (h _ _)
  split_ifs
  · exact S.algebraMap_mem _
  · exact S.zero_mem
end UpperTheory.V.Fb
end

set_option autoImplicit false
open Formalism.REAL
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable {A ι : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
namespace UpperTheory.V.Fb
theorem _root_.solution [Algebra ℝ A] [IsScalarTower ℝ ℂ A] {B : Type} [Ring B] [Algebra ℝ B]
    (X : ι → Fin n → Fin n → B) (hX : ∀ i, GlRel (X i))
    (hc : ∀ i j, i ≠ j → ∀ a b c d, Commute (X i a b) (X j c d))
    (htop : Algebra.adjoin ℝ {x | ∃ i a b, x = X i a b} = ⊤) (ρ : B →ₐ[ℝ] A) (i : ι) (u : ℂ) :
    qdet (fun a b => ρ (X i a b)) u ∈ Submodule.span ℂ (ρ '' (Subalgebra.center ℝ B : Set B)) := by
  let j : B →ₐ[ℝ] ℂ ⊗[ℝ] B := Algebra.TensorProduct.includeRight
  let ψ : ℂ ⊗[ℝ] B →ₐ[ℂ] A := Algebra.TensorProduct.lift (Algebra.ofId ℂ A) ρ fun c x => Algebra.commutes c (ρ x)
  have hψ : ∀ c x, ψ (c ⊗ₜ x) = c • ρ x := fun c x =>
    (Algebra.TensorProduct.lift_tmul _ _ _ c x).trans (Algebra.smul_def c (ρ x)).symm
  set w := qdet (fun a b => j (X i a b)) u with hw
  have h1 : ∀ x : B, j x * w = w * j x := fun x => by
    have : Algebra.adjoin ℝ {x | ∃ i a b, x = X i a b} ≤ (Subalgebra.centralizer ℝ {w}).comap j := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨k, a, b, rfl⟩ _ rfl
      by_cases e : k = i
      · subst e
        exact qDetCentral _ n _ (glRel_map j (hX k)) u a b
      · refine (qdet_mem (Subalgebra.centralizer ℂ {j (X k a b)}) _ (fun c d => ?_) u _ rfl).symm
        rintro _ rfl
        exact (hc k i e a b c d).map j
    exact (this (htop ▸ Algebra.mem_top) w rfl).symm
  obtain ⟨p, hp, q, hq, e⟩ := exists_re_im w h1
  have h2 : ψ w = qdet (fun a b => ρ (X i a b)) u := by
    rw [hw, map_qdet]
    congr 1
    funext a b
    exact (hψ 1 _).trans (one_smul _ _)
  rw [← h2, e, map_add, hψ, hψ]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, rfl⟩))
end UpperTheory.V.Fb
