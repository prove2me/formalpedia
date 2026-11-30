-- Prove2me | solution 1 for UpperTheory.Cb.Kun.tensor_kunneth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:46:53.254213+00:00
-- url     : https://prove2.me/submissions/d22decbf-92d1-44af-a2dd-3b573de48051

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_a1.hex_e4.Thm_P2M_UpperTheory_Cb_Kun_Gr_ext__d07cda7f2ec2
import Theorems.hex_a6.hex_70.Thm_P2M_UpperTheory_Cb_Kun_Gr____f6eb0e76c58d
import Theorems.hex_37.hex_57.Thm_P2M_UpperTheory_Cb_Kun_Gr__d_52a682d9e261
import Theorems.hex_3a.hex_b9.Thm_UpperTheory_Cb_Kun_Gr_exists_contraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
namespace UpperTheory.Cb.Kun
theorem _root_.solution (G : Gr k V) (G' : Gr k W) (n : ℤ) (t : V ⊗[k] W) (ht : t ∈ Tn G G' n) (hD : Dt G G' t = 0) :
    ∃ s ∈ Tn G G' (n - 1), t - Dt G G' s ∈ Zn G G' n := by
  obtain ⟨e, h, de, ed, deh, hπ, eπ⟩ := G.exists_contraction
  obtain ⟨e', h', de', ed', deh', hπ', eπ'⟩ := G'.exists_contraction
  have hσ : ∀ a, h (G.σ a) = - G.σ (h a) := by
    intro a
    refine G.ext' (X := h ∘ₗ G.σ) (Y := -(G.σ ∘ₗ h)) (fun c a => ?_) a
    rcases c with _ | c
    · simp [G.zero]
    · simp only [LinearMap.comp_apply, LinearMap.neg_apply, G.σπ, map_zsmul, hπ, pow_succ]
      simp
  have eσ : ∀ a, e (G.σ a) = G.σ (e a) := by
    intro a
    refine G.ext' (X := e ∘ₗ G.σ) (Y := G.σ ∘ₗ e) (fun c a => ?_) a
    simp only [LinearMap.comp_apply, G.σπ, map_zsmul, eπ]
  let H : V ⊗[k] W →ₗ[k] V ⊗[k] W := TensorProduct.map h LinearMap.id + TensorProduct.map (G.σ ∘ₗ e) h'
  have key : (Dt G G') ∘ₗ H + H ∘ₗ (Dt G G') + TensorProduct.map e e' = LinearMap.id := by
    refine TensorProduct.ext' fun a b => ?_
    have e1 : a ⊗ₜ[k] b = (G.d (h a) + h (G.d a) + e a) ⊗ₜ[k] b := by rw [deh]
    have e2 : e a ⊗ₜ[k] b = e a ⊗ₜ[k] (G'.d (h' b) + h' (G'.d b) + e' b) := by rw [deh']
    have e3 : G.d (G.σ (e a)) = 0 := by
      have := G.σd (e a)
      rw [de, map_zero] at this
      exact neg_eq_zero.1 this.symm
    simp only [H, Dt, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
      e3, ed, eσ, hσ, G.σσ, map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul]
    rw [e1, TensorProduct.add_tmul, TensorProduct.add_tmul, e2, TensorProduct.tmul_add, TensorProduct.tmul_add]
    abel
  have hH : ∀ x ∈ Tn G G' n, H x ∈ Tn G G' (n - 1) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => H x ∈ Tn G G' (n - 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, b, p, q, hp, hq, hn, rfl⟩
      simp only [H, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
      refine add_mem ?_ ?_
      · rcases p with _ | p
        · have : a = 0 := by rw [← hp, G.zero]
          simp [this]
        · have h1 : h a = G.π p (h a) := by rw [← hπ, hp]
          refine Submodule.subset_span ⟨h a, b, p, q, ?_, hq, ?_, rfl⟩
          · exact h1.symm
          · push_cast at hn ⊢
            omega
      · rcases q with _ | q
        · have : b = 0 := by rw [← hq, G'.zero]
          simp [this]
        · have h1 : h' b = G'.π q (h' b) := by rw [← hπ', hq]
          have h2 : e a = G.π p (e a) := by rw [← eπ, hp]
          refine Submodule.subset_span ⟨G.σ (e a), h' b, p, q, ?_, h1.symm, ?_, rfl⟩
          · rw [h2, G.σπ, map_zsmul, G.idem]
          · push_cast at hn ⊢
            omega
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  refine ⟨H t, hH t ht, ?_⟩
  have h3 : t - Dt G G' (H t) = TensorProduct.map e e' t := by
    have := LinearMap.congr_fun key t
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hD, map_zero, add_zero] at this
    rw [sub_eq_iff_eq_add]
    rw [add_comm]
    exact this.symm
  rw [h3]
  refine Submodule.span_induction (p := fun x _ => TensorProduct.map e e' x ∈ Zn G G' n) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨a, b, p, q, hp, hq, hn, rfl⟩
    refine Submodule.subset_span ⟨e a, e' b, p, q, ?_, ?_, hn, de a, de' b, by simp⟩
    · rw [← eπ, hp]
    · rw [← eπ', hq]
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx
end UpperTheory.Cb.Kun
