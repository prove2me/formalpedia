-- Prove2me | solution 1 for GlobalTheory.FiniteColim.eventually_finite_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:58:52.411035+00:00
-- url     : https://prove2.me/submissions/26e0ba46-e81a-499a-9d5b-8db619d9c865

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
import Theorems.hex_25.hex_4d.Thm_GlobalTheory_FiniteColim_finite_of_relations
import Theorems.hex_d5.hex_6d.Thm_GlobalTheory_FiniteColim_exists_comb_of_bcPres_eq_zero
import Theorems.hex_fa.hex_67.Thm_GlobalTheory_FiniteColim_exists_stage_range
import Theorems.hex_22.hex_70.Thm_GlobalTheory_FiniteColim_exists_stage_zero
import Theorems.hex_27.hex_61.Thm_GlobalTheory_FiniteColim_map_aeval_X
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_TorsorColim_prodMapOf_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.prodMapOf_tmul



set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
namespace GlobalTheory.FiniteColim
theorem _root_.solution : ∀ (J : Type) [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (j : J) (A : Type) [CommRing A] [Algebra (F.obj j) A]
    [Algebra.FinitePresentation (F.obj j) A],
    (letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
      Module.Finite c.pt (c.pt ⊗[F.obj j] A)) →
    ∃ (k₀ : J) (f₀ : j ⟶ k₀), ∀ (k : J) (f : k₀ ⟶ k),
      letI : Algebra (F.obj j) (F.obj k) := (F.map (f₀ ≫ f)).hom.toAlgebra;
      Module.Finite (F.obj k) (F.obj k ⊗[F.obj j] A) := by
  intro J _ _ F c hc j A _ _ hfp hfin
  classical
  obtain ⟨n, φ, hφ, hfg⟩ := hfp.out
  obtain ⟨s, hs⟩ := hfg
  let rel : s → MvPolynomial (Fin n) (F.obj j) := fun x => x
  have hker : RingHom.ker φ = Ideal.span (Set.range rel) := by
    have : Set.range rel = (s : Set (MvPolynomial (Fin n) (F.obj j))) := by
      ext x; simp [rel]
    rw [this, hs]
    rfl
  letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  haveI : Algebra.IsIntegral c.pt (c.pt ⊗[F.obj j] A) := Algebra.IsIntegral.of_finite _ _
  have hint : ∀ i, IsIntegral c.pt (bcPres (S := c.pt) φ (X i)) :=
    fun i => Algebra.IsIntegral.isIntegral _
  choose p hpm hp0 using hint
  have hcomb : ∀ i, ∃ G : s → MvPolynomial (Fin n) c.pt,
      ∑ l, G l * MvPolynomial.map (algebraMap (F.obj j) c.pt) (rel l) =
        Polynomial.aeval (X i : MvPolynomial (Fin n) c.pt) (p i) := by
    intro i
    refine exists_comb_of_bcPres_eq_zero φ hφ rel hker _ ?_
    rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def]
    exact hp0 i
  choose G hG using hcomb
  let T : Finset c.pt := Finset.univ.biUnion (fun i => (p i).support.image (p i).coeff) ∪
    Finset.univ.biUnion (fun i => Finset.univ.biUnion (fun l => (G i l).coeffs))
  obtain ⟨k₁, f₁, hk₁⟩ := exists_stage_range hc j T
  have hlp : ∀ i, ∃ q : Polynomial (F.obj k₁), q.map (c.ι.app k₁).hom = p i ∧ q.Monic := by
    intro i
    have hl : p i ∈ Polynomial.lifts (c.ι.app k₁).hom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro m
      by_cases hm : m ∈ (p i).support
      · exact hk₁ _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
      · rw [Polynomial.notMem_support_iff.1 hm]; exact ⟨0, map_zero _⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hpm i)
    exact ⟨q, hq, hqm⟩
  choose q hq hqm using hlp
  have hlG : ∀ i l, ∃ H, MvPolynomial.map (c.ι.app k₁).hom H = G i l := by
    intro i l
    have : G i l ∈ Set.range (MvPolynomial.map (σ := Fin n) (c.ι.app k₁).hom) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro y hy
      exact hk₁ _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hy⟩⟩))
    exact this
  choose H hH using hlG
  let E : Fin n → MvPolynomial (Fin n) (F.obj k₁) := fun i =>
    Polynomial.aeval (X i) (q i) - ∑ l, H i l * MvPolynomial.map (F.map f₁).hom (rel l)
  have hE : ∀ i, MvPolynomial.map (c.ι.app k₁).hom (E i) = 0 := by
    intro i
    simp only [E, map_sub, map_sum, map_mul, map_aeval_X, hq, hH, MvPolynomial.map_map]
    rw [← CommRingCat.hom_comp, c.w f₁, sub_eq_zero, ← hG i]
    rfl
  let U : Finset (F.obj k₁) := Finset.univ.biUnion (fun i => (E i).coeffs)
  obtain ⟨k₂, g₂, hg₂⟩ := exists_stage_zero hc U (by
    intro x hx
    obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    have := congrArg (MvPolynomial.coeff m) (hE i)
    rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this)
  have hE2 : ∀ i, MvPolynomial.map (F.map g₂).hom (E i) = 0 := by
    intro i
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    by_cases hm : m ∈ (E i).support
    · exact hg₂ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        MvPolynomial.coeff_mem_coeffs _ (MvPolynomial.mem_support_iff.1 hm)⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  refine ⟨k₂, f₁ ≫ g₂, fun k f => ?_⟩
  letI : Algebra (F.obj j) (F.obj k) := (F.map ((f₁ ≫ g₂) ≫ f)).hom.toAlgebra
  have hrel : ∀ l, φ (rel l) = 0 := fun l =>
    (RingHom.mem_ker).1 (hker ▸ Ideal.subset_span ⟨l, rfl⟩ : rel l ∈ RingHom.ker φ)
  refine finite_of_relations φ hφ rel hrel (fun i => (q i).map (F.map (g₂ ≫ f)).hom)
    (fun i => (hqm i).map _) (fun i l => MvPolynomial.map (F.map (g₂ ≫ f)).hom (H i l)) (fun i => ?_)
  have halg : algebraMap (F.obj j) (F.obj k) = (F.map (g₂ ≫ f)).hom.comp (F.map f₁).hom := by
    change (F.map ((f₁ ≫ g₂) ≫ f)).hom = _
    rw [Category.assoc, Functor.map_comp, CommRingCat.hom_comp]
  have h3 : MvPolynomial.map (F.map (g₂ ≫ f)).hom (E i) = 0 := by
    rw [Functor.map_comp, CommRingCat.hom_comp, ← MvPolynomial.map_map, hE2, map_zero]
  simp only [E, map_sub, map_sum, map_mul, map_aeval_X, MvPolynomial.map_map, sub_eq_zero] at h3
  rw [halg]
  exact h3
end GlobalTheory.FiniteColim
