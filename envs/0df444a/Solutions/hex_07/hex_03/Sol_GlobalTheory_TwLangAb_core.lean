-- Prove2me | solution 1 for GlobalTheory.TwLangAb.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:05.888115+00:00
-- url     : https://prove2.me/submissions/e31a320b-7785-4109-a71d-a6c29c35f5ba

import Mathlib
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition
import Theorems.hex_52.hex_95.Thm_GlobalTheory_TwLangAb_finite_pow_preimage
import Theorems.hex_4a.hex_c1.Thm_GlobalTheory_TwLangAb_iterate_eq_mul_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwLangAb
namespace GlobalTheory.TwLangAb
theorem _root_.solution {M : Type*} [CommGroup M] (τ : M →* M) (r : ℕ) (hr : 0 < r) (hτr : ∀ z, (⇑τ)^[r] z = z)
    (U : Subgroup M) (hU : ∀ u ∈ U, τ u ∈ U) (G : Set M) (hG : G.Finite)
    (hgen : ∀ z : M, z ∈ Subgroup.closure (G ∪ (U : Set M))) (F : Set M) (hF : F.Finite) :
    ∃ S : Finset M, ∀ t : M, (∃ f ∈ F, ∃ u ∈ U, t⁻¹ * τ t = f * u) →
      ∃ b, τ b = b ∧ ∃ s ∈ S, ∃ u ∈ U, t = b * s * u := by
  let B := fixedSubgroup τ
  let K : Subgroup M := U ⊔ B
  let π : M →* M ⧸ K := QuotientGroup.mk' K
  have hUK : U ≤ K := le_sup_left
  have hBK : B ≤ K := le_sup_right
  haveI : Group.FG (M ⧸ K) := by
    refine Group.fg_iff.2 ⟨π '' G, ?_, hG.image _⟩
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K q
    refine Subgroup.closure_induction (p := fun x _ => π x ∈ Subgroup.closure (π '' G)) ?_ ?_ ?_ ?_ (hgen z)
    · intro x hx
      rcases hx with hx | hx
      · exact Subgroup.subset_closure ⟨x, hx, rfl⟩
      · have : π x = 1 := (QuotientGroup.eq_one_iff x).2 (hUK hx)
        rw [this]; exact one_mem _
    · rw [map_one]; exact one_mem _
    · intro x y _ _ hx hy
      rw [map_mul]; exact mul_mem hx hy
    · intro x _ hx
      rw [map_inv]; exact inv_mem hx
  let P : M → M := fun c => ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range i, (⇑τ)^[j] c
  have hPmul : ∀ a b, P (a * b) = P a * P b := by
    intro a b
    simp only [P, iterate_map_mul, Finset.prod_mul_distrib]
  have hit : ∀ j : ℕ, ∀ u ∈ U, (⇑τ)^[j] u ∈ U := by
    intro j
    induction j with
    | zero => intro u hu; exact hu
    | succ j ih => intro u hu; rw [Function.iterate_succ_apply']; exact hU _ (ih u hu)
  have hPU : ∀ u ∈ U, P u ∈ U := by
    intro u hu
    exact Subgroup.prod_mem _ fun i _ => Subgroup.prod_mem _ fun j _ => hit j u hu
  have key : ∀ t : M, π t ^ r = (π (P (t⁻¹ * τ t)))⁻¹ := by
    intro t
    let N := ∏ i ∈ Finset.range r, (⇑τ)^[i] t
    have hN : τ N = N := by
      have e1 : τ N = ∏ i ∈ Finset.range r, (⇑τ)^[i + 1] t := by
        simp only [N, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Function.iterate_succ_apply']
      have e2 := Finset.prod_range_succ (fun i => (⇑τ)^[i] t) r
      have e3 := Finset.prod_range_succ' (fun i => (⇑τ)^[i] t) r
      rw [hτr t] at e2
      rw [Function.iterate_zero_apply] at e3
      rw [e1]
      have := e3.symm.trans e2
      exact mul_right_cancel this
    have hNe : N = t ^ r * P (t⁻¹ * τ t) := by
      simp only [N, P]
      rw [Finset.prod_congr rfl fun i _ => iterate_eq_mul_prod τ t i, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_range]
    have hNK : π N = 1 := (QuotientGroup.eq_one_iff N).2 (hBK hN)
    rw [hNe, map_mul, map_pow] at hNK
    exact eq_inv_of_mul_eq_one_left hNK
  let T : Set (M ⧸ K) := (fun f => (π (P f))⁻¹) '' F
  have hX : {x : M ⧸ K | x ^ r ∈ T}.Finite := finite_pow_preimage r hr T (hF.image _)
  let σ := Function.surjInv (QuotientGroup.mk'_surjective K)
  refine ⟨hX.toFinset.image σ, ?_⟩
  rintro t ⟨f, hf, u, hu, hc⟩
  have hxT : π t ∈ {x : M ⧸ K | x ^ r ∈ T} := by
    show π t ^ r ∈ T
    refine ⟨f, hf, ?_⟩
    have h1 : π (P u) = 1 := (QuotientGroup.eq_one_iff _).2 (hUK (hPU u hu))
    show (π (P f))⁻¹ = π t ^ r
    rw [key t, hc, hPmul, map_mul, h1, mul_one]
  have hs : π (σ (π t)) = π t := Function.surjInv_eq _ _
  have hmem : (σ (π t))⁻¹ * t ∈ K := QuotientGroup.eq.mp hs
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hmem
  refine ⟨z, hz, σ (π t), Finset.mem_image.2 ⟨π t, hX.mem_toFinset.2 hxT, rfl⟩, y, hy, ?_⟩
  have e : σ (π t) * (y * z) = t := by rw [hyz, mul_inv_cancel_left]
  calc t = σ (π t) * (y * z) := e.symm
    _ = z * σ (π t) * y := by ac_rfl
end GlobalTheory.TwLangAb
