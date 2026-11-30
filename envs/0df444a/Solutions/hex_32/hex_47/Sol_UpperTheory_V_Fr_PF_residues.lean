-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.residues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:37:25.849961+00:00
-- url     : https://prove2.me/submissions/71588386-bf21-4f75-ba61-84e749392f1c

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Theorems.hex_c7.hex_a9.Thm_UpperTheory_V_Fr_PF_span_mul
import Theorems.hex_bd.hex_24.Thm_UpperTheory_V_Fr_PF_single_mem
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}
namespace UpperTheory.V.Fr.PF
theorem _root_.solution {k : Type} [Field k] [Algebra C k] (hinj : Function.Injective (algebraMap C K))
    (hE : ∀ i, Matrix.single i i (1 : K) ∈ Submodule.span C (Set.range r)) (χ : Fin n → G →* k)
    (ht : ∀ g, ∃ c, algebraMap C K c = (r g).trace ∧ algebraMap C k c = ∑ j, χ j g) (g₀ g₁ : G) (δ : Fin n → C)
    (hD : r g₀ - r g₁ = diagonal fun i => algebraMap C K (δ i))
    (hd : ∀ j, χ j g₀ - χ j g₁ = algebraMap C k (δ j)) (hδ : Function.Injective fun j => algebraMap C k (δ j)) :
    (∀ g i, ∃ c, algebraMap C K c = r g i i ∧ algebraMap C k c = χ i g) ∧
    ∀ i j, i ≠ j → ∀ x ∈ Submodule.span C (Set.range fun g => r g i j),
      ∀ y ∈ Submodule.span C (Set.range fun g => r g j i), ∃ c, algebraMap C K c = x * y ∧ algebraMap C k c = 0 := by
  let R : G →* Matrix (Fin n) (Fin n) K × (Fin n → k) := r.prod (MonoidHom.pi χ)
  let S := Submodule.span C (Set.range R)
  have hR : ∀ g, (r g, fun j => χ j g) ∈ S := fun g => Submodule.subset_span ⟨g, rfl⟩
  have htr : ∀ p ∈ S, ∃ c, algebraMap C K c = p.1.trace ∧ algebraMap C k c = ∑ j, p.2 j := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact ht g
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, by simp [h1, h3], by simp [h2, h4, Finset.sum_add_distrib]⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, by rw [map_mul, h1, Prod.smul_fst, trace_smul, Algebra.smul_def], by
        rw [map_mul, h2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Prod.smul_snd, Pi.smul_apply, Algebra.smul_def]⟩
  have hex : ∀ m ∈ Submodule.span C (Set.range r), ∃ a, (m, a) ∈ S := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact ⟨_, hR g⟩
    | zero => exact ⟨0, zero_mem S⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, add_mem ha hb⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, S.smul_mem c ha⟩
  have hχ : Function.Injective χ := fun i j h => hδ (by simp only [← hd, h])
  have huniq : ∀ a, ((0 : Matrix (Fin n) (Fin n) K), a) ∈ S → a = 0 := by
    intro a ha
    have hli := (linearIndependent_monoidHom G k).comp χ hχ
    funext j
    refine Fintype.linearIndependent_iff.1 hli a ?_ j
    funext g
    obtain ⟨c, h1, h2⟩ := htr _ (span_mul R ha (hR g))
    have hc : c = 0 := hinj (by simpa using h1)
    simpa [hc] using h2.symm
  have hES : ∀ i, (Matrix.single i i (1 : K), (Pi.single i 1 : Fin n → k)) ∈ S := by
    intro i
    obtain ⟨a, ha⟩ := hex _ (hE i)
    have h1 := sub_mem (span_mul R (sub_mem (hR g₀) (hR g₁)) ha) (S.smul_mem (δ i) ha)
    have h2 : (r g₀ - r g₁) * Matrix.single i i (1 : K) - δ i • Matrix.single i i (1 : K) = 0 := by
      rw [hD]
      ext a b
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.smul_apply, Algebra.smul_def, Matrix.single_apply,
        Matrix.zero_apply]
      split_ifs with h
      · rw [h.1, sub_self]
      · simp
    simp only [Prod.mk_sub_mk, Prod.mk_mul_mk, Prod.smul_mk, h2] at h1
    have h3 := huniq _ h1
    have h4 : ∀ j, j ≠ i → a j = 0 := fun j hj => by
      have h5 := congrFun h3 j
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, hd, Algebra.smul_def, Pi.zero_apply, ← sub_mul] at h5
      exact (mul_eq_zero.1 h5).resolve_left fun h => hj (hδ (sub_eq_zero.1 h))
    obtain ⟨c, h5, h6⟩ := htr _ ha
    have hc : c = 1 := hinj (by simpa using h5)
    rw [hc, map_one, Finset.sum_eq_single i (fun j _ hj => h4 j hj) (by simp)] at h6
    have h7 : a = Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]; exact h6.symm
      · rw [h4 j hj, Pi.single_eq_of_ne hj]
    rwa [h7] at ha
  refine ⟨fun g i => ?_, fun i j hij x hx y hy => ?_⟩
  · obtain ⟨c, h1, h2⟩ := htr _ (span_mul R (hES i) (hR g))
    refine ⟨c, ?_, ?_⟩
    · simpa [Matrix.trace_single_mul] using h1
    · simpa [Pi.single_apply] using h2
  · obtain ⟨a, ha⟩ := hex _ (single_mem hE hx)
    obtain ⟨b, hb⟩ := hex _ (single_mem hE hy)
    obtain ⟨c, h1, h2⟩ := htr _ (span_mul R (span_mul R (span_mul R (hES i) ha) (hES j)) hb)
    refine ⟨c, ?_, ?_⟩
    · simpa [Matrix.single_mul_single_same] using h1
    · simpa [Pi.single_apply, hij, hij.symm] using h2
end UpperTheory.V.Fr.PF
