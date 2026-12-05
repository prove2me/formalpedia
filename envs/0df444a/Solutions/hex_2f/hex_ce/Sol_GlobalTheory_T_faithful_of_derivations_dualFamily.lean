-- Prove2me | solution 1 for GlobalTheory.T.faithful_of_derivations_dualFamily
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:48.733435+00:00
-- url     : https://prove2.me/submissions/5a061f15-025f-4519-a1b8-0d111fc74747

import Mathlib
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamilyStatement
import Theorems.hex_c2.hex_60.Thm_GlobalTheory_DerivFaithful_exists_mem_filt
import Theorems.hex_9c.hex_e4.Thm_GlobalTheory_DerivFaithful_filt_vanish
import Theorems.hex_e4.hex_ec.Thm_GlobalTheory_DerivFaithful_pair_cons
import Theorems.hex_e3.hex_63.Thm_GlobalTheory_DerivFaithful_perm_sub_mem
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_DerivFaithful_testProd_mem_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GlobalTheory
namespace DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
section Pairing
variable [DecidableEq ι] (e : ι → U)
    (hcomm : ∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e))
    (π : U →ₐ[ℂ] Module.End ℂ A)
    (hder : ∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y)
    (χ : A →ₐ[ℂ] ℂ) (a : ι → A) (ha : ∀ k, χ (a k) = 0)
    (hδ : ∀ i k, χ (π (e i) (a k)) = if i = k then 1 else 0)
include hcomm hder ha hδ
lemma pair_ne_zero_iff : ∀ (w : List ι) (β : Multiset ι), w.length = Multiset.card β →
    (χ (π (wordProd e w) (testProd a β)) ≠ 0 ↔ (w : Multiset ι) = β) := by
  intro w
  induction w with
  | nil =>
    intro β hβ
    have : β = 0 := Multiset.card_eq_zero.mp hβ.symm
    subst this
    simp [wordProd, testProd]
  | cons k w ih =>
    intro β hβ
    rw [pair_cons e hcomm π hder χ a ha hδ k w β (by simpa using hβ)]
    by_cases hk : k ∈ β
    · have hcard : w.length = Multiset.card (β.erase k) := by
        rw [Multiset.card_erase_of_mem hk, Nat.pred_eq_sub_one]; simp at hβ; omega
      rw [mul_ne_zero_iff, ih _ hcard]
      have hcnt : (β.count k : ℂ) ≠ 0 := by exact_mod_cast (Multiset.count_ne_zero.mpr hk)
      simp only [hcnt, ne_eq, not_false_eq_true, true_and]
      rw [← Multiset.cons_coe]
      constructor
      · intro h; rw [h, Multiset.cons_erase hk]
      · intro h; rw [← h]; simp
    · have hcnt : β.count k = 0 := Multiset.count_eq_zero.mpr hk
      simp only [hcnt, Nat.cast_zero, zero_mul, ne_eq, not_true_eq_false, false_iff]
      intro h; apply hk; rw [← h]; simp
end Pairing
end DerivFaithful
end GlobalTheory
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GlobalTheory
namespace DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
section Pairing
variable [DecidableEq ι] (e : ι → U)
    (hcomm : ∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e))
    (π : U →ₐ[ℂ] Module.End ℂ A)
    (hder : ∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y)
    (χ : A →ₐ[ℂ] ℂ) (a : ι → A) (ha : ∀ k, χ (a k) = 0)
    (hδ : ∀ i k, χ (π (e i) (a k)) = if i = k then 1 else 0)
include hcomm hder ha hδ
lemma step_down [Fintype ι] (d : ℕ) (u : U)
    (hu : u ∈ filt e (d + 1)) (hz : ∀ x : A, χ (π u x) = 0) : u ∈ filt e d := by
  let W : Sym ι (d + 1) → U := fun s => wordProd e (s : Multiset ι).toList
  let G : Submodule ℂ U := Submodule.span ℂ (Set.range W)
  have hle : filt e (d + 1) ≤ filt e d ⊔ G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    rcases Nat.lt_or_ge l.length (d + 1) with h | h
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨l, by omega, rfl⟩)
    · have hl' : l.length = d + 1 := by omega
      let s : Sym ι (d + 1) := ⟨(l : Multiset ι), by simpa using hl'⟩
      have hp : l.Perm (s : Multiset ι).toList := by
        rw [← Multiset.coe_eq_coe, Multiset.coe_toList]; rfl
      have hdiff := perm_sub_mem e hcomm hp d (by omega)
      have e1 : wordProd e l = (wordProd e l - W s) + W s := by abel
      rw [e1]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
        (Submodule.mem_sup_right (Submodule.subset_span ⟨s, rfl⟩))
  obtain ⟨v, hv, t, ht, rfl⟩ := Submodule.mem_sup.mp (hle hu)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ht
  have hc : ∀ s0, c s0 = 0 := by
    intro s0
    have hx : testProd a (s0 : Multiset ι) ∈ (RingHom.ker χ) ^ (d + 1) := by
      have := testProd_mem_pow χ a ha (s0 : Multiset ι)
      rwa [show Multiset.card (s0 : Multiset ι) = d + 1 from s0.2] at this
    have h1 := hz (testProd a (s0 : Multiset ι))
    rw [map_add, LinearMap.add_apply, map_add, filt_vanish e π hder χ d v hv _ hx, zero_add] at h1
    rw [map_sum, LinearMap.sum_apply, map_sum] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [Finset.sum_eq_single s0] at h1
    · have hne := (pair_ne_zero_iff e hcomm π hder χ a ha hδ ((s0 : Multiset ι).toList) s0
        (by simp [s0.2])).mpr (by simp)
      exact (mul_eq_zero.mp h1).resolve_right hne
    · intro s _ hs
      have hiff := pair_ne_zero_iff e hcomm π hder χ a ha hδ ((s : Multiset ι).toList) s0
        (by simp [s.2, s0.2])
      have h0 : χ (π (W s) (testProd a s0)) = 0 := by
        by_contra hh
        exact hs (Sym.coe_injective (by simpa using hiff.mp hh))
      rw [h0, mul_zero]
    · simp
  simp [hc, hv]
end Pairing
end DerivFaithful
end GlobalTheory
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GlobalTheory
open DerivFaithful
theorem faithful_of_derivations_dual_family : ∀ (U A ι : Type) [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι] (e : ι → U), Algebra.adjoin ℂ (Set.range e) = ⊤ → (∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e)) → ∀ (π : U →ₐ[ℂ] Module.End ℂ A), (∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y) → ∀ (χ : A →ₐ[ℂ] ℂ) (a : ι → A), (∀ k, χ (a k) = 0) → (∀ i k, χ (π (e i) (a k)) = if i = k then 1 else 0) → ∀ u : U, (∀ x : A, χ (π u x) = 0) → u = 0 := by
  intro U A ι _ _ _ _ _ _ e hgen hcomm π hder χ a ha hδ u hu
  obtain ⟨d, hd⟩ := exists_mem_filt e hgen u
  have h0 : u ∈ filt e 0 := by
    induction d with
    | zero => exact hd
    | succ d ih => exact ih (step_down e hcomm π hder χ a ha hδ d u hd hu)
  have hle : filt e 0 ≤ Submodule.span ℂ {(1 : U)} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [wordProd]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hle h0)
  have := hu 1
  simp at this
  simp [this]
end GlobalTheory
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1000000
theorem solution : ∀ (U A ι : Type) [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι] (e : ι → U), Algebra.adjoin ℂ (Set.range e) = ⊤ → (∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e)) → ∀ (π : U →ₐ[ℂ] Module.End ℂ A), (∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y) → ∀ (χ : A →ₐ[ℂ] ℂ) (a : ι → A), (∀ k, χ (a k) = 0) → (∀ i k, χ (π (e i) (a k)) = if i = k then 1 else 0) → ∀ u : U, (∀ x : A, χ (π u x) = 0) → u = 0 := by
  first | exact @GlobalTheory.faithful_of_derivations_dual_family | exact GlobalTheory.faithful_of_derivations_dual_family | (intros; apply GlobalTheory.faithful_of_derivations_dual_family <;> assumption)
