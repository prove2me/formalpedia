-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormOnto.norm_mod_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:26.279215+00:00
-- url     : https://prove2.me/submissions/ce7ea41c-e819-4b49-a9bb-78424325090a

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_CompanionTheory_NormOnto_mem_pull_iter
import Theorems.hex_e6.hex_1e.Thm_GlobalTheory_CompanionTheory_NormOnto_pull_iter_period
import Theorems.hex_45.hex_b5.Thm_GlobalTheory_CompanionTheory_NormOnto_pull_iter_max
import Theorems.hex_4e.hex_33.Thm_GlobalTheory_CompanionTheory_NormOnto_norm_fixed
import Theorems.hex_73.hex_c0.Thm_GlobalTheory_CompanionTheory_NormOnto_local_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
variable {B : Type*} [CommRing B]
namespace GlobalTheory.CompanionTheory.NormOnto
theorem _root_.solution [Finite B] (T : RingAut B) (ℓ : ℕ) (hℓ : 0 < ℓ) (hT : T ^ ℓ = 1)
    (n : ℕ) (x y : Fin n → B)
    (hxy : ∀ j < ℓ, ∑ i, x i * (T ^ j) (y i) = if j = 0 then 1 else 0)
    (a : B) (ha : IsUnit a) (hfix : T a = a) :
    ∃ c : Bˣ, ∀ m : Ideal B, m.IsMaximal → ∏ i ∈ range ℓ, (T ^ i) (c : B) - a ∈ m := by
  classical
  have hmul : ∀ (k i : ℕ) (I : Ideal B), (pull T)^[i * k] ((pull T)^[k] I) = (pull T)^[(i + 1) * k] I := by
    intro k i I
    rw [← Function.iterate_add_apply]
    congr 1
    ring
  let s : Setoid (Ideal B) :=
    { r := fun I J => ∃ i, (pull T)^[i] I = J
      iseqv :=
        { refl := fun I => ⟨0, rfl⟩
          symm := by
            rintro I J ⟨i, rfl⟩
            refine ⟨(ℓ - 1) * i, ?_⟩
            rw [hmul, Nat.sub_add_cancel hℓ]
            rw [Nat.mul_comm]
            exact Function.IsPeriodicPt.const_mul (pull_iter_period T ℓ hT I) i
          trans := by
            rintro I J K ⟨i, rfl⟩ ⟨j, rfl⟩
            exact ⟨j + i, Function.iterate_add_apply _ _ _ _⟩ } }
  let rep : Ideal B → Ideal B := fun I => (Quotient.mk s I).out
  have hrep : ∀ I, ∃ i, (pull T)^[i] (rep I) = I := fun I => Quotient.mk_out (s := s) I
  have hrep_eq : ∀ I J, (∃ i, (pull T)^[i] I = J) → rep I = rep J := by
    intro I J h
    have : Quotient.mk s I = Quotient.mk s J := Quotient.sound h
    simp only [rep, this]
  have hrr : ∀ I, rep (rep I) = rep I := by
    intro I
    obtain ⟨i, hi⟩ := hrep I
    exact hrep_eq _ _ ⟨i, hi⟩
  have hloc := fun (m : {I : Ideal B // I.IsMaximal}) =>
    local_step T ℓ hℓ hT n x y hxy a ha hfix m.1 m.2
  choose w hw hwc using hloc
  let W : {I : Ideal B // I.IsMaximal} → B := fun I => if rep I.1 = I.1 then w I else 1
  haveI : Finite (Ideal B) :=
    Finite.of_injective (fun I : Ideal B => (I : Set B)) SetLike.coe_injective
  have hco : Pairwise (Function.onFun IsCoprime fun I : {I : Ideal B // I.IsMaximal} => I.1) := by
    intro I J hIJ
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne I.2 J.2 (fun h => hIJ (Subtype.ext h))
  obtain ⟨c, hc⟩ := Ideal.exists_forall_sub_mem_ideal hco W
  have hcu : IsUnit c := by
    by_contra hnu
    obtain ⟨M, hM, hcM⟩ := exists_max_ideal_of_mem_nonunits hnu
    have h1 := hc ⟨M, hM⟩
    by_cases hr : rep M = M
    · have h2 : c - w ⟨M, hM⟩ ∈ M := by simpa [W, hr] using h1
      have h3 := M.sub_mem hcM h2
      rw [sub_sub_cancel] at h3
      exact hw ⟨M, hM⟩ h3
    · have h2 : c - 1 ∈ M := by simpa [W, hr] using h1
      have h3 := M.sub_mem hcM h2
      rw [sub_sub_cancel] at h3
      exact hM.ne_top ((Ideal.eq_top_iff_one _).2 h3)
  obtain ⟨cu, rfl⟩ := hcu
  refine ⟨cu, fun J hJ => ?_⟩
  obtain ⟨i0, hi0⟩ := hrep J
  set I := rep J with hI
  obtain ⟨i1, hi1⟩ : ∃ i, (pull T)^[i] J = I := s.symm ⟨i0, hi0⟩
  have hImax : I.IsMaximal := hi1 ▸ pull_iter_max T i1 J hJ
  have hII : rep I = I := hrr J
  have hmemI : ∏ i ∈ range ℓ, (T ^ i) (cu : B) - a ∈ I := by
    apply hwc ⟨I, hImax⟩
    · have h1 := hc ⟨I, hImax⟩
      simpa [W, hII] using h1
    · intro i hi
      have hmax' := pull_iter_max T i I hImax
      have hne : (pull T)^[i] I ≠ I := fun h =>
        hi (Function.IsPeriodicPt.minimalPeriod_dvd h)
      have hr : rep ((pull T)^[i] I) ≠ (pull T)^[i] I := by
        rw [← hrep_eq I _ ⟨i, rfl⟩, hII]
        exact hne.symm
      have h1 := hc ⟨_, hmax'⟩
      simpa [W, hr] using h1
  have hzfix : T (∏ i ∈ range ℓ, (T ^ i) (cu : B) - a) = ∏ i ∈ range ℓ, (T ^ i) (cu : B) - a := by
    rw [map_sub, norm_fixed T ℓ hℓ hT, hfix]
  have hz : ∀ k : ℕ, (T ^ k) (∏ i ∈ range ℓ, (T ^ i) (cu : B) - a) =
      ∏ i ∈ range ℓ, (T ^ i) (cu : B) - a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      show T ((T ^ k) _) = _
      rw [ih, hzfix]
  rw [← hi0, mem_pull_iter, hz]
  exact hmemI
end GlobalTheory.CompanionTheory.NormOnto
