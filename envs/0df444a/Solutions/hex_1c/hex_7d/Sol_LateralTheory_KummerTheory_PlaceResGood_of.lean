-- Prove2me | solution 1 for LateralTheory.KummerTheory.PlaceResGood_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:51:59.665629+00:00
-- url     : https://prove2.me/submissions/10270d60-0574-4aef-87af-f8a11459c24d

import Definitions.hex_3b.hex_3f.Def_Development_EtaleCohomology_KummerTheory_PlaceStepPf
import Definitions.hex_8f.hex_fb.Def_Development_EtaleCohomology_KummerTheory_PlaceResGoodPf
import Theorems.hex_04.hex_5a.Thm_LateralTheory_KummerTheory_good_sub_mem
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open IsLocalRing
open LateralTheory LateralTheory.KummerTheory
attribute [local instance] Ideal.Quotient.field
namespace LateralTheory.KummerTheory
theorem _root_.solution : PlaceResGood := by
  intro k K _ _ _ _ A hA y S hAS hS Q _ hQ
  let kS : k →+* S := (algebraMap k K).codRestrict S (fun c => hAS (hA.1 c))

  have stepA : ∀ a (ha : a ∈ A.toSubring), ∃ c : k, (⟨a, hAS ha⟩ : S) - kS c ∈ Q := by
    intro a ha
    obtain ⟨c, hc⟩ := good_sub_mem A hA a ha
    refine ⟨c, ?_⟩
    have := hQ (Ideal.mem_map_of_mem (Subring.inclusion hAS) hc)
    convert this using 1
    rfl

  let φ : k →+* S ⧸ Q := (Ideal.Quotient.mk Q).comp kS
  let _ : Algebra k (S ⧸ Q) := φ.toAlgebra
  have hSm : ∀ s, s ∈ Algebra.adjoin A.toSubring {y} → s ∈ S := fun s hs => by rw [hS]; exact hs
  let y' : S := ⟨y, hSm y (Algebra.subset_adjoin (Set.mem_singleton y))⟩
  have gen : ∀ s (hs : s ∈ Algebra.adjoin A.toSubring {y}),
      Ideal.Quotient.mk Q (⟨s, hSm s hs⟩ : S) ∈ Algebra.adjoin k {Ideal.Quotient.mk Q y'} := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    | algebraMap r =>
      obtain ⟨c, hc⟩ := stepA r.1 r.2
      have e : Ideal.Quotient.mk Q (⟨algebraMap A.toSubring K r, hSm _ (Subalgebra.algebraMap_mem _ r)⟩ : S)
          = algebraMap k (S ⧸ Q) c := by
        rw [← sub_eq_zero, ← Ideal.Quotient.mk_eq_mk]
        change Ideal.Quotient.mk Q _ - Ideal.Quotient.mk Q (kS c) = 0
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hc
      rw [e]; exact Subalgebra.algebraMap_mem _ c
    | add x z hx hz ihx ihz =>
      have : (⟨x + z, hSm _ (add_mem hx hz)⟩ : S) = ⟨x, hSm _ hx⟩ + ⟨z, hSm _ hz⟩ := rfl
      rw [this, map_add]; exact add_mem ihx ihz
    | mul x z hx hz ihx ihz =>
      have : (⟨x * z, hSm _ (mul_mem hx hz)⟩ : S) = ⟨x, hSm _ hx⟩ * ⟨z, hSm _ hz⟩ := rfl
      rw [this, map_mul]; exact mul_mem ihx ihz
  have top : Algebra.adjoin k {Ideal.Quotient.mk Q y'} = ⊤ := by
    refine eq_top_iff.mpr fun t _ => ?_
    obtain ⟨⟨s, hs⟩, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact gen s (by rw [hS] at hs; exact hs)
  have : Algebra.FiniteType k (S ⧸ Q) := ⟨⟨{Ideal.Quotient.mk Q y'}, by simpa using top⟩⟩
  have : Module.Finite k (S ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ Q)
  have surj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := S ⧸ Q)).2
  have stepS : ∀ s : S, ∃ c : k, s - kS c ∈ Q := by
    intro s
    obtain ⟨c, hc⟩ := surj (Ideal.Quotient.mk Q s)
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change Ideal.Quotient.mk Q s - φ c = 0
    rw [← hc]; exact sub_self _

  set B := LocalSubring.ofPrime S Q
  refine ⟨fun c => LocalSubring.le_ofPrime S Q (hAS (hA.1 c)), ?_⟩
  intro b hb
  let bb : B.toSubring := ⟨b, hb⟩
  obtain ⟨t, ht⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal Q B.toSubring).surjective
    (Ideal.Quotient.mk (maximalIdeal B.toSubring) bb)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨c, hc⟩ := stepS s
  refine ⟨c, ?_⟩
  by_cases h0 : b = algebraMap k K c
  · exact Or.inl h0
  right
  intro hinv
  have hmem : bb - algebraMap S B.toSubring (kS c) ∈ maximalIdeal B.toSubring := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← ht,
      IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk, ← map_sub, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_comap.mp (show s - kS c ∈ (maximalIdeal B.toSubring).comap (algebraMap S B.toSubring) by
      rw [← Ideal.under_def, IsLocalization.AtPrime.under_maximalIdeal B.toSubring Q]; exact hc)
  rw [mem_maximalIdeal, mem_nonunits_iff] at hmem
  apply hmem
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, ?_⟩
  ext
  change (b - algebraMap k K c) * (b - algebraMap k K c)⁻¹ = 1
  exact mul_inv_cancel₀ (sub_ne_zero.mpr h0)
end LateralTheory.KummerTheory
