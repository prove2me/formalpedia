-- Prove2me | solution 1 for GlobalTheory.PurFree.free_of_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:32:17.573013+00:00
-- url     : https://prove2.me/submissions/2db23208-175b-4b80-9a93-15cc68c10a5e

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed
import Theorems.hex_1a.hex_f2.Thm_GlobalTheory_PurFree_free_of_relations
import Theorems.hex_b0.hex_04.Thm_GlobalTheory_PurFree_relations_of_koszul
import Theorems.hex_03.hex_e3.Thm_GlobalTheory_PurFree_two_le_height_of_comap
import Theorems.hex_44.hex_90.Thm_GlobalTheory_PurFree_koszul_of_height
import Theorems.hex_3f.hex_91.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_of_isRegularLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree
namespace GlobalTheory.PurFree
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A] [Module.Finite R A] [FaithfulSMul R A], (((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R) → ringKrullDim R ≤ 2 → Module.Free R A := by
  intro R A _ _ _ _ _ _ _ _ _ _ hreg hdim
  classical
  haveI : IsRegularLocalRing R := (isRegularLocalRing_iff R).mpr hreg
  haveI : IsIntegrallyClosed R := (GlobalTheory.isDomain_and_isIntegrallyClosed_of_isRegularLocalRing R).2
  haveI : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
  haveI : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have hinj := FaithfulSMul.algebraMap_injective R A
  have hreg' : ∀ r : R, r ≠ 0 → ∀ v : A, r • v = 0 → v = 0 := by
    intro r hr v hv
    rw [Algebra.smul_def] at hv
    exact (mul_eq_zero.mp hv).resolve_left ((map_ne_zero_iff _ hinj).mpr hr)
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal R))
  have hn : s.card ≤ 2 := by
    have h1 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ 2 := hreg ▸ hdim
    rw [← hs] at h1
    exact_mod_cast h1
  have one : ∀ y : R, maximalIdeal R = Ideal.span {y} → Module.Free R A := by
    intro y hy
    have hym : y ∈ maximalIdeal R := hy ▸ Ideal.mem_span_singleton_self y
    refine free_of_relations (0 : R) y (zero_mem _) hym ?_
    intro n e _ a ha hai
    by_cases hy0 : y = 0
    · refine ⟨0, 0, by simp, by simp, ?_⟩
      funext i
      have := hai i
      rw [hy, hy0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at this
      simp [this]
    · have hc : ∀ i, ∃ c, a i = c * y := fun i => by
        have := hai i
        rw [hy, Ideal.mem_span_singleton'] at this
        obtain ⟨c, hc⟩ := this
        exact ⟨c, hc.symm⟩
      choose c hc using hc
      refine ⟨0, c, by simp, ?_, ?_⟩
      · apply hreg' y hy0
        rw [Finset.smul_sum, ← ha]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc i, smul_smul, mul_comm]
      · funext i
        simp [hc i, mul_comm]
  obtain h0 | h1 | h2 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  · refine one 0 ?_
    rw [← hspan, Finset.card_eq_zero.mp h0]
    simp
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
    refine one y ?_
    rw [← hspan]
    simp [Ideal.span]
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hm : maximalIdeal R = Ideal.span {x, y} := by
      rw [← hspan]
      simp [Ideal.span]
    have h2dim : ringKrullDim R = 2 := by
      rw [← hreg, ← hs, h2]
      rfl
    have hx0 : x ≠ 0 := by
      rintro rfl
      have hle := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton y)
      rw [Set.ncard_singleton] at hle
      have : Submodule.span R {y} = maximalIdeal R := by
        rw [hm]; simp [Ideal.span]
      rw [this, ← hs, h2] at hle
      omega
    have hxm : x ∈ maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
    have hym : y ∈ maximalIdeal R := hm ▸ Ideal.subset_span (by simp)
    refine free_of_relations x y hxm hym ?_
    intro n e he a ha hai
    exact relations_of_koszul x y
      (koszul_of_height R A x y hm hx0 fun P hP hc => two_le_height_of_comap R A h2dim P hP hc)
      n e he a ha (fun i => hm ▸ hai i)
end GlobalTheory.PurFree
