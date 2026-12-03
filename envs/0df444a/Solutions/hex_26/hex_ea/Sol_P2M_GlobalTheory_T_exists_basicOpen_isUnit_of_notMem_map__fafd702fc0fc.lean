-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:14:11.134078+00:00
-- url     : https://prove2.me/submissions/2c28d34b-5449-403b-a6ad-28120e664e2f

import Mathlib
import Definitions.hex_cc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMap
import Mathlib
import Definitions.hex_42.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc : ∀ (S : Type) [CommRing S] (f₀ : S) (q : Ideal S), q.IsPrime → f₀ ∉ q → ∀ (J : Type) [Finite J] (m : J → Localization.Away f₀), (∀ i, m i ∉ Ideal.map (algebraMap S (Localization.Away f₀)) q) → ∃ f : S, f ∉ q ∧ ∃ φ : Localization.Away f₀ →ₐ[S] Localization.Away f, ∀ i, IsUnit (φ (m i)) := by
  intro S _ f₀ q hq hf₀ J _ m hm
  classical
  haveI : Fintype J := Fintype.ofFinite J
  have hsurj : ∀ i, ∃ p : S × Submonoid.powers f₀,
      m i * algebraMap S (Localization.Away f₀) p.2 = algebraMap S (Localization.Away f₀) p.1 :=
    fun i => IsLocalization.surj (Submonoid.powers f₀) (m i)
  choose p hp using hsurj
  have hpq : ∀ i, (p i).1 ∉ q := by
    intro i hi
    apply hm i
    have h1 : algebraMap S (Localization.Away f₀) (p i).1 ∈ Ideal.map (algebraMap S (Localization.Away f₀)) q :=
      Ideal.mem_map_of_mem _ hi
    rw [← hp i] at h1
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away f₀) (p i).2
    have : m i = (m i * algebraMap S (Localization.Away f₀) (p i).2) * ↑u⁻¹ := by
      rw [mul_assoc, ← hu, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ h1
  refine ⟨f₀ * ∏ i, (p i).1, ?_, ?_⟩
  · intro hmem
    rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem hq).mp hmem with h | h
    · exact hf₀ h
    · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp h
      exact hpq i hi
  · set f := f₀ * ∏ i, (p i).1 with hf
    have hunit : IsUnit (algebraMap S (Localization.Away f) f) := IsLocalization.Away.algebraMap_isUnit f
    have hf0 : IsUnit (algebraMap S (Localization.Away f) f₀) :=
      isUnit_of_dvd_unit (map_dvd _ ⟨∏ i, (p i).1, rfl⟩) hunit
    have hpow : ∀ y : Submonoid.powers f₀, IsUnit (algebraMap S (Localization.Away f) y) := by
      rintro ⟨y, k, rfl⟩
      simpa using hf0.pow k
    refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers f₀) (f := Algebra.ofId S (Localization.Away f)) hpow, ?_⟩
    intro i
    have h2 := congrArg (IsLocalization.liftAlgHom (M := Submonoid.powers f₀) (S := Localization.Away f₀)
      (f := Algebra.ofId S (Localization.Away f)) hpow) (hp i)
    simp only [map_mul, AlgHom.commutes] at h2
    have hai : IsUnit (algebraMap S (Localization.Away f) (p i).1) := by
      refine isUnit_of_dvd_unit (map_dvd _ ?_) hunit
      exact ⟨f₀ * ∏ j ∈ Finset.univ.erase i, (p j).1, by
        rw [hf, ← Finset.mul_prod_erase Finset.univ (fun j => (p j).1) (Finset.mem_univ i)]; ring⟩
    rw [← h2] at hai
    exact isUnit_of_mul_isUnit_left hai

alias «GlobalTheory».«T».«exists_basicOpen_isUnit_of_notMem_map'» := P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc

theorem solution : ∀ (S : Type) [CommRing S] (f₀ : S) (q : Ideal S), q.IsPrime → f₀ ∉ q → ∀ (J : Type) [Finite J] (m : J → Localization.Away f₀), (∀ i, m i ∉ Ideal.map (algebraMap S (Localization.Away f₀)) q) → ∃ f : S, f ∉ q ∧ ∃ φ : Localization.Away f₀ →ₐ[S] Localization.Away f, ∀ i, IsUnit (φ (m i)) :=
  P2M_GlobalTheory_T_exists_basicOpen_isUnit_of_notMem_map__fafd702fc0fc
