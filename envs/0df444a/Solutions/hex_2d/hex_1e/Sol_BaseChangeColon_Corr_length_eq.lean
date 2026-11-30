-- Prove2me | solution 1 for BaseChangeColon.Corr.length_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:31:12.50314+00:00
-- url     : https://prove2.me/submissions/f340f3e7-c5df-4374-a680-5e20cd488985

import Mathlib
import Definitions.hex_df.hex_f1.Def_Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot
import Theorems.hex_27.hex_19.Thm_BaseChangeColon_Corr_length_self_eq
import Theorems.hex_1d.hex_d7.Thm_BaseChangeColon_Corr_length_loc_quot
import Theorems.hex_13.hex_8e.Thm_BaseChangeColon_Corr_key
import Theorems.hex_64.hex_cf.Thm_P2M_BaseChangeColon_Corr_key__c6d596aef223

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.Corr
variable {R R' : Type*} [CommRing R] [CommRing R'] {φ : R →+* R'} {P' : Ideal R'} {s : R}
namespace BaseChangeColon.Corr
theorem _root_.solution (h : ∀ r : R', ∃ (n : ℕ) (g : R), φ s ^ n * r - φ g ∈ P') (J : Ideal R)
    (hJ : P'.comap φ ≤ J) (W' : Ideal R') [hW' : W'.IsPrime] (W : Ideal R) [hW : W.IsPrime]
    (hWW : W = W'.comap φ) (hPW : P' ≤ W') (hs : φ s ∉ W') :
    Module.length (Localization.AtPrime W') (LocalizedModule W'.primeCompl (R' ⧸ (P' ⊔ J.map φ))) =
      Module.length (Localization.AtPrime W) (LocalizedModule W.primeCompl (R ⧸ J)) := by
  rw [length_loc_quot, length_loc_quot]
  have hmem : ∀ {x : R}, x ∈ W ↔ φ x ∈ W' := by
    intro x
    rw [hWW, Ideal.mem_comap]
  have hsW : s ∉ W := fun hh => hs (hmem.1 hh)
  have hspow : ∀ n : ℕ, φ s ^ n ∉ W' := fun n hh => hs (hW'.mem_of_pow_mem _ hh)
  let ψ : Localization.AtPrime W →+* Localization.AtPrime W' := Localization.localRingHom W W' φ hWW
  have hψ : ∀ x, ψ (algebraMap R _ x) = algebraMap R' _ (φ x) :=
    fun x => Localization.localRingHom_to_map W W' φ hWW x
  obtain ⟨I', hI'⟩ : ∃ I', I' = (P' ⊔ J.map φ).map (algebraMap R' (Localization.AtPrime W')) := ⟨_, rfl⟩
  have hPI : ∀ {x}, x ∈ P' → algebraMap R' (Localization.AtPrime W') x ∈ I' := by
    intro x hx
    rw [hI']
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left hx)
  let g := (Ideal.Quotient.mk I').comp ψ

  have hunit : ∀ t, t ∉ W' → ∃ u : Localization.AtPrime W, IsUnit u ∧
      g u = Ideal.Quotient.mk I' (algebraMap R' _ t) := by
    intro t ht
    obtain ⟨n, k, hk⟩ := h t
    have hkW : k ∉ W := by
      intro hh
      have h3 : φ s ^ n * t ∈ W' := by simpa using W'.add_mem (hPW hk) (hmem.1 hh)
      exact (hW'.mem_or_mem h3).elim (hspow n) ht
    have hsn : s ^ n ∈ W.primeCompl := W.primeCompl.pow_mem hsW n
    refine ⟨IsLocalization.mk' _ k ⟨s ^ n, hsn⟩,
      (IsLocalization.AtPrime.isUnit_mk'_iff _ W k _).2 hkW, ?_⟩
    have hu : IsUnit (g (algebraMap R (Localization.AtPrime W) (s ^ n))) :=
      (IsLocalization.map_units (Localization.AtPrime W) ⟨s ^ n, hsn⟩).map g
    refine hu.mul_left_cancel ?_
    rw [← map_mul, IsLocalization.mk'_spec' (Localization.AtPrime W) k ⟨s ^ n, hsn⟩]
    simp only [g, RingHom.comp_apply, hψ]
    rw [← map_mul, ← map_mul, eq_comm, Ideal.Quotient.eq, ← map_sub, map_pow]
    exact hPI hk
  have hall : ∀ r : R', ∃ u : Localization.AtPrime W,
      g u = Ideal.Quotient.mk I' (algebraMap R' _ r) := by
    intro r
    by_cases hr : r ∈ W'
    · have h1 : 1 + r ∉ W' := fun hh => hW'.ne_top ((Ideal.eq_top_iff_one _).2 (by
        simpa using W'.sub_mem hh hr))
      obtain ⟨u, -, hu⟩ := hunit _ h1
      refine ⟨u - 1, ?_⟩
      rw [map_sub, hu, map_one, map_add, map_add, map_one, map_one]
      ring
    · obtain ⟨u, -, hu⟩ := hunit _ hr
      exact ⟨u, hu⟩
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj W'.primeCompl x
    obtain ⟨a, ha⟩ := hall r
    obtain ⟨u, ⟨u, rfl⟩, hu⟩ := hunit t.1 t.2
    refine ⟨a * (u⁻¹ : (Localization.AtPrime W)ˣ), ?_⟩
    have hrt' : x * algebraMap R' (Localization.AtPrime W') t.1 = algebraMap R' _ r := hrt
    rw [map_mul, ha, ← hrt', map_mul, ← hu, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  have hgk : J.map (algebraMap R (Localization.AtPrime W)) = RingHom.ker g := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker]
      simp only [g, RingHom.comp_apply, hψ]
      rw [Ideal.Quotient.eq_zero_iff_mem, hI']
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))
    · intro x hx
      obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj W.primeCompl x
      have hrt' : x * algebraMap R (Localization.AtPrime W) t.1 = algebraMap R _ r := hrt
      have h1 : algebraMap R (Localization.AtPrime W) r ∈ RingHom.ker g := by
        rw [← hrt']
        exact Ideal.mul_mem_right _ _ hx
      rw [RingHom.mem_ker] at h1
      simp only [g, RingHom.comp_apply, hψ] at h1
      rw [Ideal.Quotient.eq_zero_iff_mem, hI',
        IsLocalization.algebraMap_mem_map_algebraMap_iff W'.primeCompl] at h1
      obtain ⟨t', ht', h2⟩ := h1
      obtain ⟨n, k, hk⟩ := h t'
      have hkW : k ∉ W := by
        intro hh
        have h3 : φ s ^ n * t' ∈ W' := by simpa using W'.add_mem (hPW hk) (hmem.1 hh)
        exact (hW'.mem_or_mem h3).elim (hspow n) ht'
      have h4 : φ (k * r) ∈ P' ⊔ J.map φ := by
        have := (P' ⊔ J.map φ).sub_mem ((P' ⊔ J.map φ).mul_mem_left (φ s ^ n) h2)
          ((P' ⊔ J.map φ).mul_mem_left (φ r) (Ideal.mem_sup_left hk))
        convert this using 1
        rw [map_mul]
        ring
      obtain ⟨m, hm⟩ := key' h J hJ h4
      have h5 : algebraMap R (Localization.AtPrime W) r ∈ J.map (algebraMap R (Localization.AtPrime W)) := by
        rw [IsLocalization.algebraMap_mem_map_algebraMap_iff W.primeCompl]
        exact ⟨s ^ m * k, W.primeCompl.mul_mem (W.primeCompl.pow_mem hsW m) hkW, by
          rw [mul_assoc]; exact hm⟩
      rw [← hrt'] at h5
      exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (Localization.AtPrime W) t)).1 h5
  have key := length_self_eq
    ((Ideal.quotEquivOfEq hgk).trans (RingHom.quotientKerEquivOfSurjective hg))
  rw [key, hI']
end BaseChangeColon.Corr
