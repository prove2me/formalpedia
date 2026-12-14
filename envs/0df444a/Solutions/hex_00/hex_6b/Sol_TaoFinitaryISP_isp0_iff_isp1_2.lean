-- Prove2me | solution 2 for TaoFinitaryISP.isp0_iff_isp1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T08:45:19.196857+00:00
-- url     : https://prove2.me/submissions/39903a9c-c7d3-4daf-a27a-27d7a51b66ad

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

lemma exists_unit_of_ne_bot {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Submodule ℂ H} (hV : V ≠ ⊥) : ∃ v ∈ V, ‖v‖ = 1 := by
  obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).mp hV
  refine ⟨((‖x‖ : ℂ)⁻¹) • x, V.smul_mem _ hxV, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]

theorem hasOrthogonalOrbitPair_of_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (h : HasNontrivialClosedInvariant T) : HasOrthogonalOrbitPair T := by
  obtain ⟨V, hcl, hbot, htop, hinv⟩ := h
  have : CompleteSpace V := hcl.completeSpace_coe
  obtain ⟨v, hvV, hv⟩ := exists_unit_of_ne_bot hbot
  have hperp : Vᗮ ≠ ⊥ := fun h0 => htop (Submodule.orthogonal_eq_bot_iff.mp h0)
  obtain ⟨w, hwV, hw⟩ := exists_unit_of_ne_bot hperp
  refine ⟨v, w, hv, hw, fun n => ?_⟩
  have horb : (T ^ n) v ∈ V := by
    induction n with
    | zero => simpa using hvV
    | succ k ih => rw [pow_succ']; exact hinv _ ih
  exact Submodule.inner_right_of_mem_orthogonal horb hwV

theorem invariant_of_hasOrthogonalOrbitPair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    (h : HasOrthogonalOrbitPair T) : HasNontrivialClosedInvariant T := by
  obtain ⟨v, w, hv, hw, horth⟩ := h
  set S : Submodule ℂ H := Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) v) with hS
  set V : Submodule ℂ H := S.topologicalClosure
  have hSinv : S ≤ S.comap (T : H →ₗ[ℂ] H) := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show T ((T ^ n) v) ∈ S
    have hT : T ((T ^ n) v) = (T ^ (n + 1)) v := by rw [pow_succ']; rfl
    rw [hT]
    exact Submodule.subset_span ⟨n + 1, rfl⟩
  have hVinv : V ≤ V.comap (T : H →ₗ[ℂ] H) := by
    apply Submodule.topologicalClosure_minimal
    · exact hSinv.trans (Submodule.comap_mono S.le_topologicalClosure)
    · exact S.isClosed_topologicalClosure.preimage T.continuous
  have hvV : v ∈ V := S.le_topologicalClosure (Submodule.subset_span ⟨0, by simp⟩)
  have hVw : V ≤ (ℂ ∙ w)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [hS, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_eq_zero_symm.mp (horth n)
  refine ⟨V, S.isClosed_topologicalClosure, ?_, ?_, fun x hx => hVinv hx⟩
  · intro hb
    have : v = 0 := by simpa [hb] using hvV
    simp [this] at hv
  · intro ht
    have hwmem : w ∈ (ℂ ∙ w)ᗮ := hVw (ht ▸ Submodule.mem_top)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hwmem
    simp [hwmem] at hw

end TaoFinitaryISP

open TaoFinitaryISP in
theorem solution : ISP0 ↔ ISP1 := by
  constructor
  · intro h H _ _ _ hinf T
    exact hasOrthogonalOrbitPair_of_invariant T (h H hinf T)
  · intro h H _ _ _ hinf T
    exact invariant_of_hasOrthogonalOrbitPair T (h H hinf T)
