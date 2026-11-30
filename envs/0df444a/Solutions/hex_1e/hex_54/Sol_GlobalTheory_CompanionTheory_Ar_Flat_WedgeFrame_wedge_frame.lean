-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:15:56.971923+00:00
-- url     : https://prove2.me/submissions/5bcb12ad-5ec4-4677-91ca-87fa98ae0d50

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
import Theorems.hex_c8.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_rows
import Theorems.hex_fb.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_ne_zero
import Theorems.hex_8a.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_exists_unit_wedge
import Theorems.hex_b3.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_update_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
namespace GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
theorem _root_.solution : ∀ (Ω E : Type) [Field Ω] [AddCommGroup E] [Module Ω E] (R : Subring Ω)
    [IsLocalRing R] (A : Submodule R E) (p : ℕ) (v : Fin p → E) (α : Ω),
    LinearIndependent Ω v → (∀ y ∈ A, y ∈ Submodule.span Ω (Set.range v)) → α ≠ 0 →
    Submodule.span R {w : ⋀[Ω]^p E | ∃ b : Fin p → E, (∀ i, b i ∈ A) ∧
      w = exteriorPower.ιMulti Ω p b} = Submodule.span R {α • exteriorPower.ιMulti Ω p v} →
    ∃ P : Matrix (Fin p) (Fin p) Ω, LinearIndependent Ω (fun i => ∑ j, P i j • v j) ∧
      A = Submodule.span R (Set.range fun i => ∑ j, P i j • v j) ∧
      ∃ c : Ω, c ∈ R ∧ c⁻¹ ∈ R ∧ c ≠ 0 ∧ P.det = c * α := by
  intro Ω E _ _ _ R _ A p v α hv hA hα H
  have hιv := wedge_ne_zero v hv
  have hω : α • exteriorPower.ιMulti Ω p v ≠ 0 := smul_ne_zero hα hιv
  obtain ⟨b, r, hb, hu, hιb⟩ := exists_unit_wedge R A p _ hω H
  obtain ⟨u, rfl⟩ := hu
  have hc0 : ((u : R) : Ω) ≠ 0 := by
    intro h0
    exact u.ne_zero (Subtype.ext h0)
  have hcinv : ((u : R) : Ω)⁻¹ = (((u⁻¹ : Rˣ) : R) : Ω) := by
    have h : ((u : R) : Ω) * (((u⁻¹ : Rˣ) : R) : Ω) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    exact (eq_inv_of_mul_eq_one_right h).symm
  have hιb0 : exteriorPower.ιMulti Ω p b ≠ 0 := by
    rw [hιb]; exact smul_ne_zero hc0 hω
  have hbli : LinearIndependent Ω b := by
    by_contra hnot
    exact hιb0 (AlternatingMap.map_linearDependent _ _ hnot)
  have hex : ∀ i, ∃ c : Fin p → Ω, ∑ j, c j • v j = b i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hA _ (hb i))
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin p) (Fin p) Ω, ∀ i, ∑ j, P i j • v j = b i :=
    ⟨Matrix.of fun i => (hex i).choose, fun i => (hex i).choose_spec⟩
  have hPb : (fun i => ∑ j, P i j • v j) = b := funext hP
  have hdet : P.det = ((u : R) : Ω) * α := by
    have h1 := wedge_rows P v
    rw [hPb, hιb, smul_smul] at h1
    exact (smul_left_injective Ω hιv h1).symm
  refine ⟨P, ?_, ?_, (u : R), (u : R).2, hcinv ▸ ((u⁻¹ : Rˣ) : R).2, hc0, hdet⟩
  · rw [hPb]; exact hbli
  · rw [hPb]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · intro y hy
      have hspan : Submodule.span Ω (Set.range b) = Submodule.span Ω (Set.range v) := by
        haveI : FiniteDimensional Ω (Submodule.span Ω (Set.range v)) :=
          FiniteDimensional.span_of_finite Ω (Set.finite_range v)
        refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
        · rintro _ ⟨i, rfl⟩
          exact hA _ (hb i)
        · rw [finrank_span_eq_card hbli, finrank_span_eq_card hv]
      have hy' : y ∈ Submodule.span Ω (Set.range b) := hspan ▸ hA y hy
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy'
      have hcR : ∀ j, c j ∈ R := by
        intro j
        have hmem : exteriorPower.ιMulti Ω p (Function.update b j y) ∈
            Submodule.span R {α • exteriorPower.ιMulti Ω p v} := by
          rw [← H]
          refine Submodule.subset_span ⟨_, fun i => ?_, rfl⟩
          by_cases hij : i = j
          · subst hij; simpa using hy
          · simpa [Function.update_of_ne hij] using hb i
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hmem
        rw [← hc, wedge_update_sum, hιb] at hs
        have hs' : (s : Ω) • (α • exteriorPower.ιMulti Ω p v) =
            (c j * ((u : R) : Ω)) • (α • exteriorPower.ιMulti Ω p v) := by
          rw [mul_smul]; exact hs
        have hsc : (s : Ω) = c j * ((u : R) : Ω) := smul_left_injective Ω hω hs'
        have hcj : c j = (s : Ω) * (((u⁻¹ : Rˣ) : R) : Ω) := by
          rw [← hcinv, hsc, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
        rw [hcj]
        exact R.mul_mem s.2 ((u⁻¹ : Rˣ) : R).2
      rw [← hc]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : c j • b j = (⟨c j, hcR j⟩ : R) • b j := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact hb i
end GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
