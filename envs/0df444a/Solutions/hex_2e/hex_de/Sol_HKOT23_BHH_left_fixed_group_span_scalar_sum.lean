-- Prove2me | solution 1 for HKOT23.BHH.left_fixed_group_span_scalar_sum
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:47.671135+00:00
-- url     : https://prove2.me/submissions/f739773f-461c-40f3-95ba-75d23711d0d5

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Module

theorem solution {G A : Type*} [Group G] [Fintype G]
    [Ring A] [Algebra ℂ A] (σ : G →* A) (M : A)
    (hM : M ∈ Submodule.span ℂ (Set.range σ))
    (hfix : ∀ g,σ g*M=M) : ∃ c : ℂ,M=c • ∑ g,σ g := by
  classical
  let S := ∑ g,σ g
  have havg : ∀ X : A,X ∈ Submodule.span ℂ (Set.range σ) →
      S*X ∈ Submodule.span ℂ {S} := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨g,rfl⟩ := hX
      have he : S*σ g=S := by
        dsimp only [S]
        simp_rw [Finset.sum_mul,← map_mul]
        exact Fintype.sum_bijective (fun h : G => h*g) (Group.mulRight_bijective g) _ _ (fun _ => rfl)
      rw [he]
      exact Submodule.mem_span_singleton_self S
    | zero => simp
    | add X Y hX hY ihX ihY =>
      rw [mul_add]
      exact Submodule.add_mem _ ihX ihY
    | smul c X hX ih =>
      rw [Algebra.mul_smul_comm]
      exact Submodule.smul_mem _ c ih
  have hsum : S*M=(Fintype.card G:ℂ) • M := by
    dsimp only [S]
    simp only [Finset.sum_mul,hfix,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have hcard : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := Submodule.smul_mem (Submodule.span ℂ {S}) (Fintype.card G:ℂ)⁻¹ (havg M hM)
  rw [hsum,smul_smul,inv_mul_cancel₀ hcard,one_smul] at hh
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
  exact ⟨c,hc.symm⟩
