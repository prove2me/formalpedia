-- Prove2me | solution 1 for UpperTheory.Cb.Kun.Gr.exists_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:37:21.197702+00:00
-- url     : https://prove2.me/submissions/df1976ae-da45-4029-b8af-56966043a7bf

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_aa.hex_55.Thm_UpperTheory_Cb_Kun_exists_reg
import Theorems.hex_5b.hex_9c.Thm_UpperTheory_Cb_Kun_Gr_big

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
open UpperTheory.Cb.Kun.Gr
variable (G : Gr k V)
namespace UpperTheory.Cb.Kun.Gr
theorem _root_.solution : ∃ e h : V →ₗ[k] V,
    (∀ a, G.d (e a) = 0) ∧ (∀ a, e (G.d a) = 0) ∧ (∀ a, G.d (h a) + h (G.d a) + e a = a) ∧
    (∀ c a, h (G.π (c + 1) a) = G.π c (h a)) ∧ (∀ c a, e (G.π c a) = G.π c (e a)) := by
  obtain ⟨g, hg⟩ := exists_reg G.d
  let h : V →ₗ[k] V := ∑ c ∈ Finset.range G.N, G.π c ∘ₗ g ∘ₗ G.π (c + 1)
  have happ : ∀ a, h a = ∑ c ∈ Finset.range G.N, G.π c (g (G.π (c + 1) a)) := fun a => by
    simp [h, LinearMap.sum_apply]
  have hπ : ∀ c a, h (G.π (c + 1) a) = G.π c (h a) := by
    intro c a
    rw [happ, happ, map_sum]
    by_cases hc : c < G.N
    · rw [Finset.sum_eq_single c, Finset.sum_eq_single c]
      · rw [G.idem, G.idem]
      · intro b _ hb
        rw [G.orth _ _ _ hb.symm]
      · intro h'; exact absurd (Finset.mem_range.2 hc) h'
      · intro b _ hb
        rw [G.orth (b + 1) (c + 1) _ (by omega)]
        simp
      · intro h'; exact absurd (Finset.mem_range.2 hc) h'
    · have : G.N ≤ c := by omega
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro b _
        rw [G.big this]
      · intro b hb
        have := Finset.mem_range.1 hb
        rw [G.orth (b + 1) (c + 1) _ (by omega)]
        simp
  have hdhd : ∀ a, G.d (h (G.d a)) = G.d a := by
    intro a
    rw [happ, map_sum]
    conv_rhs => rw [← G.sum a, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← G.dπ, G.dπ c (g _), hg]
    rw [G.dπ c a, G.idem]
  let e : V →ₗ[k] V := LinearMap.id - G.d ∘ₗ h - h ∘ₗ G.d
  have eapp : ∀ a, e a = a - G.d (h a) - h (G.d a) := fun a => rfl
  refine ⟨e, h, ?_, ?_, ?_, hπ, ?_⟩
  · intro a
    rw [eapp]
    simp [G.dd, hdhd]
  · intro a
    rw [eapp]
    simp [G.dd, hdhd]
  · intro a
    rw [eapp]
    abel
  · intro c a
    rcases c with _ | c
    · rw [G.zero, G.zero]
      simp
    · rw [eapp, eapp, map_sub, map_sub, hπ c a, G.dπ c, G.dπ (c + 1) a, hπ (c + 1)]
end UpperTheory.Cb.Kun.Gr
