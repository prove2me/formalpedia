-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:44.639844+00:00
-- url     : https://prove2.me/submissions/b84ea192-cee3-4a4a-b2e0-1f9a84d054fa

import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Theorems.hex_f8.hex_92.Thm_Formalism_IndefR_Fin_U1_finNhd
import Theorems.hex_26.hex_89.Thm_Formalism_IndefR_Fin_U1_int_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (t : Set (AF F × AF F)) (ht : t ∈ 𝓝 ((1, 0) : AF F × AF F)) :
    ∃ ε : InfinitePlace F → ℝ, (∀ w, 0 < ε w) ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ a b : AF F,
      (∀ w, ‖a.1 w - 1‖ < ε w ∧ ‖b.1 w‖ < ε w) →
      (∀ v, ‖a.2 v - 1‖ ≤ ‖(N : v.adicCompletion F)‖ ∧ ‖b.2 v‖ ≤ ‖(N : v.adicCompletion F)‖) → (a, b) ∈ t := by
  obtain ⟨U1, hU1, U2, hU2, hsub⟩ := mem_nhds_prod_iff.1 ht
  have hU1' : U1 ∈ 𝓝 (((1 : Ainf F), (1 : Af F))) := hU1
  have hU2' : U2 ∈ 𝓝 (((0 : Ainf F), (0 : Af F))) := hU2
  obtain ⟨V1, hV1, W1, hW1, hs1⟩ := mem_nhds_prod_iff.1 hU1'
  obtain ⟨V2, hV2, W2, hW2, hs2⟩ := mem_nhds_prod_iff.1 hU2'
  have hW1' : (fun z : Af F => 1 + z) ⁻¹' W1 ∈ 𝓝 (0 : Af F) := by
    have : Tendsto (fun z : Af F => 1 + z) (𝓝 0) (𝓝 1) := by
      have h := (continuous_const_add (1 : Af F)).tendsto 0
      rwa [add_zero] at h
    exact this hW1
  obtain ⟨N1, hN1, hN1W⟩ := finNhd _ hW1'
  obtain ⟨N2, hN2, hN2W⟩ := finNhd _ hW2
  have hinf : ∀ (V : Set (∀ w : InfinitePlace F, w.Completion)) (x : ∀ w : InfinitePlace F, w.Completion),
      V ∈ 𝓝 x → ∃ ε : InfinitePlace F → ℝ, (∀ w, 0 < ε w) ∧
      ∀ y : ∀ w : InfinitePlace F, w.Completion, (∀ w, ‖y w - x w‖ < ε w) → y ∈ V := by
    intro V x hV'
    rw [nhds_pi, Filter.mem_pi] at hV'
    obtain ⟨I, -, s, hs, hIs⟩ := hV'
    have h1 : ∀ w, ∃ ε > 0, ∀ y : w.Completion, ‖y - x w‖ < ε → y ∈ s w := fun w => by
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hs w)
      exact ⟨ε, hε, fun y hy => hb (by rw [Metric.mem_ball, dist_eq_norm]; exact hy)⟩
    choose ε hε hεs using h1
    exact ⟨ε, hε, fun y hy => hIs fun w _ => hεs w (y w) (hy w)⟩
  obtain ⟨ε1, hε1, h1⟩ := hinf V1 1 hV1
  obtain ⟨ε2, hε2, h2⟩ := hinf V2 0 hV2
  refine ⟨fun w => min (ε1 w) (ε2 w), fun w => lt_min (hε1 w) (hε2 w), N1 * N2,
    mul_ne_zero (by omega) (by omega), fun a b hi hf => ?_⟩
  obtain ⟨za, hza, heqa⟩ := int_of_le (a.2 - 1) N1 N2 (by omega) fun v => by
    have := (hf v).1; rwa [Nat.cast_mul, norm_mul] at this
  obtain ⟨zb, hzb, heqb⟩ := int_of_le b.2 N2 N1 (by omega) fun v => by
    have := (hf v).2; rwa [Nat.cast_mul, norm_mul, mul_comm] at this
  apply hsub
  refine ⟨hs1 ⟨h1 a.1 fun w => lt_of_lt_of_le (hi w).1 (min_le_left _ _), ?_⟩,
    hs2 ⟨h2 b.1 fun w => ?_, ?_⟩⟩
  · have : a.2 = 1 + (N1 : Af F) * za := by rw [← heqa]; ring
    rw [this]; exact hN1W za hza
  · show ‖b.1 w - 0‖ < ε2 w
    rw [sub_zero]; exact lt_of_lt_of_le (hi w).2 (min_le_right _ _)
  · rw [heqb]; exact hN2W zb hzb
end Formalism.IndefR.Fin.U1
