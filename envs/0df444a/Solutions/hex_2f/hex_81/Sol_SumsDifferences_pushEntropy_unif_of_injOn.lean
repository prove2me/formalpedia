-- Prove2me | solution 1 for SumsDifferences.pushEntropy_unif_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:44.979324+00:00
-- url     : https://prove2.me/submissions/211d1eff-da42-4dfb-8134-0a3de4dfe718

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Theorems.hex_d6.hex_c0.Thm_SumsDifferences_pushWeight_unif
public import Theorems.hex_f7.hex_36.Thm_SumsDifferences_pushEntropy_eq_log_card_of_uniform


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {f : ι → α} (hinj : Set.InjOn f s) :
    pushEntropy s (fun _ => (#s : ℝ)⁻¹) f = Real.log #s := by
  classical
  refine pushEntropy_eq_log_card_of_uniform (t := s.image f) rfl ?_ |>.trans ?_
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rw [pushWeight_unif, Finset.card_image_of_injOn hinj]
    rw [show s.filter (fun j => f j = f i) = {i} from ?_]
    · simp
    · ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hinj h.1 hi h.2, fun h => ⟨h ▸ hi, by rw [h]⟩⟩
  · rw [Finset.card_image_of_injOn hinj]
end SumsDifferences
