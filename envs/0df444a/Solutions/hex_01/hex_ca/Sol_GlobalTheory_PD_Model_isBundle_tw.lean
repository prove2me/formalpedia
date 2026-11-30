-- Prove2me | solution 1 for GlobalTheory.PD.Model.isBundle_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:04:42.570486+00:00
-- url     : https://prove2.me/submissions/4dcfae9f-8eed-40a0-95eb-9b2d59a42a8a

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
import Theorems.hex_12.hex_f1.Thm_GlobalTheory_PD_Model_rA_mono
import Theorems.hex_18.hex_92.Thm_GlobalTheory_PD_Model_tw_eq_span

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
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)
namespace GlobalTheory.PD.Model
theorem _root_.solution (hx : ∀ i, x i ≠ 0) (m : ℤ) : IsBundle k x (tw k x m) where
  fg i := by
    refine ⟨{(x i / x 0) ^ m}, ?_, ?_⟩
    · rw [Finset.coe_singleton]
      exact tw_eq_span k x hx m (Finset.mem_singleton_self i)
    · rw [Finset.coe_singleton]
      exact Ideal.span_singleton_eq_top.2 (isUnit_iff_ne_zero.2 (zpow_ne_zero _ (div_ne_zero (hx i) (hx 0))))
  proj i := by

    have hg : (x i / x 0) ^ m ≠ 0 := zpow_ne_zero _ (div_ne_zero (hx i) (hx 0))
    have e : Submodule.span (rA k x {i}) (tw k x m {i} : Set F) =
        Submodule.span (rA k x {i}) {(x i / x 0) ^ m} := by
      rw [tw_eq_span k x hx m (Finset.mem_singleton_self i), Submodule.coe_restrictScalars, Submodule.span_eq]
    rw [e]
    have hli : LinearIndependent (rA k x {i}) (fun _ : Unit => (x i / x 0) ^ m) := by
      rw [linearIndependent_unique_iff]
      exact hg
    have hr : Set.range (fun _ : Unit => (x i / x 0) ^ m) = {(x i / x 0) ^ m} := Set.range_const
    rw [← hr]
    have := Module.Free.of_basis (Module.Basis.span hli)
    infer_instance
  loc I i hi := by
    rw [tw_eq_span k x hx m hi, tw_eq_span k x hx m (Finset.mem_singleton_self i), Submodule.restrictScalars_inj]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ rfl
      exact Submodule.subset_span (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le]
      intro y hy
      rw [SetLike.mem_coe, Submodule.restrictScalars_mem, Submodule.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨r, rA_mono k x (Finset.singleton_subset_iff.2 hi) r.2⟩, rfl⟩
end GlobalTheory.PD.Model
