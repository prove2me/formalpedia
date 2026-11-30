-- Prove2me | solution 1 for GlobalTheory.PhiGam.Close.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:11:08.395217+00:00
-- url     : https://prove2.me/submissions/05bf38aa-f639-44f3-bd5f-8e85aed5871a

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Theorems.hex_57.hex_86.Thm_GlobalTheory_PhiGam_Close_pow_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries in
variable {k : Type} [Field k] in
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] in
private lemma laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma (n : ℕ) :
    _root_.GlobalTheory.PhiGam.vv k ^ n = HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ n) := by
  rw [_root_.GlobalTheory.PhiGam.vv_eq_coe_X, map_pow]
open scoped LaurentSeries PowerSeries in
variable {k : Type} [Field k] in
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] in
private lemma exists_laurentVariable_pow_mul_eq_ofPowerSeries_lemma_2 (c : k⸨X⸩) :
    ∃ (b : ℕ) (p : k⟦X⟧), _root_.GlobalTheory.PhiGam.vv k ^ b * c = HahnSeries.ofPowerSeries ℤ k p := by
  have e := c.single_order_mul_powerSeriesPart
  generalize c.order = t at e ⊢
  generalize c.powerSeriesPart = p at e
  subst e
  refine ⟨(-t).toNat, PowerSeries.X ^ (t + (-t).toNat).toNat * p, ?_⟩
  rw [map_mul, laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
  have h : (((t + ((-t).toNat : ℤ)).toNat : ℕ) : ℤ) = ((-t).toNat : ℤ) + t := by omega
  rw [h]
end GlobalTheory.PhiGam.Close
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
omit [Module k V]
namespace GlobalTheory.PhiGam.Close
namespace _root_.GlobalTheory.PhiGam.Close
theorem _root_.solution {N N' : Submodule k⟦X⟧ V} (hN : N.FG)
    (hN' : Submodule.span k⸨X⸩ (N' : Set V) = ⊤) :
    ∃ a : ℕ, ∀ x ∈ N, _root_.GlobalTheory.PhiGam.vv k ^ a • x ∈ N' := by
  let S : Submodule k⸨X⸩ V :=
    { carrier := {x | ∃ a : ℕ, _root_.GlobalTheory.PhiGam.vv k ^ a • x ∈ N'}
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨max a b, ?_⟩
        rw [smul_add]
        exact N'.add_mem (_root_.GlobalTheory.PhiGam.Close.pow_smul_mem (le_max_left a b) ha)
          (_root_.GlobalTheory.PhiGam.Close.pow_smul_mem (le_max_right a b) hb)
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c x ⟨a, ha⟩
        obtain ⟨b, p, hp⟩ := exists_laurentVariable_pow_mul_eq_ofPowerSeries_lemma_2 c
        refine ⟨b + a, ?_⟩
        have e : _root_.GlobalTheory.PhiGam.vv k ^ (b + a) * c = (_root_.GlobalTheory.PhiGam.vv k ^ b * c) * _root_.GlobalTheory.PhiGam.vv k ^ a := by ring
        rw [smul_smul, e, ← smul_smul, hp, ← LaurentSeries.coe_algebraMap, algebraMap_smul]
        exact N'.smul_mem p ha }
  have hS : ∀ x : V, x ∈ S := by
    intro x
    have hle : Submodule.span k⸨X⸩ (N' : Set V) ≤ S :=
      Submodule.span_le.mpr (fun y hy => ⟨0, by simpa using hy⟩)
    rw [hN'] at hle
    exact hle Submodule.mem_top
  choose f hf using hS
  obtain ⟨s, hs⟩ := hN
  refine ⟨s.sup f, fun x hx => ?_⟩
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact _root_.GlobalTheory.PhiGam.Close.pow_smul_mem (Finset.le_sup (f := f) hy) (hf y)
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact N'.add_mem hy hz
  | smul p y _ hy =>
    rw [← algebraMap_smul k⸨X⸩ p y, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]
    exact N'.smul_mem p hy
end _root_.GlobalTheory.PhiGam.Close
end GlobalTheory.PhiGam.Close
