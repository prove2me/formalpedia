-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:35.635211+00:00
-- url     : https://prove2.me/submissions/93c7924a-14d6-4dc7-814c-5f651f67fd54

import Mathlib
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (X : Finset k) :
    ∃ t : kˣ, valuation k (t : k) ≤ 1 ∧ ∀ x ∈ X, valuation k ((t : k) * x) ≤ 1 := by
  classical
  have hne : ∀ x : k, ¬ valuation k x ≤ 1 → x ≠ 0 := fun x h h0 => h (by simp [h0])
  let f : k → kˣ := fun x => if h : valuation k x ≤ 1 then 1 else (Units.mk0 x (hne x h))⁻¹
  have hf1 : ∀ x, valuation k ((f x : kˣ) : k) ≤ 1 := by
    intro x
    by_cases h : valuation k x ≤ 1
    · simp [f, h]
    · simp only [f, dif_neg h, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀]
      push Not at h
      exact inv_le_one_of_one_le₀ h.le
  have hf2 : ∀ x, valuation k ((f x : kˣ) * x) ≤ 1 := by
    intro x
    by_cases h : valuation k x ≤ 1
    · simpa [f, h] using h
    · simp only [f, dif_neg h, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [inv_mul_cancel₀ (hne x h), map_one]
  refine ⟨∏ x ∈ X, f x, ?_, fun y hy => ?_⟩
  · rw [Units.coe_prod, map_prod]
    exact Finset.prod_le_one' fun x _ => hf1 x
  · rw [Units.coe_prod, ← Finset.mul_prod_erase X (fun x => ((f x : kˣ) : k)) hy, mul_assoc, mul_comm, mul_assoc,
      map_mul]
    have h1 : valuation k (∏ x ∈ X.erase y, ((f x : kˣ) : k)) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one' fun x _ => hf1 x
    calc valuation k (∏ x ∈ X.erase y, ((f x : kˣ) : k)) * valuation k (y * (f y : k))
        ≤ 1 * 1 := by gcongr; rw [mul_comm]; exact hf2 y
      _ = 1 := one_mul 1
end DiscreteGroups.sglob.DzType
