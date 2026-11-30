-- Prove2me | solution 1 for GlobalTheory.CompactHarm.jointTop_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:41:45.369573+00:00
-- url     : https://prove2.me/submissions/4a1434fc-651a-4f5f-9781-5a074d358c6f

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_CompactHarm_sum_castLE
import Theorems.hex_5c.hex_b4.Thm_GlobalTheory_CompactHarm_rows_restrict
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_5e.hex_5a.Thm_GlobalTheory_Capelli_pderiv_swap
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (hp : p ≤ k) (hq : q ≤ l) (z : Fin k × Fin m → σ)
    (y : Fin l × Fin m → σ) (κ : Fin m → ℂ) (α : Fin k → ℂ) (β : Fin l → ℂ)
    (hα : ∀ c : Fin k, p ≤ c → α c = 0) (hβ : ∀ d : Fin l, q ≤ d → β d = 0)
    (P : MvPolynomial σ ℂ) (hz : ∀ (c : Fin k) i, p ≤ c → z (c, i) ∉ P.vars)
    (hy : ∀ (d : Fin l) i, q ≤ d → y (d, i) ∉ P.vars) :
    JointTop z y κ α β P ↔ JointTop (fun w => z (Fin.castLE hp w.1, w.2))
      (fun w => y (Fin.castLE hq w.1, w.2)) κ (fun c => α (Fin.castLE hp c))
      (fun d => β (Fin.castLE hq d)) P := by
  have hm : ∀ i j, mixedOp ℂ (fun w => z (Fin.castLE hp w.1, w.2))
      (fun w => y (Fin.castLE hq w.1, w.2)) i j P = mixedOp ℂ z y i j P := fun i j => by
    rw [mixedOp_apply, mixedOp_apply]
    congr 1
    · exact sum_castLE hp (fun c => X (z (c, i)) * pderiv (z (c, j)) P) fun c hc => by
        rw [pderiv_eq_zero_of_notMem_vars (hz _ _ hc), mul_zero]
    · exact sum_castLE hq (fun c => X (y (c, j)) * pderiv (y (c, i)) P) fun c hc => by
        rw [pderiv_eq_zero_of_notMem_vars (hy _ _ hc), mul_zero]
  obtain ⟨h1, h2⟩ := rows_restrict hp z α hα P hz
  obtain ⟨h3, h4⟩ := rows_restrict hq y β hβ P hy
  simp only [JointTop, hm, h1, h2, h3, h4]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h c d => h _ _, fun h c d => ?_⟩
  by_cases hc : p ≤ c
  · exact Finset.sum_eq_zero fun i _ => by
      rw [pderiv_swap, pderiv_eq_zero_of_notMem_vars (hz _ _ hc), map_zero]
  by_cases hd : q ≤ d
  · exact Finset.sum_eq_zero fun i _ => by
      rw [pderiv_eq_zero_of_notMem_vars (hy _ _ hd), map_zero]
  exact h ⟨c, by omega⟩ ⟨d, by omega⟩
end GlobalTheory.CompactHarm
