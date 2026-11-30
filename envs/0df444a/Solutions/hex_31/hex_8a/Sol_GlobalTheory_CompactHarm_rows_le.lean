-- Prove2me | solution 1 for GlobalTheory.CompactHarm.rows_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:41:00.86405+00:00
-- url     : https://prove2.me/submissions/a3d564fa-6caa-4ce8-a2ee-e99876acae1b

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_c1.hex_7d.Thm_GlobalTheory_column_degree_le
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
theorem _root_.solution [DecidableEq σ] (z : Fin p × Fin m → σ) (hz : Function.Injective z)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (a : Fin p → ℕ) (ha : ∀ c, 0 < a c)
    (hrz : ∀ i, ∀ s ∈ P.support, ∑ k, s (z (i, k)) = a i)
    (hiz : ∀ i j : Fin p, i < j → ∀ t : ℂ,
      bind₁ (fun s => X s + ∑ k, if s = z (j, k) then C t * X (z (i, k)) else 0) P = P) :
    p ≤ m := by
  obtain ⟨s, hs⟩ := support_nonempty.2 hP
  have h₁ := column_degree_le z hz P a hrz hiz Finset.univ s hs
  simp only [fun i => hrz i s hs, Finset.card_univ, Fintype.card_fin] at h₁
  by_contra hlt
  refine absurd h₁ (not_le.2 (Finset.sum_lt_sum_of_subset (Finset.subset_univ _)
    (i := ⟨m, by omega⟩) (Finset.mem_univ _) (by simp) (ha _) fun _ _ _ => Nat.zero_le _))
end GlobalTheory.CompactHarm
