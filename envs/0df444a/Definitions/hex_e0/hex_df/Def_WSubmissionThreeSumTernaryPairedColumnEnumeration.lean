-- Prove2me | Definitions.hex_e0.hex_df.Def_WSubmissionThreeSumTernaryPairedColumnEnumeration
-- name    : WSubmissionThreeSumTernaryPairedColumnEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:42:59.284422+00:00
-- url     : https://prove2.me/theorems/e0dfaa5d-b366-5298-9290-dffd9571f690
-- title:
--   W module Submission.ThreeSum.TernaryPairedColumnEnumeration
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_38.hex_2b.Def_WSubmissionThreeSumLightTernaryPairedPolynomial
import Definitions.hex_fd.hex_ae.Def_WSubmissionThreeSumWeightEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Exact radix enumeration of all ordered column selections. The actual
digit procedure visits each selection once; no ambient input-pair list is
enumerated by the potential evaluator. -/

noncomputable section
namespace ThreeSum.TernaryPairedColumnEnumeration

open TernaryPairedTensor
open scoped BigOperators

abbrev width (m : ℕ) : ℕ := Fintype.card (PairedIndex m)

def equiv (m Λ : ℕ) : (PairedIndex m → Fin Λ) ≃ Fin (Λ^width m) :=
  ((Equiv.arrowCongr (Fintype.equivFin (PairedIndex m)) (Equiv.refl (Fin Λ))).trans
    (Equiv.arrowCongr (Fin.revPerm) (Equiv.refl (Fin Λ)))).trans finFunctionFinEquiv

theorem equiv_symm_digit (m Λ : ℕ) (i : Fin (Λ^width m)) (r : PairedIndex m) :
    ((equiv m Λ).symm i r).val =
      WeightEnumeration.digit Λ (width m) i.val (Fintype.equivFin (PairedIndex m) r).val := by
  change (finFunctionFinEquiv.symm i ((Fintype.equivFin (PairedIndex m) r).rev)).val = _
  rw [finFunctionFinEquiv_symm_apply_val]
  have he : ((Fintype.equivFin (PairedIndex m) r).rev).val =
      width m-1-(Fintype.equivFin (PairedIndex m) r).val := by
    simp only [Fin.val_rev,width]
    omega
  rw [he]
  rfl

theorem sum_digits_eq_sum_columns {R : Type*} [AddCommMonoid R] (m Λ : ℕ)
    (f : (PairedIndex m → ℕ) → R) :
    (∑ i ∈ Finset.range (Λ^width m), f (fun r =>
      WeightEnumeration.digit Λ (width m) i (Fintype.equivFin (PairedIndex m) r).val)) =
      ∑ cols : PairedIndex m → Fin Λ, f (fun r => (cols r).val) := by
  rw [Finset.sum_range]
  have hh := (equiv m Λ).symm.sum_comp (fun cols : PairedIndex m → Fin Λ => f (fun r => (cols r).val))
  rw [←hh]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext r
  exact (equiv_symm_digit m Λ i r).symm

end ThreeSum.TernaryPairedColumnEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


