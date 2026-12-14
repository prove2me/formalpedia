-- Prove2me | Definitions.hex_9e.hex_34.Def_WSubmissionThreeSumTernaryPairedTensorScaled
-- name    : WSubmissionThreeSumTernaryPairedTensorScaled
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:48:51.990777+00:00
-- url     : https://prove2.me/theorems/9e347ac4-a57e-5546-a1cd-80d86a85ecb6
-- title:
--   W module Submission.ThreeSum.TernaryPairedTensorScaled
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0c.hex_61.Def_WSubmissionThreeSumLightTernaryPairedPotentialBatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.TernaryPairedTensorScaled
open LightTernaryPairedPolynomial LightTernaryPairedPotential
open TernaryPairedTensor TernaryPairedColumnEnumeration
open scoped BigOperators

theorem scaled_potential {P : Type*} [Fintype P]
    (K base Λ : ℕ) (μ : ℕ→ℤ) (L R : P→Fin Λ→ℤ) (s : ℤ)
    (hTensor : ∀ a b c d : Fin Λ,
      μ (base+tensorIndex Λ a.val b.val c.val d.val)=s*tensor L R a b c d) :
    prefixSum K base Λ μ (Λ^width K)=s^K*
      ((∑ e : Fin K→P, TernaryPairedPotential.rowWeight
        (Sum.elim (fun i => L (e i)) (fun i => R (e i)))) : ℤ) := by
  unfold prefixSum term
  change (∑ i∈Finset.range (Λ^width K),
    (fun cols : PairedIndex K→ℕ => value (fun q =>
      μ (base+tensorIndex Λ (cols q.1) (cols q.2.1) (cols q.2.2.1) (cols q.2.2.2))))
      (fun r => WeightEnumeration.digit Λ (width K) i (Fintype.equivFin (PairedIndex K) r).val)) = _
  have he := sum_digits_eq_sum_columns K Λ
    (fun cols : PairedIndex K→ℕ => value (fun q =>
      μ (base+tensorIndex Λ (cols q.1) (cols q.2.1) (cols q.2.2.1) (cols q.2.2.2))))
  refine he.trans ?_
  calc
    _ = ∑ cols : PairedIndex K→Fin Λ, s^K*value (fun q => tensor L R (cols q.1)
        (cols q.2.1) (cols q.2.2.1) (cols q.2.2.2)) := by
      apply Finset.sum_congr rfl
      intro cols hcols
      have he : (fun q : Quad K => μ (base+tensorIndex Λ (cols q.1).val
          (cols q.2.1).val (cols q.2.2.1).val (cols q.2.2.2).val))=
          (fun q => s*tensor L R (cols q.1) (cols q.2.1) (cols q.2.2.1) (cols q.2.2.2)) := by
        funext q
        exact hTensor _ _ _ _
      rw [he,value_scaled]
    _ = s^K*∑ cols : PairedIndex K→Fin Λ, value (fun q => tensor L R (cols q.1)
        (cols q.2.1) (cols q.2.2.1) (cols q.2.2.2)) := (Finset.mul_sum _ _ _).symm
    _ = _ := by
      congr 1
      simpa [value,channel] using (full_potential_tensor_expansion (m := K) L R).symm

theorem scaled_total {H : ℕ} {P : Fin H→Type*} [∀ i, Fintype (P i)]
    (K base Λ : ℕ) (μ : ℕ→ℤ) (L R : ∀ i, P i→Fin Λ→ℤ) (s : ℤ)
    (hTensor : ∀ (i : Fin H) (a b c d : Fin Λ),
      μ (base+i.val*Λ^4+tensorIndex Λ a.val b.val c.val d.val)=s*tensor (L i) (R i) a b c d) :
    LightTernaryPairedPotentialBatch.total K base Λ μ H=s^K*
      ((∑ i : Fin H, ∑ e : Fin K→P i, TernaryPairedPotential.rowWeight
        (Sum.elim (fun j => L i (e j)) (fun j => R i (e j)))) : ℤ) := by
  have heach (i : Fin H) : LightTernaryPairedPotentialBatch.term K base Λ μ i.val=s^K*
      ((∑ e : Fin K→P i, TernaryPairedPotential.rowWeight
        (Sum.elim (fun j => L i (e j)) (fun j => R i (e j)))) : ℤ) :=
    scaled_potential K (base+i.val*Λ^4) Λ μ (L i) (R i) s (hTensor i)
  unfold LightTernaryPairedPotentialBatch.total
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [heach]
  rw [←Finset.mul_sum]

end ThreeSum.TernaryPairedTensorScaled
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


