-- Prove2me | Definitions.hex_19.hex_ee.Def_WSubmissionThreeSumTernaryPairedMinorReindex
-- name    : WSubmissionThreeSumTernaryPairedMinorReindex
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:04:11.755889+00:00
-- url     : https://prove2.me/theorems/19eea248-2251-55ed-998d-cc6a60ee20af
-- title:
--   W module Submission.ThreeSum.TernaryPairedMinorReindex
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_5e.hex_61.Def_WSubmissionThreeSumTernaryPairedPotential
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.TernaryPairedMinorReindex
open Matrix Finset TernaryPairedPotential
open scoped BigOperators

theorem minorWeight_rows {d Λ : ℕ} (A : Matrix (Fin d) (Fin Λ) ℤ) (e : Equiv.Perm (Fin d)) :
    minorWeight (fun i => A (e i))=minorWeight A := by
  unfold minorWeight
  apply sum_congr rfl
  intro f hf
  congr 1
  have hh := Matrix.abs_det_submatrix_equiv_equiv e (Equiv.refl (Fin d)) (A.submatrix id f)
  have he : (fun i j => A (e i) (f j))=(A.submatrix id f).submatrix e (Equiv.refl _) := rfl
  change (Matrix.submatrix (fun i => A (e i)) id f).det.natAbs=(A.submatrix id f).det.natAbs
  change |(Matrix.submatrix (fun i => A (e i)) id f).det|=|(A.submatrix id f).det| at hh
  rw [←Int.natCast_natAbs,←Int.natCast_natAbs] at hh
  exact Int.ofNat_inj.mp hh

theorem rowWeight_equiv {ι : Type*} [Fintype ι] {Λ d : ℕ}
    (A : ι→Fin Λ→ℤ) (e : Fin d≃ι) :
    rowWeight A=minorWeight (fun i => A (e i)) := by
  have hd : Fintype.card ι=d := (Fintype.card_congr e).symm.trans (Fintype.card_fin d)
  subst d
  let t : Equiv.Perm (Fin (Fintype.card ι)) := e.trans (Fintype.equivFin ι)
  have he : (fun i => A (e i))=(fun i => A ((Fintype.equivFin ι).symm (t i))) := by
    funext i
    simp [t]
  rw [he]
  exact (minorWeight_rows (fun i j => A ((Fintype.equivFin ι).symm i) j) t).symm

theorem paired_rowWeight {K Λ : ℕ} (L R : Fin K→Fin Λ→ℤ) :
    rowWeight (Sum.elim L R)=
      minorWeight (fun i => Sum.elim L R (finSumFinEquiv.symm i)) :=
  rowWeight_equiv _ finSumFinEquiv.symm

end ThreeSum.TernaryPairedMinorReindex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


