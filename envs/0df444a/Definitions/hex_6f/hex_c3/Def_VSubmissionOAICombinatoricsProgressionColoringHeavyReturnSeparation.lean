-- Prove2me | Definitions.hex_6f.hex_c3.Def_VSubmissionOAICombinatoricsProgressionColoringHeavyReturnSeparation
-- name    : VSubmissionOAICombinatoricsProgressionColoringHeavyReturnSeparation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:10:36.303403+00:00
-- url     : https://prove2.me/theorems/6fc3fa71-de15-59b7-8885-0ba8630fbe71
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.HeavyReturnSeparation
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.HeavyReturnSeparation` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_da.hex_dd.Def_VSubmissionOAICombinatoricsProgressionColoringHeavyLabelReturn
import Definitions.hex_df.hex_40.Def_VSubmissionOAICombinatoricsProgressionColoringRationalSeparation

namespace OAI

/-!
# Every label lies in one residue class of the closest return

The primitive rational path of an actual heavy-label return separates distinct
residues even after its small real drift. The literal uniform interval width
therefore forces every full-label fiber, including all other heavy fibers, to
lie in a single residue class of this same denominator.
-/

namespace QuantitativeVanDerWaerden.IsHeavyLabelReturn

variable {mesh : AdaptiveMesh} {q D lam Ucount k M j h : ℕ} {hU : 0 < Ucount}
  {a d : CyclicGroup q D} {beta : (Fin D → Fin Ucount) × (Fin D → mesh.Label)}
  (R : IsHeavyLabelReturn mesh q D lam Ucount k M hU a d beta j h)

include R

/-- One actual closest return supplies the common residue-class property for
every literal full label on the progression. -/
theorem same_label_divides (hq : 0 < q)
    (hwidth : 1 / (Ucount : ℝ) ≤ mesh.H)
    (hsmall : 4 * (M : ℝ) * mesh.H < 1) :
    ∀ m, m < k → ∀ n, n < k →
      literalFullLabel mesh q D lam Ucount hU (a + m • d) =
        literalFullLabel mesh q D lam Ucount hU (a + n • d) →
      (h : ℤ) ∣ (n : ℤ) - m := by
  obtain ⟨t, _, hp, hx, _⟩ := R.primitive_return_path hq
  have hk : 0 < k := by have := R.end_lt; omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hperiod : (h : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast R.gap_le
  have hmargin := return_separation_margin R.gap_pos hperiod
    (by positivity : (0 : ℝ) ≤ 1 / (Ucount : ℝ)) hwidth hsmall
  have hdrift (i : Fin D) : (k : ℝ) *
      |xRep q D (a + (j + h) • d) i - xRep q D (a + j • d) i| ≤
      2 * (M : ℝ) * (1 / (Ucount : ℝ)) := by
    have hr := (le_div_iff₀ hkR).mp (R.x_rate i)
    simpa only [mul_comm] using hr
  intro m hm n hn heq
  exact same_label_divisible_index_difference
    (fun z => xRep q D (a + z • d)) (xRep q D a)
    (fun i => xRep q D (a + (j + h) • d) i - xRep q D (a + j • d) i)
    (fun z => literalFullLabel mesh q D lam Ucount hU (a + z • d))
    R.gap_pos hp (fun z _ i => hx z i) hdrift hmargin
    (fun z _ w _ hzw i => literalFullLabel_same_first_distance
      mesh q D lam Ucount hU hzw i) hn hm heq.symm

end QuantitativeVanDerWaerden.IsHeavyLabelReturn

end OAI


