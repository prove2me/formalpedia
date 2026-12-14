-- Prove2me | Definitions.hex_24.hex_53.Def_WSubmissionThreeSumLightTernaryCommitSpan
-- name    : WSubmissionThreeSumLightTernaryCommitSpan
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:30:26.545643+00:00
-- url     : https://prove2.me/theorems/24538c5c-c60d-5ffd-b79a-feeb96dee033
-- title:
--   W module Submission.ThreeSum.LightTernaryCommitSpan
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightTernaryCommitSpan
open Light

def program : Program :=[copyBody]
def time (J rows : ℕ) : ℕ :=copyTime (rows*J)

/-- The selected expanded digit-span catalog is copied back into the fixed
old catalog. Both reserved catalog buffers can therefore have fixed pointers
through every prefix, with only their actual row count increasing. -/
theorem program_meets {lim : Limits} {oldCatalog newCatalog J rows d : ℕ}
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ)≤lim.word)
    (hApart : oldCatalog+rows*J≤newCatalog)
    (hSpace : newCatalog+rows*J≤lim.space) :
    Meets lim program 0 d [newCatalog,oldCatalog,rows*J] μ (time J rows)
      (fun _ ν => (∀ k<rows, ∀ i<J,
          ν (oldCatalog+J*k+i)=μ (newCatalog+J*k+i)) ∧
        SameOutside μ ν oldCatalog (rows*J)) := by
  have hc := copy_meets (P := program) (p := 0) (d := d) (μ := μ)
    (src := newCatalog) (dst := oldCatalog) (n := rows*J) rfl hw hSpace
      (by omega) (Or.inr hApart)
  apply hc.mono le_rfl
  intro r ν hv
  refine ⟨?_,hv.2⟩
  intro k hk i hi
  have hp := Nat.mul_le_mul_left J (show k+1≤rows by omega)
  rw [Nat.mul_add,Nat.mul_one] at hp
  have hindex : J*k+i<rows*J := by nlinarith [Nat.mul_comm J rows]
  simpa only [Nat.add_assoc] using hv.1 (J*k+i) hindex

end ThreeSum.LightTernaryCommitSpan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


