-- Prove2me | Definitions.hex_49.hex_05.Def_WSubmissionThreeSumLightExtensionFieldMultiply
-- name    : WSubmissionThreeSumLightExtensionFieldMultiply
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:22:34.664677+00:00
-- url     : https://prove2.me/theorems/4905f9ca-3d2c-5a4c-ac0d-bb543a98dbb2
-- title:
--   W module Submission.ThreeSum.LightExtensionFieldMultiply
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_72.hex_d8.Def_WSubmissionThreeSumLightExtensionMultiplyTable
import Definitions.hex_5a.hex_ed.Def_WSubmissionThreeSumTernaryExtensionSeedSemantics
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.LightExtensionFieldMultiply
open Light TernaryExtensionEncoding
set_option maxHeartbeats 2000000
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q
variable {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}

theorem actual_quotient_spec (C : LightExtensionQuotientPredicate.Layout)
    (hCp : C.p=p) (hCd : C.dim=f.natDegree) (hf : f.Monic) (hd : 0 < f.natDegree)
    {c : ℕ} (hc : c < p^f.natDegree) (hm : monicOfCode (p := p) f.natDegree c=f) :
    ∀ a < p^f.natDegree, ∀ b < p^f.natDegree,
      let q := p^f.natDegree
      let z := LightPairSearch.first (LightPairSearch.goodCode q
        (LightExtensionQuotientSearch.good C (LightExtensionQuotientPredicate.digits C.p a)
          (LightExtensionQuotientPredicate.digits C.p b)
          (codeDigits (p := p) (c+p^f.natDegree)))) (q*q)
      0 < z ∧ z ≤ q*q ∧ (z-1)%q=encodedMul hf a b := by
  intro a ha b hb
  have hs := first_quotient_code hf hd hc ha hb hm
  dsimp only
  have he : LightExtensionQuotientSearch.good C (LightExtensionQuotientPredicate.digits C.p a)
      (LightExtensionQuotientPredicate.digits C.p b) (codeDigits (p := p) (c+p^f.natDegree))=
      quotientGood (p := p) f.natDegree c a b := by
    funext u v
    unfold LightExtensionQuotientSearch.good quotientGood
    simp only [hCp,hCd,
      LightExtensionQuotientPredicate.digits,LightCoefficientDecode.digit,codeDigits]
    rfl
  rw [he]
  exact ⟨hs.1,LightPairSearch.first_le _ _,hs.2⟩

end ThreeSum.LightExtensionFieldMultiply
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


