-- Prove2me | Definitions.hex_24.hex_4b.Def_WSubmissionThreeSumLightExtensionFactorSearch
-- name    : WSubmissionThreeSumLightExtensionFactorSearch
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:21:32.163241+00:00
-- url     : https://prove2.me/theorems/244b7e17-7fb3-55b5-bbef-35c8c5ef3a71
-- title:
--   W module Submission.ThreeSum.LightExtensionFactorSearch
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_9d.hex_c4.Def_WSubmissionThreeSumLightExtensionFactorPredicate
import Definitions.hex_98.hex_5a.Def_WSubmissionThreeSumLightPairSearchProgram
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.LightExtensionFactorSearch
open Light LightExtensionFactorPredicate
set_option maxHeartbeats 1000000
variable {lim : Limits}
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

def good (C : Layout) (f : ℕ → ℕ) (u v : ℕ) : Prop :=
  u<C.p^C.degree ∧ v<C.p^(C.dim-C.degree) ∧
    LightPolynomialProductCheck.Valid C.p
      (LightExtensionFactorCheck.digits C.p (u+C.p^C.degree))
      (LightExtensionFactorCheck.digits C.p (v+C.p^(C.dim-C.degree))) f
      (C.degree+1) (C.dim-C.degree+1) (2*C.dim)

theorem result_flag (C : Layout) (f : ℕ → ℕ) (u v : ℕ) :
    result C f u v=(if good C f u v then 1 else 0) := by
  by_cases hu : u<C.p^C.degree
  · by_cases hv : v<C.p^(C.dim-C.degree)
    · by_cases hval : LightPolynomialProductCheck.Valid C.p
        (LightExtensionFactorCheck.digits C.p (u+C.p^C.degree))
        (LightExtensionFactorCheck.digits C.p (v+C.p^(C.dim-C.degree))) f
        (C.degree+1) (C.dim-C.degree+1) (2*C.dim)
      · simp [result,LightPolynomialProductCheck.flag,good,hu,hv,hval]
      · simp [result,LightPolynomialProductCheck.flag,good,hu,hv,hval]
    · simp [result,good,hu,hv]
  · simp [result,good,hu]

def program : Program := LightPairSearch.program LightExtensionFactorPredicate.program 0

/-- Ten actual procedures search all properly bounded monic factor codes.
The exhaustive loops include coefficient decoding and product checks. -/
theorem program_meets (C : Layout) {ctx q depth : ℕ} (μ : ℕ → ℤ) (f : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : depth+6<lim.depth)
    (hq : 0<q) (hp : 1<C.p) (he : 0<C.degree) (hed : C.degree<C.dim)
    (H : Seg μ ctx (header C)) (hctx : ctx+7≤C.left)
    (hpow : C.powers+(2*C.dim+1)≤C.left)
    (htarget : C.target+2*C.dim≤C.left) (hleft : C.left+2*C.dim≤C.right)
    (hspace : C.right+2*C.dim≤lim.space)
    (hpowRead : ∀ i≤2*C.dim, μ (C.powers+i)=((C.p^i : ℕ) : ℤ))
    (hfRead : ∀ i<2*C.dim, μ (C.target+i)=(f i : ℤ))
    (hword : (word C q q : ℤ)≤lim.word)
    (hsearchWord : ((q*q+q+ctx+20 : ℕ) : ℤ)≤lim.word) :
    Meets lim program 9 depth [q,ctx] μ
      (q*q*(time C q q+200)+100)
      (fun r ν => r=(LightPairSearch.first (LightPairSearch.goodCode q (good C f)) (q*q) : ℤ) ∧
        Kept μ ν C.left) := by
  let I := fun ν : ℕ → ℤ => Kept μ ν C.left
  apply LightPairSearch.program_meets LightExtensionFactorPredicate.program 0
    (good C f) I hq μ (fun _ _ => rfl) hsearchWord (by omega)
  intro u hu v hv ν hν
  have Hν : Seg ν ctx (header C) := by
    intro i hi
    have hi' : i<7 := by simpa [header] using hi
    exact (hν _ (by omega)).trans (H i hi)
  have hpowν (i : ℕ) (hi : i≤2*C.dim) : ν (C.powers+i)=((C.p^i : ℕ) : ℤ) :=
    (hν _ (by omega)).trans (hpowRead i hi)
  have hfν (i : ℕ) (hi : i<2*C.dim) : ν (C.target+i)=(f i : ℤ) :=
    (hν _ (by omega)).trans (hfRead i hi)
  have hwuv : (word C u v : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr (word_mono C hu.le hv.le)).trans hword
  have hc := LightExtensionFactorPredicate.procs.meets (depth := depth+2) C ν f hw (by omega)
    hp he hed Hν hctx hpow htarget hleft hspace hpowν hfν hwuv
  apply hc.mono (time_mono C hu.le hv.le)
  rintro r ξ ⟨hr,hkeep⟩
  refine ⟨hr.trans (result_flag C f u v),?_⟩
  intro a ha
  exact (hkeep a ha).trans (hν a ha)

/-- With a code range covering all bounded coefficient vectors, no hit
means no proper monic factor pair at this degree, with no residual code cutoff. -/
theorem nohit_all (C : Layout) (f : ℕ → ℕ) (q : ℕ) (hq : 0<q)
    (hp : 1≤C.p) (he : C.degree≤C.dim) (hcodes : C.p^C.dim≤q) :
    LightPairSearch.first (LightPairSearch.goodCode q (good C f)) (q*q)=0 ↔
      ∀ u v, ¬good C f u v := by
  rw [(LightPairSearch.first_pair_spec q hq (good C f)).1]
  constructor
  · intro h u v hg
    have hu : u<q := hg.1.trans_le ((Nat.pow_le_pow_right hp he).trans hcodes)
    have hv : v<q := hg.2.1.trans_le ((Nat.pow_le_pow_right hp (Nat.sub_le _ _)).trans hcodes)
    exact h u hu v hv hg
  · intro h u hu v hv
    exact h u v

end ThreeSum.LightExtensionFactorSearch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


