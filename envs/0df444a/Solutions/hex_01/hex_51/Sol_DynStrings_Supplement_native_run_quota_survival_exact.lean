-- Prove2me | solution 1 for DynStrings.Supplement.native_run_quota_survival_exact
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-16T01:11:39.187916+00:00
-- url     : https://prove2.me/submissions/4ea62664-aaae-4dec-ba7f-87cb75761c19

import Theorems.hex_cb.hex_ce.Thm_DynStrings_Supplement_native_run_conditional_exact

open DynStrings.Supplement MeasureTheory
open scoped ENNReal

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (stepCode command : Program) (stepTime : ℕ) (commandTime : ℕ → ℕ)
    (invariant terminal : ℕ → Config w → Prop) (survives accepted : Config w → Prop)
    (stepInput resume : Config w → Config w) (cursor : ∀ c, (resume c).mem.coin = c.mem.coin)
    (p : ENNReal) (bounded : p ≤ 1)
    (terminalMass : ∀ q c, invariant q c → terminal q c →
      coinLaw {ω | accepted (run junk command ω c (commandTime q))} = p ^ q)
    (positive : ∀ q c, invariant q c → ¬terminal q c → 0 < q)
    (liveMass : ∀ q c, invariant q c → ¬terminal q c →
      coinLaw {ω | survives (run junk stepCode ω (stepInput c) stepTime)} = p)
    (advance : ∀ q c, invariant q c → ¬terminal q c →
      ∀ ω, survives (run junk stepCode ω (stepInput c) stepTime) →
        invariant (q - 1) (resume (run junk stepCode ω (stepInput c) stepTime)))
    (decompose : ∀ q c, invariant q c → ¬terminal q c →
      ∀ ω, accepted (run junk command ω c (commandTime q)) ↔
        survives (run junk stepCode ω (stepInput c) stepTime) ∧
          accepted (run junk command ω (resume (run junk stepCode ω (stepInput c) stepTime)) (commandTime (q - 1))))
    (quota : ℕ) (start : Config w) (ready : invariant quota start) :
    coinLaw {ω | accepted (run junk command ω start (commandTime quota))} = p ^ quota := by
  induction quota using Nat.strong_induction_on generalizing start with
  | h quota ih =>
    by_cases exhaust : terminal quota start
    · exact terminalMass quota start ready exhaust
    let prior (ω : Coins) := run junk stepCode ω (stepInput start) stepTime
    let seen (c : Config w) := survives c ∧ ∃ ω, prior ω = c
    have smaller := Nat.sub_lt (positive quota start ready exhaust) (by decide : 0 < 1)
    have uniform (c : Config w) (reachable : seen c) :
        coinLaw {ω | accepted (run junk command ω (resume c) (commandTime (quota - 1)))} = p ^ (quota - 1) := by
      obtain ⟨live, ω, rfl⟩ := reachable
      exact ih (quota - 1) smaller _ (advance quota start ready exhaust ω live)
    have powerBound : p ^ (quota - 1) ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left' bounded (quota - 1)
    have joined := native_run_conditional_exact junk stepCode command (stepInput start) stepTime (commandTime (quota - 1))
      seen resume accepted cursor (p ^ (quota - 1)) powerBound uniform
    have split : {ω | accepted (run junk command ω start (commandTime quota))} =
        {ω | seen (prior ω)} ∩ {ω | accepted (run junk command ω (resume (prior ω)) (commandTime (quota - 1)))} := by
      ext ω
      exact (decompose quota start ready exhaust ω).trans
        ⟨fun h => ⟨⟨h.1, ω, rfl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have witnessed : {ω | seen (prior ω)} = {ω | survives (prior ω)} := by
      ext ω
      exact ⟨fun h => h.1, fun h => ⟨h, ω, rfl⟩⟩
    change coinLaw (_ ∩ _) = coinLaw {ω | seen (prior ω)} * p ^ (quota - 1) at joined
    rw [split, joined, witnessed]
    change coinLaw {ω | survives (run junk stepCode ω (stepInput start) stepTime)} * p ^ (quota - 1) = p ^ quota
    rw [liveMass quota start ready exhaust, ← pow_succ', Nat.sub_add_cancel (positive quota start ready exhaust)]
