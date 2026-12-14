-- Prove2me | Definitions.hex_2d.hex_86.Def_WSubmissionThreeSumReportingHostRelocation
-- name    : WSubmissionThreeSumReportingHostRelocation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:59:27.476338+00:00
-- url     : https://prove2.me/theorems/2d86f9af-bcbe-5a83-a464-ae98e5028e41
-- title:
--   W module Submission.ThreeSum.ReportingHostRelocation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact relocation of closed verified procedure libraries

Every procedure call is shifted by the same list offset. The structural
execution proof preserves the exact initial/final states, runtime, memory
addresses, values, and depth budget. It permits composition of independently
verified fixed programs without assuming a new implementation contract.
-/

namespace ThreeSum.ReportingHostRelocation

open Light

@[simp] def relocate (offset : ℕ) : Stmt → Stmt
  | .skip => .skip
  | .set x e => .set x e
  | .store a e => .store a e
  | .seq s t => .seq (relocate offset s) (relocate offset t)
  | .ite c s t => .ite c (relocate offset s) (relocate offset t)
  | .while c s => .while c (relocate offset s)
  | .call p args x => .call (offset+p) args x

def program (prelude' P : Program) : Program := prelude' ++ P.map (relocate prelude'.length)

theorem lookup {P : Program} {p : ℕ} {body : Stmt} (h : P[p]? = some body) (prelude' : Program) :
    (program prelude' P)[prelude'.length+p]? = some (relocate prelude'.length body) := by
  apply getElem?_append_length_add
  rw [List.getElem?_map,h]
  rfl

theorem exec {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ σ' : State} {c : ℕ}
    (h : Exec lim P d s σ σ' c) (prelude' : Program) :
    Exec lim (program prelude' P) d (relocate prelude'.length s) σ σ' c := by
  induction h with
  | skip => exact .skip
  | set h => exact .set h
  | store h₁ h₂ h₃ => exact .store h₁ h₂ h₃
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue h₁ h₂ _ ih => exact .iteTrue h₁ h₂ ih
  | iteFalse h₁ h₂ _ ih => exact .iteFalse h₁ h₂ ih
  | whileFalse h₁ h₂ => exact .whileFalse h₁ h₂
  | whileTrue h₁ h₂ _ _ ih₁ ih₂ => exact .whileTrue h₁ h₂ ih₁ ih₂
  | call h₁ h₂ h₃ _ ih => exact .call h₁ (lookup h₂ prelude') h₃ ih

theorem ends {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) (prelude' : Program) :
    Ends lim (program prelude' P) d (relocate prelude'.length s) σ T Q := by
  obtain ⟨σ',c,he,hc,hq⟩ := h
  exact ⟨σ',c,exec he prelude',hc,hq⟩

theorem meets {lim : Limits} {P : Program} {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P p d vals μ T R) (prelude' : Program) :
    Meets lim (program prelude' P) (prelude'.length+p) d vals μ T R := by
  obtain ⟨body,hbody,he⟩ := h
  exact ⟨relocate prelude'.length body,lookup hbody prelude',ends he prelude'⟩

end ThreeSum.ReportingHostRelocation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


