-- Prove2me | solution 1 for ssc_tm_run_reaches
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:05.475272+00:00
-- url     : https://prove2.me/submissions/e88543ab-33d5-4beb-8ab6-5c58dddb4af3

import Definitions.hex_cd.hex_b0.Def_SscMachines


theorem solution {q : ℕ} (M : Ssc.Machine q) (input : List Ssc.Symbol)
    {t : ℕ} {c : Ssc.Cfg q} {p : ℤ} (h : Ssc.after M input t = some (c,p)) :
    Turing.TM0.Reaches M (Turing.TM0.init input) c := by
  induction t generalizing c p with
  | zero =>
    have hc : Turing.TM0.init input = c := congrArg Prod.fst (Option.some.inj h)
    rw [← hc]
    exact Relation.ReflTransGen.refl
  | succ t ih =>
    cases prev : Ssc.after M input t with
    | none => simp [Ssc.after, prev] at h
    | some pair =>
      obtain ⟨d, x⟩ := pair
      cases st : Turing.TM0.step M d with
      | none => simp [Ssc.after, prev, st] at h
      | some e =>
        have hc : e = c := by
          have hpair : (e, x + Ssc.displacement M d) = (c,p) := by
            simpa [Ssc.after, prev, st] using h
          exact congrArg Prod.fst hpair
        subst c
        exact (ih prev).tail st
