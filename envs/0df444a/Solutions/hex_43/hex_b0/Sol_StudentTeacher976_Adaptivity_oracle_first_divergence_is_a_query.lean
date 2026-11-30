-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.oracle_first_divergence_is_a_query
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:38:27.207552+00:00
-- url     : https://prove2.me/submissions/d04289c8-0418-4099-a4a8-bf84fa4010aa

import Theorems.hex_72.hex_de.Thm_StudentTeacher976_Adaptivity_oracle_query_bit_length_le_elapsed_time

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleFirstDivergence
open QAdvFew.PoQOracle

private theorem one_step (M : OTM) (O J : Oracle) (c : M.Cfg)
    (h : c.state = 3 → J (OTM.readBits c.query c.qhi) = O (OTM.readBits c.query c.qhi)) :
    M.step J c = M.step O c := by
  by_cases hh : c.state = 1 ∨ c.state = 2
  · simp only [OTM.step,if_pos hh]
  · by_cases hq : c.state = 3
    · simp only [OTM.step,if_neg hh,if_pos hq,h hq]
    · simp only [OTM.step,if_neg hh,if_neg hq]

theorem first_divergence (M : OTM) (O J : Oracle) (x : Word) (T : ℕ)
    (hne : M.runCfg J x T ≠ M.runCfg O x T) :
    ∃ t, t < T ∧
      (∀ s, s ≤ t → M.runCfg J x s = M.runCfg O x s) ∧
      (let c := M.runCfg O x t;
        c.state = 3 ∧
        J (OTM.readBits c.query c.qhi) ≠ O (OTM.readBits c.query c.qhi) ∧
        (OTM.readBits c.query c.qhi).length ≤ t ∧
        M.runCfg J x (t+1) ≠ M.runCfg O x (t+1)) := by
  classical
  have hex : ∃ s, M.runCfg J x s ≠ M.runCfg O x s := ⟨T,hne⟩
  let e := Nat.find hex
  have he : M.runCfg J x e ≠ M.runCfg O x e := Nat.find_spec hex
  have heT : e ≤ T := Nat.find_min' hex hne
  have he0 : e ≠ 0 := by
    intro h
    apply he
    rw [h]
    rfl
  let t := e-1
  have hsucc : t+1=e := by omega
  have ht : t < T := by omega
  have hbefore : ∀ s, s ≤ t → M.runCfg J x s = M.runCfg O x s := by
    intro s hs
    by_contra h
    exact (Nat.find_min hex (by omega)) h
  have hnext : M.runCfg J x (t+1) ≠ M.runCfg O x (t+1) := by
    simpa only [hsucc] using he
  have hstep : M.step J (M.runCfg O x t) ≠ M.step O (M.runCfg O x t) := by
    intro h
    apply hnext
    simp only [OTM.runCfg,Function.iterate_succ_apply']
    change M.step J (M.runCfg J x t) = M.step O (M.runCfg O x t)
    rw [hbefore t le_rfl]
    exact h
  have hstate : (M.runCfg O x t).state = 3 := by
    by_contra hn
    exact hstep (one_step M O J _ (fun hs => False.elim (hn hs)))
  have hanswer : J (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi) ≠
      O (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi) := by
    intro h
    exact hstep (one_step M O J _ (fun _ => h))
  exact ⟨t,ht,hbefore,hstate,hanswer,oracle_query_bit_length_le_elapsed_time M O x t,hnext⟩
end StudentTeacher976.Adaptivity.OracleFirstDivergence
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (M : OTM) (O J : Oracle) (x : Word) (T : ℕ)
    (hne : M.runCfg J x T ≠ M.runCfg O x T) :
    ∃ t, t < T ∧
      (∀ s, s ≤ t → M.runCfg J x s = M.runCfg O x s) ∧
      (let c := M.runCfg O x t;
        c.state = 3 ∧
        J (OTM.readBits c.query c.qhi) ≠ O (OTM.readBits c.query c.qhi) ∧
        (OTM.readBits c.query c.qhi).length ≤ t ∧
        M.runCfg J x (t+1) ≠ M.runCfg O x (t+1)) := OracleFirstDivergence.first_divergence M O J x T hne
end
