-- Prove2me | solution 1 for CatalyticLib.divProg_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:16:40.237975+00:00
-- url     : https://prove2.me/submissions/0dc3a27d-e649-4495-8a10-59f23c10adf7

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

open CatalyticLib CatalyticMatching.General CatalyticMatching.Impl

theorem solution {R : ℕ} {x : List Bool} {w : ℕ} (num b q : Fin R) (h1 : num ≠ q) (h2 : b ≠ q) (h3 : b ≠ num) (s : St R)
    (hb : 0 < s.reg b) (hv : s.reg num < 2 ^ w) :
    ∃ s' t, Exec x w (divProg num b q) s s' t ∧ s'.reg q = s.reg num / s.reg b ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out ∧ t ≤ 3 * s.reg num + 4 := by
  generalize hM : s.reg num = M at hv ⊢
  generalize hB : s.reg b = B at hb ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.lt num b))
    (p := .seq (.op (.sub num b)) (.op (.inc q)))
    (fun s' => s'.reg num + s'.reg q * B = M ∧ s'.reg b = B ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ s'.ih = s.ih ∧ s'.cat = s.cat ∧
      s'.out = s.out)
    (fun s' => s'.reg num) 2
    (by
      rintro s' ⟨hinv, hbb, hfr, hih, hcat, hout⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hbb] at hc
      have hq : s'.reg q ≤ s'.reg q * B := Nat.le_mul_of_pos_right _ hb
      have hmod : (s'.reg q + 1) % 2 ^ w = s'.reg q + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hbb, hmod]
        rw [add_one_mul]; omega
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hbb]
      · intro r hr1 hr2
        simp [Op.sem, setReg, Function.update_apply, hr1, hr2]
        exact hfr r hr1 hr2
      · simpa [Op.sem, setReg] using hih
      · simpa [Op.sem, setReg] using hcat
      · simpa [Op.sem, setReg] using hout
      · simp [Op.sem, setReg, Function.update_apply, h1, h1.symm, hbb]; omega)
  obtain ⟨s', t, he, ⟨⟨hinv, hbb, hfr, hih, hcat, hout⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr q) s)
    ⟨by simp [Op.sem, setReg, Function.update_apply, h1, hM],
     by simp [Op.sem, setReg, Function.update_apply, h2, hB],
     by
      intro r hr1 hr2
      simp [Op.sem, setReg, Function.update_apply, hr1],
     by simp [Op.sem, setReg], by simp [Op.sem, setReg], by simp [Op.sem, setReg]⟩
  simp only [Cond.eval, Bool.not_eq_false', decide_eq_true_eq, hbb] at hc
  refine ⟨s', _, .seq (.op _ _) he, ?_, hfr, hih, hcat, hout, ?_⟩
  · rw [← hinv, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, Nat.zero_add]
  · have h0 : (Op.sem x w (.clr q) s).reg num = M := by
      simp [Op.sem, setReg, Function.update_apply, h1, hM]
    rw [h0] at ht
    omega
