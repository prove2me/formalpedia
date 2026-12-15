-- Prove2me | solution 1 for CatalyticLib.inCLP_of_program
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:44:06.361469+00:00
-- url     : https://prove2.me/submissions/bf3c1fe0-92ae-4461-90ea-31620605e40b

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction
import Definitions.hex_4d.hex_86.Def_CMatch_COMP

open CatalyticMatching.General CatalyticMatching.Impl

namespace CLPOfProg

variable {R : ℕ} {x : List Bool} {w : ℕ}

/-- Every op preserves the length of the catalytic tape. -/
theorem exec_cat_length {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    s'.cat.length = s.cat.length := by
  induction h with
  | skip => rfl
  | op o s => cases o <;> simp [Op.sem, setReg]
  | seq _ _ ih₁ ih₂ => omega
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => rfl
  | loopT _ _ _ ih₁ ih₂ => omega

theorem logBudget_succ_le (n : ℕ) : logBudget n + 1 ≤ (n + 2) ^ 2 := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  nlinarith

theorem time_le (n A q t t' : ℕ) (ht : t ≤ (n + 2) ^ q)
    (ht' : t' ≤ A * (logBudget n + 1) * (t + n + 2)) : t' ≤ (n + 2) ^ (A + q + 4) := by
  have hA : A ≤ (n + 2) ^ A := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ (n + 2) ^ A := Nat.pow_le_pow_left (by omega) A
    omega
  have hlb := logBudget_succ_le n
  have hq1 : 1 ≤ (n + 2) ^ q := Nat.one_le_pow _ _ (by omega)
  have h3 : t + n + 2 ≤ (n + 2) ^ q * (n + 2) ^ 2 := by
    nlinarith [Nat.mul_le_mul_right (n ^ 2 + 4 * n + 3) hq1]
  calc t' ≤ A * (logBudget n + 1) * (t + n + 2) := ht'
    _ ≤ (n + 2) ^ A * (n + 2) ^ 2 * ((n + 2) ^ q * (n + 2) ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA hlb) h3
    _ = (n + 2) ^ (A + q + 4) := by ring

end CLPOfProg

open CLPOfProg in
theorem solution (D : List Bool → Prop) (Rel : List Bool → List Bool → Prop)
    (R c q : ℕ) (hR : 1 ≤ R) (hc : 1 ≤ c) (P : CatalyticMatching.Impl.Prog R)
    (p : Polynomial ℕ)
    (h : ∀ x : List Bool, D x → ∀ τ : List Bool, τ.length = p.eval x.length →
      ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
        CatalyticMatching.Impl.Exec x (c * CatalyticMatching.General.logBudget x.length) P
          (CatalyticMatching.Impl.initSt x τ) s' t ∧
        s'.cat = τ ∧ Rel x s'.out ∧ t ≤ (x.length + 2) ^ q) :
    CatalyticMatching.General.InCLP D Rel := by
  obtain ⟨M, A, B, hM⟩ := CatalyticMatching.Impl.compileCorrect R c hR hc P
  refine ⟨M, max B 1, A + q + 4, p, le_max_right _ _, ?_⟩
  intro x hx τ hτ
  obtain ⟨s', t, hE, hcat, hrel, ht⟩ := h x hx τ hτ
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ := hM x τ s' t hE
  refine ⟨t', ?_, cfg, hrun, hst, by rw [hcc, hcat], by rw [hco]; exact hrel, ?_⟩
  · exact (time_le _ A q t t' ht ht').trans
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
  · intro s hs cf hcf
    exact lt_of_lt_of_le (hwb s hs cf hcf) (Nat.mul_le_mul_right _ (le_max_left _ _))

-- end
