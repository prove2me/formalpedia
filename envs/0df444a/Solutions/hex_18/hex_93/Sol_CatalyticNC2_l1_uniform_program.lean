-- Prove2me | solution 1 for CatalyticNC2.l1_uniform_program
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:12:18.726002+00:00
-- url     : https://prove2.me/submissions/da09698f-af8c-4f0b-9d6e-ba76984b0588

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Theorems.hex_18.hex_dc.Thm_CatalyticNC2_l1_virtual_input
import Theorems.hex_38.hex_cb.Thm_CatalyticNC2_l1_transducer_reader
import Theorems.hex_7f.hex_f8.Thm_CatalyticNC2_l1_core_home

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace UniProg

/-! ### Generic facts about the register language -/

section Generic

variable {R : ℕ} {x : List Bool} {w : ℕ}

theorem setReg_bound (s : St R) (r0 : Fin R) (v : ℕ) (hv : v < 2 ^ w)
    (hs : ∀ r, s.reg r < 2 ^ w) : ∀ r, (setReg s r0 v).reg r < 2 ^ w := by
  intro r
  simp only [setReg, Function.update_apply]
  split
  · exact hv
  · exact hs r

/-- Every operation keeps all registers below `2 ^ w`. -/
theorem opBound (o : Op R) {s : St R} (hs : ∀ r, s.reg r < 2 ^ w) :
    ∀ r, (Op.sem x w o s).reg r < 2 ^ w := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  cases o with
  | inc r => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | dec r => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hs r)) hs
  | clr r => exact setReg_bound _ _ _ hp hs
  | mov r t => exact setReg_bound _ _ _ (hs t) hs
  | add r t => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | sub r t => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hs r)) hs
  | shl r => exact setReg_bound _ _ _ (Nat.mod_lt _ hp) hs
  | shr r => exact setReg_bound _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (hs r)) hs
  | inL => exact hs
  | inR => exact hs
  | catL => exact hs
  | catR => exact hs
  | catW b => exact hs
  | emit b => exact hs

/-- Every program keeps all registers below `2 ^ w`. -/
theorem regBound {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    (∀ r, s.reg r < 2 ^ w) → ∀ r, s'.reg r < 2 ^ w := by
  induction h with
  | skip s => exact id
  | op o s => exact fun hs => opBound o hs
  | seq _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => exact id
  | loopT _ _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)

theorem opIh (o : Op R) {s : St R} (hs : s.ih ≤ x.length + 1) :
    (Op.sem x w o s).ih ≤ x.length + 1 := by
  cases o with
  | inc r => exact hs
  | dec r => exact hs
  | clr r => exact hs
  | mov r t => exact hs
  | add r t => exact hs
  | sub r t => exact hs
  | shl r => exact hs
  | shr r => exact hs
  | inL => exact le_trans (Nat.sub_le _ _) hs
  | inR =>
    show (if s.ih ≤ x.length then s.ih + 1 else s.ih) ≤ x.length + 1
    split
    · omega
    · exact hs
  | catL => exact hs
  | catR => exact hs
  | catW b => exact hs
  | emit b => exact hs

/-- Every program keeps the input head in range. -/
theorem ihBound {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    s.ih ≤ x.length + 1 → s'.ih ≤ x.length + 1 := by
  induction h with
  | skip s => exact id
  | op o s => exact fun hs => opIh o hs
  | seq _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => exact id
  | loopT _ _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)

/-- Operations that only touch registers. -/
def opReg : Op R → Prop
  | .inc _ => True
  | .dec _ => True
  | .clr _ => True
  | .mov _ _ => True
  | .add _ _ => True
  | .sub _ _ => True
  | .shl _ => True
  | .shr _ => True
  | _ => False

/-- Programs that only touch registers. -/
def progReg : Prog R → Prop
  | .skip => True
  | .op o => opReg o
  | .seq p q => progReg p ∧ progReg q
  | .ite _ p q => progReg p ∧ progReg q
  | .loop _ p => progReg p

theorem regOnly {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    progReg P → s'.ih = s.ih ∧ s'.ch = s.ch ∧ s'.cat = s.cat ∧ s'.out = s.out := by
  induction h with
  | skip s => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | op o s =>
    intro hp
    cases o <;> first
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | exact absurd hp (by simp [progReg, opReg])
  | seq _ _ ih₁ ih₂ =>
    intro hp
    obtain ⟨a1, a2, a3, a4⟩ := ih₁ hp.1
    obtain ⟨b1, b2, b3, b4⟩ := ih₂ hp.2
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  | iteT _ _ ih => exact fun hp => ih hp.1
  | iteF _ _ ih => exact fun hp => ih hp.2
  | loopF _ => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | loopT _ _ _ ih₁ ih₂ =>
    intro hp
    obtain ⟨a1, a2, a3, a4⟩ := ih₁ hp
    obtain ⟨b1, b2, b3, b4⟩ := ih₂ hp
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

theorem inc_self (s : St R) (r : Fin R) :
    (Op.sem x w (.inc r) s).reg r = (s.reg r + 1) % 2 ^ w := by simp [Op.sem, setReg]

theorem inc_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.inc r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem dec_self (s : St R) (r : Fin R) :
    (Op.sem x w (.dec r) s).reg r = s.reg r - 1 := by simp [Op.sem, setReg]

theorem dec_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.dec r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem clr_self (s : St R) (r : Fin R) :
    (Op.sem x w (.clr r) s).reg r = 0 := by simp [Op.sem, setReg]

theorem clr_ne (s : St R) (r q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.clr r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem mov_self (s : St R) (r t : Fin R) :
    (Op.sem x w (.mov r t) s).reg r = s.reg t := by simp [Op.sem, setReg]

theorem mov_ne (s : St R) (r t q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.mov r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem add_self (s : St R) (r t : Fin R) :
    (Op.sem x w (.add r t) s).reg r = (s.reg r + s.reg t) % 2 ^ w := by simp [Op.sem, setReg]

theorem add_ne (s : St R) (r t q : Fin R) (h : q ≠ r) :
    (Op.sem x w (.add r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

/-- `dst := Nat.log 2 src`, clobbering `tmp`. -/
def logProg (src dst tmp : Fin R) : Prog R :=
  .seq (.op (.mov tmp src)) (.seq (.op (.shr tmp)) (.seq (.op (.clr dst))
    (.loop (.neg (.zero tmp)) (.seq (.op (.inc dst)) (.op (.shr tmp))))))

theorem logProg_spec (src dst tmp : Fin R) (hdt : dst ≠ tmp) (s : St R)
    (hv : s.reg src < 2 ^ w) :
    ∃ s' t, Exec x w (logProg src dst tmp) s s' t ∧ s'.reg dst = Nat.log 2 (s.reg src) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q) ∧
      t ≤ 3 * Nat.log 2 (s.reg src) + 6 := by
  generalize hvdef : s.reg src = v at hv ⊢
  have hlv : Nat.log 2 v ≤ v := Nat.log_le_self 2 v
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero tmp))
    (p := .seq (.op (.inc dst)) (.op (.shr tmp)))
    (fun s' => s'.reg dst ≤ Nat.log 2 v ∧ s'.reg tmp = v / 2 ^ (s'.reg dst + 1) ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.reg q = s.reg q))
    (fun s' => Nat.log 2 v - s'.reg dst) 2
    (by
      rintro s' ⟨hj, htmp, hfr⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      have hpow : 2 ^ (s'.reg dst + 1) ≤ v := by
        by_contra hlt
        exact hc (by rw [htmp]; exact Nat.div_eq_of_lt (by omega))
      have hj1 : s'.reg dst + 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) hpow
      have hmod : (s'.reg dst + 1) % 2 ^ w = s'.reg dst + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega
      · simp [Op.sem, setReg, hdt, hdt.symm, hmod, htmp]
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      · intro q h1 h2
        simp [Op.sem, setReg, Function.update_apply, h1, h2]
        exact hfr q h1 h2
      · simp [Op.sem, setReg, Function.update_apply, hdt, hmod]; omega)
  obtain ⟨s', t, he, ⟨⟨hj, htmp, hfr⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s)))
    ⟨by simp [Op.sem, setReg],
     by simp [Op.sem, setReg, hdt.symm, hvdef],
     by
      intro q h1 h2
      simp [Op.sem, setReg, h1, h2]⟩
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine ⟨s', _, .seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) he)), ?_, hfr, ?_⟩
  · have hlt : v < 2 ^ (s'.reg dst + 1) := by
      by_contra hge
      have := Nat.div_pos (Nat.le_of_not_lt hge) (by positivity : 0 < 2 ^ (s'.reg dst + 1))
      omega
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; simpa using hj
    · have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
  · have h0 : (Op.sem x w (.clr dst) (Op.sem x w (.shr tmp) (Op.sem x w (.mov tmp src) s))).reg dst
        = 0 := by simp [Op.sem, setReg]
    rw [h0] at ht
    omega

/-- `q := num / b`, clobbering `num`. -/
def divProg (num b q : Fin R) : Prog R :=
  .seq (.op (.clr q)) (.loop (.neg (.lt num b)) (.seq (.op (.sub num b)) (.op (.inc q))))

theorem divProg_spec (num b q : Fin R) (h1 : num ≠ q) (h2 : b ≠ q) (h3 : b ≠ num) (s : St R)
    (hb : 0 < s.reg b) (hv : s.reg num < 2 ^ w) :
    ∃ s' t, Exec x w (divProg num b q) s s' t ∧ s'.reg q = s.reg num / s.reg b ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r) ∧ t ≤ 3 * s.reg num + 4 := by
  generalize hM : s.reg num = M at hv ⊢
  generalize hB : s.reg b = B at hb ⊢
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.lt num b))
    (p := .seq (.op (.sub num b)) (.op (.inc q)))
    (fun s' => s'.reg num + s'.reg q * B = M ∧ s'.reg b = B ∧
      (∀ r, r ≠ q → r ≠ num → s'.reg r = s.reg r))
    (fun s' => s'.reg num) 2
    (by
      rintro s' ⟨hinv, hbb, hfr⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hbb] at hc
      have hq : s'.reg q ≤ s'.reg q * B := Nat.le_mul_of_pos_right _ hb
      have hmod : (s'.reg q + 1) % 2 ^ w = s'.reg q + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨_, 2, .seq (.op _ _) (.op _ _), ⟨⟨?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
      · simp [Op.sem, setReg, h1, h1.symm, hbb, hmod]
        rw [add_one_mul]; omega
      · simp [Op.sem, setReg, Function.update_apply, h2, h3, hbb]
      · intro r hr1 hr2
        simp [Op.sem, setReg, Function.update_apply, hr1, hr2]
        exact hfr r hr1 hr2
      · simp [Op.sem, setReg, h1, h1.symm, hbb]; omega)
  obtain ⟨s', t, he, ⟨⟨hinv, hbb, hfr⟩, hc⟩, ht⟩ := hloop
    (Op.sem x w (.clr q) s)
    ⟨by simp [Op.sem, setReg, h1, hM],
     by simp [Op.sem, setReg, h2, hB],
     by
      intro r hr1 hr2
      simp [Op.sem, setReg, hr1]⟩
  simp only [Cond.eval, Bool.not_eq_false', decide_eq_true_eq, hbb] at hc
  refine ⟨s', _, .seq (.op _ _) he, ?_, hfr, ?_⟩
  · rw [← hinv, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, Nat.zero_add]
  · have h0 : (Op.sem x w (.clr q) s).reg num = M := by
      simp [Op.sem, setReg, h1, hM]
    rw [h0] at ht
    omega

end Generic

/-! ### Arithmetic -/

theorem lb_facts (n : ℕ) : n + 2 < 2 ^ logBudget n ∧ 2 ^ logBudget n ≤ 2 * (n + 2) ∧
    2 ≤ logBudget n ∧ logBudget n ≤ n + 2 := by
  have h1 : n + 2 < 2 ^ logBudget n := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h3 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h4 := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
  refine ⟨h1, ?_, ?_, ?_⟩
  · unfold logBudget; rw [pow_succ]; omega
  · unfold logBudget; omega
  · unfold logBudget; omega

theorem ceil_div (D b : ℕ) (hb : 1 ≤ b) : D ≤ (D + (b - 1)) / b * b := by
  have h1 := Nat.div_add_mod (D + (b - 1)) b
  have h2 := Nat.mod_lt (D + (b - 1)) (show b > 0 by omega)
  rw [Nat.mul_comm b _] at h1
  omega

theorem width_facts (n k m D cr c₀ W X : ℕ) (hm : m ≤ (n + 2) ^ k) (hD : D + 1 ≤ m)
    (hW : (cr + c₀ * (k + 2) + (k + 3)) * (logBudget n + X) ≤ W) :
    cr * logBudget n ≤ W ∧ c₀ * (logBudget m + logBudget n + X) ≤ W ∧ n + 2 < 2 ^ W ∧
      m + 2 < 2 ^ W ∧ D + logBudget n < 2 ^ W := by
  obtain ⟨hNb, -, hb2, hbN⟩ := lb_facts n
  generalize logBudget n = b at *
  have hpk : (n + 2) ^ k ≤ 2 ^ (b * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hNb.le k
  have h4 : 4 ≤ 2 ^ b :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hb2)
  have h1k : 1 ≤ 2 ^ (b * k) := Nat.one_le_two_pow
  have hm2 : m + 2 < 2 ^ (b * (k + 1)) := by
    have e : 2 ^ (b * (k + 1)) = 2 ^ (b * k) * 2 ^ b := by rw [mul_add, mul_one, pow_add]
    have e2 : 2 ^ (b * k) * 4 ≤ 2 ^ (b * k) * 2 ^ b := Nat.mul_le_mul_left _ h4
    rw [e]; omega
  have hlm : logBudget m ≤ b * (k + 1) := by
    unfold logBudget
    exact Nat.log_lt_of_lt_pow (by omega) hm2
  have hDb : D + b < 2 ^ (b * (k + 2)) := by
    have e : 2 ^ (b * (k + 2)) = 2 ^ (b * (k + 1)) * 2 ^ b := by
      rw [show k + 2 = (k + 1) + 1 from rfl, mul_add b (k + 1) 1, mul_one, pow_add]
    have e2 : 2 ^ (b * (k + 1)) * 2 ≤ 2 ^ (b * (k + 1)) * 2 ^ b :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : 2 * 2 ^ b ≤ 2 ^ (b * (k + 1)) * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
    rw [e]; omega
  have hcb : b * (k + 2) ≤ W := by
    calc b * (k + 2) = (k + 2) * b := Nat.mul_comm _ _
      _ ≤ (cr + c₀ * (k + 2) + (k + 3)) * (b + X) :=
        Nat.mul_le_mul (by omega) (Nat.le_add_right b X)
      _ ≤ W := hW
  have hpW : 2 ^ (b * (k + 2)) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hcb
  have hp1 : 2 ^ (b * (k + 1)) ≤ 2 ^ (b * (k + 2)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  have hp0 : 2 ^ b ≤ 2 ^ (b * (k + 2)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨?_, ?_, by omega, by omega, by omega⟩
  · exact le_trans (Nat.mul_le_mul (by omega) (Nat.le_add_right b X)) hW
  · have e1 : logBudget m + b + X ≤ (k + 2) * (b + X) := by
      have : (k + 2) * (b + X) = b * (k + 1) + b + X + (k + 1) * X := by ring
      omega
    calc c₀ * (logBudget m + b + X) ≤ c₀ * ((k + 2) * (b + X)) := Nat.mul_le_mul_left _ e1
      _ = (c₀ * (k + 2)) * (b + X) := by ring
      _ ≤ (cr + c₀ * (k + 2) + (k + 3)) * (b + X) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ W := hW

theorem cat_fact (n k k₀ m : ℕ) (hm : m ≤ (n + 2) ^ k) :
    m ^ k₀ * 2 ^ (k₀ * logBudget n) ≤ (n + 2) ^ (k * k₀ + 2 * k₀) := by
  obtain ⟨-, hb, -, -⟩ := lb_facts n
  have h1 : m ^ k₀ ≤ (n + 2) ^ (k * k₀) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hm k₀
  have h2 : 2 ^ (k₀ * logBudget n) ≤ (n + 2) ^ (2 * k₀) := by
    rw [mul_comm k₀, pow_mul, pow_mul]
    refine Nat.pow_le_pow_left (le_trans hb ?_) k₀
    rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  rw [pow_add]; exact Nat.mul_le_mul h1 h2

theorem core_time_fact (m b X k₀ Ne t : ℕ) (h : m ^ k₀ * 2 ^ (k₀ * b) ≤ Ne)
    (ht : t ≤ m ^ k₀ * 2 ^ (k₀ * (b + X))) : t ≤ Ne * 2 ^ (k₀ * X) := by
  calc t ≤ m ^ k₀ * 2 ^ (k₀ * (b + X)) := ht
    _ = m ^ k₀ * 2 ^ (k₀ * b) * 2 ^ (k₀ * X) := by rw [mul_add, pow_add, mul_assoc]
    _ ≤ Ne * 2 ^ (k₀ * X) := Nat.mul_le_mul_right _ h

theorem header_time_fact (n k D m B th : ℕ) (hm : m ≤ (n + 2) ^ k) (hD : D + 1 ≤ m)
    (hB : 1 ≤ B)
    (hth : th ≤ 3 * Nat.log 2 (n + 2) + 3 * (D + logBudget n) + (D + 1) * (B + 2) +
      (m + 1) * (B + 2) + 2 * B + 25) :
    th ≤ 40 * ((n + 2) * ((n + 2) ^ k * B)) := by
  obtain ⟨-, -, -, hbN⟩ := lb_facts n
  have hlb : Nat.log 2 (n + 2) + 1 = logBudget n := rfl
  generalize logBudget n = b at *
  generalize Nat.log 2 (n + 2) = l at *
  generalize hMd : (n + 2) ^ k = M at *
  have hM : 1 ≤ M := by rw [← hMd]; exact Nat.one_le_pow _ _ (by omega)
  have hQ1 : M ≤ M * B := Nat.le_mul_of_pos_right _ hB
  have hQ2 : B ≤ M * B := Nat.le_mul_of_pos_left _ hM
  have e1 : (D + 1) * (B + 2) ≤ M * B + 2 * M := by
    calc (D + 1) * (B + 2) ≤ M * (B + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = M * B + 2 * M := by ring
  have e2 : (m + 1) * (B + 2) ≤ M * B + 2 * M + B + 2 := by
    calc (m + 1) * (B + 2) ≤ (M + 1) * (B + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = M * B + 2 * M + B + 2 := by ring
  have hNQ1 : n + 2 ≤ (n + 2) * (M * B) := Nat.le_mul_of_pos_right _ (by omega)
  have hNQ2 : 2 * (M * B) ≤ (n + 2) * (M * B) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem final_time (N k qr A e k₀ X th t' T : ℕ) (hN : 2 ≤ N)
    (hth : th ≤ 40 * (N * (N ^ k * N ^ qr)))
    (hT : T ≤ N ^ e * 2 ^ (k₀ * X))
    (ht' : t' ≤ A * (N ^ qr + 1) * (T + 1)) :
    th + t' ≤ N ^ (10 + k + qr + A + e + k₀) * 2 ^ ((10 + k + qr + A + e + k₀) * X) := by
  have hN0 : 0 < N := by omega
  have hZ0 : 1 ≤ 2 ^ (k₀ * X) := Nat.one_le_two_pow
  have hfin : 2 ^ (k₀ * X) ≤ 2 ^ ((10 + k + qr + A + e + k₀) * X) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  generalize 2 ^ (k₀ * X) = Z at *
  have hB : 1 ≤ N ^ qr := Nat.one_le_pow _ _ hN0
  have hNe : 1 ≤ N ^ e := Nat.one_le_pow _ _ hN0
  have h40 : 40 ≤ N ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hN 6)
  have hA : A ≤ N ^ A := le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hN A)
  have h4 : 4 ≤ N ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hN 2)
  have e1 : th ≤ N ^ (7 + k + qr) := by
    calc th ≤ 40 * (N * (N ^ k * N ^ qr)) := hth
      _ ≤ N ^ 6 * (N * (N ^ k * N ^ qr)) := Nat.mul_le_mul_right _ h40
      _ = N ^ (7 + k + qr) := by ring
  have e2 : t' ≤ N ^ (2 + A + qr + e) * Z := by
    have hNZ : 1 ≤ N ^ e * Z := Nat.mul_le_mul hNe hZ0
    have hT1 : T + 1 ≤ 2 * (N ^ e * Z) := by omega
    calc t' ≤ A * (N ^ qr + 1) * (T + 1) := ht'
      _ ≤ N ^ A * (2 * N ^ qr) * (2 * (N ^ e * Z)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (by omega)) hT1
      _ = 4 * (N ^ A * N ^ qr * N ^ e * Z) := by ring
      _ ≤ N ^ 2 * (N ^ A * N ^ qr * N ^ e * Z) := Nat.mul_le_mul_right _ h4
      _ = N ^ (2 + A + qr + e) * Z := by ring
  have e3 : N ^ (7 + k + qr) ≤ N ^ (9 + k + qr + A + e) :=
    Nat.pow_le_pow_right hN0 (by omega)
  have e4 : N ^ (2 + A + qr + e) ≤ N ^ (9 + k + qr + A + e) :=
    Nat.pow_le_pow_right hN0 (by omega)
  calc th + t' ≤ N ^ (9 + k + qr + A + e) * Z + N ^ (9 + k + qr + A + e) * Z :=
        Nat.add_le_add (le_trans e1 (le_trans e3 (Nat.le_mul_of_pos_right _ hZ0)))
          (le_trans e2 (Nat.mul_le_mul_right _ e4))
    _ = 2 * (N ^ (9 + k + qr + A + e) * Z) := by ring
    _ ≤ N * (N ^ (9 + k + qr + A + e) * Z) := Nat.mul_le_mul_right _ hN
    _ = N ^ (10 + k + qr + A + e) * Z := by ring
    _ ≤ N ^ (10 + k + qr + A + e + k₀) * 2 ^ ((10 + k + qr + A + e + k₀) * X) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hN0 (by omega)) hfin

/-! ### The transducer emits at most one symbol per step -/

theorem toList_len (o : Option Bool) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem step_out (M : Machine) (x : List Bool) (c c' : Configuration M)
    (h : M.step x c = some c') : c'.output.length ≤ c.output.length + 1 := by
  unfold Machine.step at h
  split at h
  · cases h; omega
  · dsimp only at h
    split_ifs at h <;>
      (cases h; rw [List.length_append]; exact Nat.add_le_add_left (toList_len _) _)

theorem run_out_len (M : Machine) (x τ : List Bool) :
    ∀ (t : ℕ) (c : Configuration M), M.run x τ t = some c → c.output.length ≤ t := by
  intro t
  induction t with
  | zero =>
    intro c h
    change some (M.initial τ) = some c at h
    cases h
    simp [Machine.initial]
  | succ t ih =>
    intro c h
    cases hr : M.run x τ t with
    | none =>
      rw [Machine.run, hr] at h
      cases h
    | some c0 =>
      rw [Machine.run, hr] at h
      change M.step x c0 = some c at h
      have h1 := ih c0 hr
      have h2 := step_out M x c0 c h
      omega

theorem eval_len {M : Machine} {x τ out : List Bool} {S T : ℕ}
    (h : Evaluates M x τ out S T) : out.length ≤ T := by
  obtain ⟨t, ht, c, hrun, -, -, hout, -⟩ := h
  rw [← hout]
  exact le_trans (run_out_len M x τ t c hrun) ht

/-! ### The encoding -/

theorem encode_eq (I : Instance) :
    ∃ rest, I.encode = List.replicate I.depthBound true ++ false :: rest :=
  ⟨unary I.gates.length ++ I.gates.flatMap Gate.encode ++ unary I.input.length ++ I.input ++
    unary I.output, by simp [Instance.encode, unary]⟩

theorem getElem_rep (k : ℕ) (rest : List Bool) :
    (∀ i < k, (List.replicate k true ++ false :: rest)[i]? = some true) ∧
    (List.replicate k true ++ false :: rest)[k]? = some false := by
  constructor
  · intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem?_append_right (by simp)]; simp

theorem sym_in (y : List Bool) (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ y.length) :
    symCode (symAt y p) ≠ 0 := by
  have hp : p ≠ 0 := by omega
  have hlt : p - 1 < y.length := by omega
  simp only [symAt, hp, if_false, List.getElem?_eq_getElem hlt]
  cases y[p - 1] <;> simp [symCode]

theorem sym_end (y : List Bool) : symCode (symAt y (y.length + 1)) = 0 := by
  simp [symAt, symCode]

theorem sym_true (y : List Bool) (p : ℕ) (h1 : 1 ≤ p) (h : y[p - 1]? = some true) :
    symCode (symAt y p) = 2 := by
  have hp : p ≠ 0 := by omega
  simp [symAt, hp, h, symCode]

theorem sym_false (y : List Bool) (p : ℕ) (h1 : 1 ≤ p) (h : y[p - 1]? = some false) :
    symCode (symAt y p) = 1 := by
  have hp : p ≠ 0 := by omega
  simp [symAt, hp, h, symCode]

/-! ### The header -/

/-- Embedded copy of the core's register `k`. -/
abbrev em (E k : ℕ) : Fin (NR + (E + 2)) := Fin.castAdd (E + 2) (rg k)

/-- The virtual head position register. -/
abbrev pos (E : ℕ) : Fin (NR + (E + 2)) := Fin.natAdd NR 0

/-- The reader's result register. -/
abbrev res (E : ℕ) : Fin (NR + (E + 2)) := Fin.natAdd NR 1

theorem cast_ne_nat (E : ℕ) (r : Fin NR) (j : Fin (E + 2)) :
    Fin.castAdd (E + 2) r ≠ Fin.natAdd NR j := by
  intro he
  have h1 : r.val = NR + j.val := congrArg Fin.val he
  have h2 : r.val < NR := r.isLt
  omega

theorem em_ne (E : ℕ) {i j : ℕ} (h : i % 512 ≠ j % 512) : em E i ≠ em E j := by
  intro he
  have h1 : i % NR = j % NR := congrArg Fin.val he
  exact h h1

/-- Scan the virtual input from position `1` while the condition `c` (a test of the
reader's result) holds. -/
def scanProg (E : ℕ) (Rd : Prog (NR + (E + 2))) (c : Cond (NR + (E + 2))) :
    Prog (NR + (E + 2)) :=
  .seq (.op (.clr (pos E))) (.seq (.op (.inc (pos E))) (.seq Rd
    (.loop c (.seq (.op (.inc (pos E))) Rd))))

theorem scan_spec {E : ℕ} {w y : List Bool} {W B : ℕ} (Rd : Prog (NR + (E + 2)))
    (hRd : ReaderOK NR E Rd w y W B) (c : Cond (NR + (E + 2))) (g : ℕ → Bool)
    (hc : ∀ ŝ : St (NR + (E + 2)), c.eval w ŝ = g (ŝ.reg (res E)))
    (m : ℕ) (hm : m ≤ y.length) (hyW : y.length + 2 ≤ 2 ^ W)
    (h1 : ∀ p, 1 ≤ p → p ≤ m → g (symCode (symAt y p)) = true)
    (h2 : g (symCode (symAt y (m + 1))) = false)
    (ŝ : St (NR + (E + 2))) (hok : ∀ r, ŝ.reg r < 2 ^ W) (hih : ŝ.ih ≤ w.length + 1) :
    ∃ ŝ' t, Exec w W (scanProg E Rd c) ŝ ŝ' t ∧ ŝ'.reg (pos E) = m + 1 ∧
      (∀ r : Fin NR, ŝ'.reg (Fin.castAdd (E + 2) r) = ŝ.reg (Fin.castAdd (E + 2) r)) ∧
      ŝ'.cat = ŝ.cat ∧ ŝ'.ch = ŝ.ch ∧ ŝ'.out = ŝ.out ∧
      t ≤ (m + 1) * (B + 2) + B + 2 := by
  generalize hs1 : Op.sem w W (.inc (pos E)) (Op.sem w W (.clr (pos E)) ŝ) = s1
  have hp1 : s1.reg (pos E) = 1 := by
    rw [← hs1, inc_self, clr_self]; exact Nat.mod_eq_of_lt (by omega)
  have hemb1 : ∀ r : Fin NR, s1.reg (Fin.castAdd (E + 2) r) = ŝ.reg (Fin.castAdd (E + 2) r) := by
    intro r
    rw [← hs1, inc_ne _ _ _ (cast_ne_nat E r 0), clr_ne _ _ _ (cast_ne_nat E r 0)]
  have hok1 : ∀ r, s1.reg r < 2 ^ W := by
    rw [← hs1]; exact opBound _ (opBound _ hok)
  have hcat1 : s1.cat = ŝ.cat := by rw [← hs1]; rfl
  have hch1 : s1.ch = ŝ.ch := by rw [← hs1]; rfl
  have hout1 : s1.out = ŝ.out := by rw [← hs1]; rfl
  have hih1 : s1.ih ≤ w.length + 1 := by rw [← hs1]; exact hih
  obtain ⟨s2, t2, he2, ⟨e2, p2, r2, k2, c2, d2, o2, i2⟩, ht2⟩ :=
    hRd s1 (fun j => hok1 _) (by rw [hp1]; omega) hih1
  have hloop := Terminates.loop (x := w) (w := W) (c := c)
    (p := .seq (.op (.inc (pos E))) Rd)
    (fun s' => ∃ p, 1 ≤ p ∧ p ≤ m + 1 ∧ s'.reg (pos E) = p ∧
      s'.reg (res E) = symCode (symAt y p) ∧
      (∀ j : Fin (E + 2), s'.reg (Fin.natAdd NR j) < 2 ^ W) ∧ s'.ih ≤ w.length + 1 ∧
      (∀ r : Fin NR, s'.reg (Fin.castAdd (E + 2) r) = ŝ.reg (Fin.castAdd (E + 2) r)) ∧
      s'.cat = ŝ.cat ∧ s'.ch = ŝ.ch ∧ s'.out = ŝ.out)
    (fun s' => m + 1 - s'.reg (pos E)) (B + 1)
    (by
      rintro s' ⟨p, hp1', hpm, hpos, hres, hscr, hih', hemb, hcat, hch, hout⟩ hcond
      rw [hc, hres] at hcond
      have hpm' : p ≤ m := by
        rcases Nat.lt_or_ge p (m + 1) with h | h
        · omega
        · have hpe : p = m + 1 := le_antisymm hpm h
          subst hpe
          rw [h2] at hcond
          exact absurd hcond (by simp)
      generalize hsa : Op.sem w W (.inc (pos E)) s' = sa
      have hpa : sa.reg (pos E) = p + 1 := by
        rw [← hsa, inc_self, hpos]; exact Nat.mod_eq_of_lt (by omega)
      have hscra : ∀ j : Fin (E + 2), sa.reg (Fin.natAdd NR j) < 2 ^ W := by
        intro j
        rw [← hsa]
        simp only [Op.sem, setReg, Function.update_apply]
        split
        · exact Nat.mod_lt _ (Nat.two_pow_pos W)
        · exact hscr j
      have hea : ∀ r : Fin NR,
          sa.reg (Fin.castAdd (E + 2) r) = s'.reg (Fin.castAdd (E + 2) r) := by
        intro r
        rw [← hsa, inc_ne _ _ _ (cast_ne_nat E r 0)]
      have hcata : sa.cat = s'.cat := by rw [← hsa]; rfl
      have hcha : sa.ch = s'.ch := by rw [← hsa]; rfl
      have houta : sa.out = s'.out := by rw [← hsa]; rfl
      have hiha : sa.ih ≤ w.length + 1 := by rw [← hsa]; exact hih'
      obtain ⟨sb, tb, heb, ⟨eb, pb, rb, kb, cb, db, ob, ib⟩, htb⟩ :=
        hRd sa hscra (by rw [hpa]; omega) hiha
      subst hsa
      refine ⟨sb, 1 + tb, .seq (.op _ _) heb, ⟨⟨p + 1, by omega, by omega, by rw [pb, hpa],
        by rw [rb, hpa], kb, ib, ?_, ?_, ?_, ?_⟩, ?_⟩, by omega⟩
      · intro r; rw [eb r, hea r, hemb r]
      · rw [cb, hcata, hcat]
      · rw [db, hcha, hch]
      · rw [ob, houta, hout]
      · show m + 1 - sb.reg (pos E) < m + 1 - s'.reg (pos E)
        rw [pb, hpa, hpos]; omega)
  obtain ⟨s3, t3, he3, ⟨⟨p, hp1', hpm, hpos, hres, -, -, hemb, hcat, hch, hout⟩, hcf⟩, ht3⟩ :=
    hloop s2 ⟨1, le_rfl, by omega, by rw [p2, hp1], by rw [r2, hp1], k2, i2,
      fun r => by rw [e2 r, hemb1 r], by rw [c2, hcat1], by rw [d2, hch1], by rw [o2, hout1]⟩
  rw [hc, hres] at hcf
  have hpe : p = m + 1 := by
    rcases Nat.lt_or_ge p (m + 1) with h | h
    · have := h1 p hp1' (by omega)
      rw [this] at hcf
      exact absurd hcf (by simp)
    · exact le_antisymm hpm h
  have hμ : m + 1 - s2.reg (pos E) = m := by rw [p2, hp1]; omega
  simp only [hμ] at ht3
  subst hs1
  refine ⟨s3, 1 + (1 + (t2 + t3)), .seq (.op _ _) (.seq (.op _ _) (.seq he2 he3)),
    by rw [hpos, hpe], hemb, hcat, hch, hout, ?_⟩
  have : (m + 1) * (B + 1 + 1) = (m + 1) * (B + 2) := rfl
  omega

/-- The header: establish the registers the core expects. -/
def header (E : ℕ) (Rd : Prog (NR + (E + 2))) : Prog (NR + (E + 2)) :=
  .seq (logProg (em E 0) (em E 1) (em E 5)) (.seq (.op (.inc (em E 1)))
  (.seq (scanProg E Rd (.neg (.odd (res E)))) (.seq (.op (.mov (em E 4) (pos E)))
  (.seq (.op (.dec (em E 4))) (.seq (.op (.add (em E 4) (em E 1)))
  (.seq (.op (.dec (em E 4))) (.seq (divProg (em E 4) (em E 1) (em E 2))
  (.seq (scanProg E Rd (.neg (.zero (res E)))) (.seq (.op (.mov (em E 0) (pos E)))
    (.op (.inc (em E 0))))))))))))

theorem init_ok {R : ℕ} (w τ : List Bool) (W : ℕ) (hNW : w.length + 2 < 2 ^ W) :
    ∀ r, (initSt w τ : St R).reg r < 2 ^ W := by
  intro r
  simp only [initSt]
  split
  · exact hNW
  · exact Nat.two_pow_pos W

theorem header_spec {E : ℕ} {w y : List Bool} {W B : ℕ} (Rd : Prog (NR + (E + 2)))
    (hRd : ReaderOK NR E Rd w y W B) (D : ℕ) (rest : List Bool)
    (hy : y = List.replicate D true ++ false :: rest) (τ : List Bool)
    (hNW : w.length + 2 < 2 ^ W) (hmW : y.length + 2 < 2 ^ W)
    (hDb : D + logBudget w.length < 2 ^ W) :
    ∃ ŝ t, Exec w W (header E Rd) (initSt w τ) ŝ t ∧
      ŝ.reg (em E 0) = y.length + 2 ∧ ŝ.reg (em E 1) = logBudget w.length ∧
      ŝ.reg (em E 2) = (D + (logBudget w.length - 1)) / logBudget w.length ∧
      ŝ.reg (em E 3) = 0 ∧ ŝ.reg (pos E) = y.length + 1 ∧
      ŝ.cat = τ ∧ ŝ.ch = 0 ∧ ŝ.out = [] ∧
      t ≤ 3 * Nat.log 2 (w.length + 2) + 3 * (D + logBudget w.length) + (D + 1) * (B + 2) +
        (y.length + 1) * (B + 2) + 2 * B + 25 := by
  obtain ⟨hD1, hD2⟩ := getElem_rep D rest
  rw [← hy] at hD1 hD2
  have hlen : y.length = D + 1 + rest.length := by rw [hy]; simp; omega
  obtain ⟨-, -, hb2, hbN⟩ := lb_facts w.length
  have hlbe : Nat.log 2 (w.length + 2) + 1 = logBudget w.length := rfl
  generalize logBudget w.length = b at *
  have h13 : em E 3 ≠ em E 1 := em_ne E (by decide)
  have h53 : em E 3 ≠ em E 5 := em_ne E (by decide)
  have h15 : em E 1 ≠ em E 5 := em_ne E (by decide)
  have h14 : em E 1 ≠ em E 4 := em_ne E (by decide)
  have h34 : em E 3 ≠ em E 4 := em_ne E (by decide)
  have h42 : em E 4 ≠ em E 2 := em_ne E (by decide)
  have h12 : em E 1 ≠ em E 2 := em_ne E (by decide)
  have h32 : em E 3 ≠ em E 2 := em_ne E (by decide)
  have h10 : em E 1 ≠ em E 0 := em_ne E (by decide)
  have h20 : em E 2 ≠ em E 0 := em_ne E (by decide)
  have h30 : em E 3 ≠ em E 0 := em_ne E (by decide)
  have hp0 : pos E ≠ em E 0 := (cast_ne_nat E (rg 0) 0).symm
  -- initial state
  generalize hs0 : (initSt w τ : St (NR + (E + 2))) = s0
  have a0 : s0.reg (em E 0) = w.length + 2 := by rw [← hs0]; rfl
  have a3 : s0.reg (em E 3) = 0 := by rw [← hs0]; rfl
  have ok0 : ∀ r, s0.reg r < 2 ^ W := by rw [← hs0]; exact init_ok w τ W hNW
  have i0 : s0.ih ≤ w.length + 1 := by rw [← hs0]; exact Nat.zero_le _
  have c0 : s0.cat = τ := by rw [← hs0]; rfl
  have d0 : s0.ch = 0 := by rw [← hs0]; rfl
  have o0 : s0.out = [] := by rw [← hs0]; rfl
  -- b
  obtain ⟨s1, t1, he1, b1, f1, ht1⟩ :=
    logProg_spec (x := w) (w := W) (em E 0) (em E 1) (em E 5) h15 s0 (by rw [a0]; exact hNW)
  rw [a0] at b1 ht1
  obtain ⟨-, d1, c1, o1⟩ := regOnly he1 (by simp [logProg, progReg, opReg])
  have ok1 := regBound he1 ok0
  have i1 := ihBound he1 i0
  generalize hs2 : Op.sem w W (.inc (em E 1)) s1 = s2
  have b2 : s2.reg (em E 1) = b := by
    rw [← hs2, inc_self, b1, hlbe]; exact Nat.mod_eq_of_lt (by omega)
  have b23 : s2.reg (em E 3) = 0 := by
    rw [← hs2, inc_ne _ _ _ h13, f1 _ h13 h53, a3]
  have ok2 : ∀ r, s2.reg r < 2 ^ W := by rw [← hs2]; exact opBound _ ok1
  have i2 : s2.ih ≤ w.length + 1 := by rw [← hs2]; exact i1
  have c2 : s2.cat = τ := by rw [← hs2]; exact c1.trans c0
  have d2 : s2.ch = 0 := by rw [← hs2]; exact d1.trans d0
  have o2 : s2.out = [] := by rw [← hs2]; exact o1.trans o0
  -- D
  obtain ⟨s3, t3, he3, p3, e3, c3, d3, o3, ht3⟩ :=
    scan_spec Rd hRd (.neg (.odd (res E))) (fun v => !(v % 2 == 1)) (fun _ => rfl) D
      (by omega) hmW.le
      (fun p hp1 hpD => by
        rw [sym_true y p hp1 (hD1 (p - 1) (by omega))]; rfl)
      (by rw [sym_false y (D + 1) (by omega) hD2]; rfl) s2 ok2 i2
  have ok3 := regBound he3 ok2
  have i3 := ihBound he3 i2
  generalize hs4 : Op.sem w W (.dec (em E 4)) (Op.sem w W (.add (em E 4) (em E 1))
    (Op.sem w W (.dec (em E 4)) (Op.sem w W (.mov (em E 4) (pos E)) s3))) = s4
  have g4 : s4.reg (em E 4) = D + (b - 1) := by
    rw [← hs4, dec_self, add_self, dec_self, mov_self, dec_ne _ _ _ h14, mov_ne _ _ _ _ h14,
      p3, e3 (rg 1), b2, Nat.add_sub_cancel, Nat.mod_eq_of_lt hDb]
    omega
  have r4 : ∀ q, q ≠ em E 4 → s4.reg q = s3.reg q := by
    intro q hq
    rw [← hs4, dec_ne _ _ _ hq, add_ne _ _ _ _ hq, dec_ne _ _ _ hq, mov_ne _ _ _ _ hq]
  have g1 : s4.reg (em E 1) = b := by rw [r4 _ h14, e3 (rg 1), b2]
  have ok4 : ∀ r, s4.reg r < 2 ^ W := by
    rw [← hs4]; exact opBound _ (opBound _ (opBound _ (opBound _ ok3)))
  have i4 : s4.ih ≤ w.length + 1 := by rw [← hs4]; exact i3
  have c4 : s4.cat = τ := by rw [← hs4]; exact c3.trans c2
  have d4 : s4.ch = 0 := by rw [← hs4]; exact d3.trans d2
  have o4 : s4.out = [] := by rw [← hs4]; exact o3.trans o2
  -- L
  obtain ⟨s5, t5, he5, b5, f5, ht5⟩ :=
    divProg_spec (x := w) (w := W) (em E 4) (em E 1) (em E 2) h42 h12 h14 s4
      (by rw [g1]; omega) (ok4 _)
  rw [g4, g1] at b5
  rw [g4] at ht5
  obtain ⟨-, d5, c5, o5⟩ := regOnly he5 (by simp [divProg, progReg, opReg])
  have ok5 := regBound he5 ok4
  have i5 := ihBound he5 i4
  -- |y|
  obtain ⟨s6, t6, he6, p6, e6, c6, d6, o6, ht6⟩ :=
    scan_spec Rd hRd (.neg (.zero (res E))) (fun v => !(v == 0)) (fun _ => rfl) y.length
      le_rfl hmW.le
      (fun p hp1 hpm => by simp [sym_in y p hp1 hpm])
      (by simp [sym_end]) s5 ok5 i5
  generalize hs7 : Op.sem w W (.inc (em E 0)) (Op.sem w W (.mov (em E 0) (pos E)) s6) = s7
  have v0 : s7.reg (em E 0) = y.length + 2 := by
    rw [← hs7, inc_self, mov_self, p6]; exact Nat.mod_eq_of_lt hmW
  have r7 : ∀ q, q ≠ em E 0 → s7.reg q = s6.reg q := by
    intro q hq
    rw [← hs7, inc_ne _ _ _ hq, mov_ne _ _ _ _ hq]
  have v1 : s7.reg (em E 1) = b := by rw [r7 _ h10, e6 (rg 1), f5 _ h12 h14, g1]
  have v2 : s7.reg (em E 2) = (D + (b - 1)) / b := by rw [r7 _ h20, e6 (rg 2), b5]
  have v3 : s7.reg (em E 3) = 0 := by
    rw [r7 _ h30, e6 (rg 3), f5 _ h32 h34, r4 _ h34, e3 (rg 3), b23]
  have vp : s7.reg (pos E) = y.length + 1 := by rw [r7 _ hp0, p6]
  have vc : s7.cat = τ := by rw [← hs7]; exact c6.trans (c5.trans c4)
  have vd : s7.ch = 0 := by rw [← hs7]; exact d6.trans (d5.trans d4)
  have vo : s7.out = [] := by rw [← hs7]; exact o6.trans (o5.trans o4)
  subst hs0 hs2 hs4 hs7
  exact ⟨_, _, .seq he1 (.seq (.op _ _) (.seq he3 (.seq (.op _ _) (.seq (.op _ _)
    (.seq (.op _ _) (.seq (.op _ _) (.seq he5 (.seq he6 (.seq (.op _ _) (.op _ _)))))))))),
    v0, v1, v2, v3, vp, vc, vd, vo, by omega⟩

/-- The virtual state represented by a real state. -/
def vst {E : ℕ} (ŝ : St (NR + (E + 2))) : St NR :=
  ⟨fun r => ŝ.reg (Fin.castAdd (E + 2) r), ŝ.reg (Fin.natAdd NR 0), ŝ.ch, ŝ.cat, ŝ.out⟩

theorem vrel_vst {E : ℕ} (w : List Bool) (W : ℕ) (ŝ : St (NR + (E + 2)))
    (hok : ∀ r, ŝ.reg r < 2 ^ W) (hih : ŝ.ih ≤ w.length + 1) : VRel w W (vst ŝ) ŝ :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => hok _, hih⟩

end UniProg

theorem solution (U : CatalyticMatching.General.Machine) (k : ℕ) :
    ∃ (R c e q : ℕ) (P : CatalyticMatching.Impl.Prog R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ (w : List Bool) (I : Instance),
        Evaluates U w [] I.encode (k * CatalyticMatching.General.logBudget w.length)
          ((w.length + 2) ^ k) →
        I.Valid →
        let b : ℕ := CatalyticMatching.General.logBudget w.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ W : ℕ, c * (b + L * Nat.log 2 (b + 2)) ≤ W →
          ∀ τ : List Bool, (L + 1) * (w.length + 2) ^ e ≤ τ.length →
            ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
              CatalyticMatching.Impl.Exec w W P (CatalyticMatching.Impl.initSt w τ) s' t ∧
              s'.cat = τ ∧ s'.out = [I.value] ∧
              t ≤ (w.length + 2) ^ q * 2 ^ (q * (L * Nat.log 2 (b + 2))) := by
  obtain ⟨E, cr, qr, Rd, hRd⟩ := CatalyticNC2.l1_transducer_reader U k NR
  obtain ⟨core, c₀, k₀, hcore⟩ := CatalyticNC2.l1_core_home
  obtain ⟨core', A, hvirt⟩ := CatalyticNC2.l1_virtual_input NR E core Rd
  refine ⟨NR + (E + 2), cr + c₀ * (k + 2) + (k + 3), k * k₀ + 2 * k₀,
    10 + k + qr + A + (k * k₀ + 2 * k₀) + k₀, .seq (UniProg.header E Rd) core',
    le_trans (by norm_num : 1 ≤ NR) (Nat.le_add_right _ _), by omega, ?_⟩
  intro w I hEv hI
  dsimp only
  intro W hW τ hτ
  obtain ⟨-, -, hb2, -⟩ := UniProg.lb_facts w.length
  have hm : I.encode.length ≤ (w.length + 2) ^ k := UniProg.eval_len hEv
  obtain ⟨rest, hy⟩ := UniProg.encode_eq I
  have hDm : I.depthBound + 1 ≤ I.encode.length := by rw [hy]; simp
  obtain ⟨hW1, hW2, hW3, hW4, hW5⟩ := UniProg.width_facts w.length k I.encode.length
    I.depthBound cr c₀ W _ hm hDm hW
  have hRd' := hRd w I.encode hEv W hW1
  obtain ⟨ŝ, th, heh, v0, v1, v2, v3, vp, vc, vd, vo, hth⟩ :=
    UniProg.header_spec Rd hRd' I.depthBound rest hy τ hW3 hW4 hW5
  have okh := UniProg.regBound heh (UniProg.init_ok w τ W hW3)
  have ihh := UniProg.ihBound heh (Nat.zero_le _)
  have hV := UniProg.vrel_vst w W ŝ okh ihh
  have hcat := UniProg.cat_fact w.length k k₀ I.encode.length hm
  have hc := hcore [] I hI (logBudget w.length)
    ((I.depthBound + (logBudget w.length - 1)) / logBudget w.length) W (by omega)
    (UniProg.ceil_div _ _ (by omega))
  simp only [List.nil_append, List.length_nil] at hc
  obtain ⟨s', t, hex, ⟨hcat', hout'⟩, ht⟩ := hc hW2 (UniProg.vst ŝ)
    (by intro q; exact okh _) v0 v1 v2 v3 vp.le vd
    (by
      show _ ≤ ŝ.cat.length
      rw [vc, mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ hcat) hτ)
  obtain ⟨ŝ', t', hex', hV', ht'⟩ := hvirt w I.encode W ((w.length + 2) ^ qr) hW4.le hRd'
    (UniProg.vst ŝ) s' t ŝ hV vp.le hex
  refine ⟨ŝ', th + t', .seq heh hex', ?_, ?_, ?_⟩
  · rw [hV'.cat, hcat']; exact vc
  · rw [hV'.out, hout']
    show ŝ.out ++ [I.value] = [I.value]
    rw [vo]; rfl
  · exact UniProg.final_time (w.length + 2) k qr A (k * k₀ + 2 * k₀) k₀ _ th t' t (by omega)
      (UniProg.header_time_fact w.length k I.depthBound I.encode.length _ th hm hDm
        (Nat.one_le_pow _ _ (by omega)) hth)
      (UniProg.core_time_fact _ _ _ k₀ _ t hcat ht) ht'
