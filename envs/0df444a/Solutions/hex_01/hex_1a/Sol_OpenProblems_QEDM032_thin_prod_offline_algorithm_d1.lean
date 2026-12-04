-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_algorithm_d1
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T17:56:55.662401+00:00
-- url     : https://prove2.me/submissions/53e28604-4faf-4b27-8f3f-5624bf78b9ee

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker

namespace OpenProblems.QEDM032
noncomputable section

set_option maxHeartbeats 1000000

/-! ## The D = 1 algorithm -/

/-- The program.  Registers:
`0` zero / later output length, `2` N, `3` D, `4` m, `5` loop counter,
`6` pair pointer, `7` scratch pointer, `8`,`9` temporaries, `10` X base (=3),
`11` Y base (=3+N), `12` pair base (=3+2N), `13` scratch base (=3+2N+2m),
`14` 2, `15` 1, `16`,`17` sign temporaries, `18` 2, `19`,`20` copy pointers. -/
def d1Prog : List WRInstr :=
  [ .const 8 0, .load 2 8, .const 8 1, .load 3 8, .const 8 2, .load 4 8,
    .const 10 3, .mul 8 2 3, .add 11 10 8, .mul 9 3 2, .add 12 11 9,
    .const 14 2, .mul 9 4 14, .add 13 12 9,
    .const 15 1, .const 18 2, .const 0 0, .const 5 0, .add 5 5 4,
    .const 6 0, .add 6 6 12, .const 7 0, .add 7 7 13,
    .jz 5 50,
    .load 8 6, .add 8 8 10, .load 8 8, .add 9 6 15, .load 9 9, .add 9 9 11, .load 9 9,
    .band 16 8 15, .shr 8 8 15, .band 17 9 15, .shr 9 9 15,
    .sub 19 15 8, .sub 19 15 19, .sub 20 15 9, .sub 20 15 20,
    .mul 16 16 20, .mul 17 17 19, .mul 8 8 9, .shl 8 8 15,
    .bxor 16 16 17, .add 8 8 16,
    .store 7 8, .add 6 6 18, .add 7 7 15, .sub 5 5 15, .jmp 23,
    .const 19 0, .add 19 19 13, .const 20 0, .add 20 20 0, .const 5 0, .add 5 5 4,
    .jz 5 63,
    .load 8 19, .store 20 8, .add 19 19 15, .add 20 20 15, .sub 5 5 15, .jmp 56,
    .add 0 20 0, .halt ]

example : d1Prog.length = 65 := by simp [d1Prog]
example : d1Prog[45]? = some (.store 7 8) := by simp [d1Prog]
example : d1Prog[64]? = some .halt := by simp [d1Prog]

/-! ## Generic helpers -/

lemma wrStep_halted (prog : List WRInstr) (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg)
    (hs : WRHalted prog s) : wrStep prog w tape s = s := by
  obtain ⟨pc, reg, mem, rc⟩ := s
  simp only [wrStep, WRHalted] at hs ⊢
  rw [List.getElem?_eq_none hs]

lemma RunsWithin.mono {prog : List WRInstr} {w : ℕ} {input : List ℕ} {t₁ t₂ : ℕ} {out : List ℕ}
    (h : RunsWithin prog w input t₁ out) (ht : t₁ ≤ t₂) :
    RunsWithin prog w input t₂ out := by
  obtain ⟨hhalt, hout⟩ := h
  have hstep : ∀ k, (wrStep prog w (fun _ => 0))^[k] ((wrStep prog w (fun _ => 0))^[t₁] (wrInit w input))
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wrStep_halted prog w (fun _ => 0) _ hhalt]
  have hEq : (wrStep prog w (fun _ => 0))^[t₂] (wrInit w input)
      = (wrStep prog w (fun _ => 0))^[t₁] (wrInit w input) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht]
    rw [Function.iterate_add_apply, hstep]
  constructor
  · rw [hEq]; exact hhalt
  · rw [hEq]; exact hout

lemma wrBudget_mono {C T₁ T₂ : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T₁) (h : T₁ ≤ T₂) :
    wrBudget C T₁ ≤ wrBudget C T₂ := by
  unfold wrBudget
  apply Nat.le_floor
  have h1 : 0 ≤ C * T₁ + C := by nlinarith
  calc ((⌊C * T₁ + C⌋₊ : ℝ)) ≤ C * T₁ + C := Nat.floor_le h1
    _ ≤ C * T₂ + C := by nlinarith

/-! ## Single-instruction steps -/

lemma step_const {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d v : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.const d v)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (v % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_load {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.load d a)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (s.mem (s.reg a) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_store {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc a r : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.store a r)) :
    wrStep prog w tape s = { s with pc := pc + 1, mem := Function.update s.mem (s.reg a) (s.reg r) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_add {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.add d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a + s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_sub {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.sub d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a - s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_mul {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.mul d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a * s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_band {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.band d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a).land (s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_bxor {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.bxor d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d ((s.reg a).xor (s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_shl {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.shl d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (s.reg a * 2 ^ (s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_shr {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc d a b : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.shr d a b)) :
    wrStep prog w tape s = { s with pc := pc + 1, reg := Function.update s.reg d (s.reg a / 2 ^ (s.reg b) % 2 ^ w) } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]

lemma step_jmp {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc t : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.jmp t)) :
    wrStep prog w tape s = { s with pc := t } := by
  rw [← hpc] at h
  simp only [wrStep, h]

lemma step_jz {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc a t : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some (.jz a t)) :
    wrStep prog w tape s = { s with pc := if s.reg a = 0 then t else pc + 1 } := by
  rw [← hpc] at h ⊢
  simp only [wrStep, h]
  by_cases h0 : s.reg a = 0 <;> simp [h0]

lemma step_halt {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg} {pc : ℕ}
    (hpc : s.pc = pc) (h : prog[pc]? = some .halt) :
    wrStep prog w tape s = { s with pc := prog.length } := by
  rw [← hpc] at h
  simp only [wrStep, h]


/-! ## Instruction lookup lemmas -/

@[simp] lemma d1_0 : d1Prog[0]? = some (.const 8 0) := by simp [d1Prog]
@[simp] lemma d1_1 : d1Prog[1]? = some (.load 2 8) := by simp [d1Prog]
@[simp] lemma d1_2 : d1Prog[2]? = some (.const 8 1) := by simp [d1Prog]
@[simp] lemma d1_3 : d1Prog[3]? = some (.load 3 8) := by simp [d1Prog]
@[simp] lemma d1_4 : d1Prog[4]? = some (.const 8 2) := by simp [d1Prog]
@[simp] lemma d1_5 : d1Prog[5]? = some (.load 4 8) := by simp [d1Prog]
@[simp] lemma d1_6 : d1Prog[6]? = some (.const 10 3) := by simp [d1Prog]
@[simp] lemma d1_7 : d1Prog[7]? = some (.mul 8 2 3) := by simp [d1Prog]
@[simp] lemma d1_8 : d1Prog[8]? = some (.add 11 10 8) := by simp [d1Prog]
@[simp] lemma d1_9 : d1Prog[9]? = some (.mul 9 3 2) := by simp [d1Prog]
@[simp] lemma d1_10 : d1Prog[10]? = some (.add 12 11 9) := by simp [d1Prog]
@[simp] lemma d1_11 : d1Prog[11]? = some (.const 14 2) := by simp [d1Prog]
@[simp] lemma d1_12 : d1Prog[12]? = some (.mul 9 4 14) := by simp [d1Prog]
@[simp] lemma d1_13 : d1Prog[13]? = some (.add 13 12 9) := by simp [d1Prog]
@[simp] lemma d1_14 : d1Prog[14]? = some (.const 15 1) := by simp [d1Prog]
@[simp] lemma d1_15 : d1Prog[15]? = some (.const 18 2) := by simp [d1Prog]
@[simp] lemma d1_16 : d1Prog[16]? = some (.const 0 0) := by simp [d1Prog]
@[simp] lemma d1_17 : d1Prog[17]? = some (.const 5 0) := by simp [d1Prog]
@[simp] lemma d1_18 : d1Prog[18]? = some (.add 5 5 4) := by simp [d1Prog]
@[simp] lemma d1_19 : d1Prog[19]? = some (.const 6 0) := by simp [d1Prog]
@[simp] lemma d1_20 : d1Prog[20]? = some (.add 6 6 12) := by simp [d1Prog]
@[simp] lemma d1_21 : d1Prog[21]? = some (.const 7 0) := by simp [d1Prog]
@[simp] lemma d1_22 : d1Prog[22]? = some (.add 7 7 13) := by simp [d1Prog]
@[simp] lemma d1_23 : d1Prog[23]? = some (.jz 5 50) := by simp [d1Prog]
@[simp] lemma d1_24 : d1Prog[24]? = some (.load 8 6) := by simp [d1Prog]
@[simp] lemma d1_25 : d1Prog[25]? = some (.add 8 8 10) := by simp [d1Prog]
@[simp] lemma d1_26 : d1Prog[26]? = some (.load 8 8) := by simp [d1Prog]
@[simp] lemma d1_27 : d1Prog[27]? = some (.add 9 6 15) := by simp [d1Prog]
@[simp] lemma d1_28 : d1Prog[28]? = some (.load 9 9) := by simp [d1Prog]
@[simp] lemma d1_29 : d1Prog[29]? = some (.add 9 9 11) := by simp [d1Prog]
@[simp] lemma d1_30 : d1Prog[30]? = some (.load 9 9) := by simp [d1Prog]
@[simp] lemma d1_31 : d1Prog[31]? = some (.band 16 8 15) := by simp [d1Prog]
@[simp] lemma d1_32 : d1Prog[32]? = some (.shr 8 8 15) := by simp [d1Prog]
@[simp] lemma d1_33 : d1Prog[33]? = some (.band 17 9 15) := by simp [d1Prog]
@[simp] lemma d1_34 : d1Prog[34]? = some (.shr 9 9 15) := by simp [d1Prog]
@[simp] lemma d1_35 : d1Prog[35]? = some (.sub 19 15 8) := by simp [d1Prog]
@[simp] lemma d1_36 : d1Prog[36]? = some (.sub 19 15 19) := by simp [d1Prog]
@[simp] lemma d1_37 : d1Prog[37]? = some (.sub 20 15 9) := by simp [d1Prog]
@[simp] lemma d1_38 : d1Prog[38]? = some (.sub 20 15 20) := by simp [d1Prog]
@[simp] lemma d1_39 : d1Prog[39]? = some (.mul 16 16 20) := by simp [d1Prog]
@[simp] lemma d1_40 : d1Prog[40]? = some (.mul 17 17 19) := by simp [d1Prog]
@[simp] lemma d1_41 : d1Prog[41]? = some (.mul 8 8 9) := by simp [d1Prog]
@[simp] lemma d1_42 : d1Prog[42]? = some (.shl 8 8 15) := by simp [d1Prog]
@[simp] lemma d1_43 : d1Prog[43]? = some (.bxor 16 16 17) := by simp [d1Prog]
@[simp] lemma d1_44 : d1Prog[44]? = some (.add 8 8 16) := by simp [d1Prog]
@[simp] lemma d1_45 : d1Prog[45]? = some (.store 7 8) := by simp [d1Prog]
@[simp] lemma d1_46 : d1Prog[46]? = some (.add 6 6 18) := by simp [d1Prog]
@[simp] lemma d1_47 : d1Prog[47]? = some (.add 7 7 15) := by simp [d1Prog]
@[simp] lemma d1_48 : d1Prog[48]? = some (.sub 5 5 15) := by simp [d1Prog]
@[simp] lemma d1_49 : d1Prog[49]? = some (.jmp 23) := by simp [d1Prog]
@[simp] lemma d1_50 : d1Prog[50]? = some (.const 19 0) := by simp [d1Prog]
@[simp] lemma d1_51 : d1Prog[51]? = some (.add 19 19 13) := by simp [d1Prog]
@[simp] lemma d1_52 : d1Prog[52]? = some (.const 20 0) := by simp [d1Prog]
@[simp] lemma d1_53 : d1Prog[53]? = some (.add 20 20 0) := by simp [d1Prog]
@[simp] lemma d1_54 : d1Prog[54]? = some (.const 5 0) := by simp [d1Prog]
@[simp] lemma d1_55 : d1Prog[55]? = some (.add 5 5 4) := by simp [d1Prog]
@[simp] lemma d1_56 : d1Prog[56]? = some (.jz 5 63) := by simp [d1Prog]
@[simp] lemma d1_57 : d1Prog[57]? = some (.load 8 19) := by simp [d1Prog]
@[simp] lemma d1_58 : d1Prog[58]? = some (.store 20 8) := by simp [d1Prog]
@[simp] lemma d1_59 : d1Prog[59]? = some (.add 19 19 15) := by simp [d1Prog]
@[simp] lemma d1_60 : d1Prog[60]? = some (.add 20 20 15) := by simp [d1Prog]
@[simp] lemma d1_61 : d1Prog[61]? = some (.sub 5 5 15) := by simp [d1Prog]
@[simp] lemma d1_62 : d1Prog[62]? = some (.jmp 56) := by simp [d1Prog]
@[simp] lemma d1_63 : d1Prog[63]? = some (.add 0 20 0) := by simp [d1Prog]
@[simp] lemma d1_64 : d1Prog[64]? = some (.halt) := by simp [d1Prog]

/-! ## The arithmetic of zig-zag multiplication -/

/-- Multiply two zig-zag encoded integers, keeping the result zig-zag encoded. -/
def encMul (u v : ℕ) : ℕ :=
  let na := u / 2
  let nb := v / 2
  let sa := u % 2
  let sb := v % 2
  let nza := if na = 0 then 0 else 1
  let nzb := if nb = 0 then 0 else 1
  2 * (na * nb) + Nat.xor (sa * nzb) (sb * nza)

lemma wrInt_div2 (a : ℤ) : wrInt a / 2 = a.natAbs := by
  unfold wrInt
  split <;> omega

lemma wrInt_mod2 (a : ℤ) : wrInt a % 2 = if a < 0 then 1 else 0 := by
  unfold wrInt
  split <;> omega

lemma encMul_wrInt (a b : ℤ) : encMul (wrInt a) (wrInt b) = wrInt (a * b) := by
  unfold encMul
  rw [wrInt_div2, wrInt_mod2, wrInt_div2, wrInt_mod2]
  rw [show wrInt (a * b) = 2 * (a * b).natAbs + (if a * b < 0 then 1 else 0) from rfl,
      Int.natAbs_mul]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hane : a ≠ 0 := by omega
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have hbne : b ≠ 0 := by omega
      have hab : ¬ a * b < 0 := by nlinarith
      simp [ha, hb, hane, hbne, hab, Int.natAbs_eq_zero]
    · subst hb
      simp [hane]
    · have hbne : b ≠ 0 := by omega
      have hab : a * b < 0 := by nlinarith
      simp [ha, hb, hane, hbne, hab, Int.natAbs_eq_zero, le_of_lt hb]
  · subst ha
    simp
  · have hane : a ≠ 0 := by omega
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have hbne : b ≠ 0 := by omega
      have hab : a * b < 0 := by nlinarith
      simp [ha, hb, hane, hbne, hab, Int.natAbs_eq_zero, le_of_lt hb, le_of_lt ha]
    · subst hb
      simp [hane]
    · have hbne : b ≠ 0 := by omega
      have hab : ¬ a * b < 0 := by nlinarith
      rw [if_neg (not_lt.mpr (le_of_lt ha)), if_neg (not_lt.mpr (le_of_lt hb))]
      simp [ha, hb, hane, hbne, hab, Int.natAbs_eq_zero, le_of_lt ha, le_of_lt hb]


/-! ## The `D = 1` instance -/

lemma D_eq_one_of_nonpos {ε : ℝ} {K : ℕ} (hε : ε ≤ 0) (x : ThinInst ε K) : x.D = 1 := by
  have hD1 : 1 ≤ x.D := x.hD.1
  have hDle : (x.D : ℝ) ≤ (x.N : ℝ) ^ ε := x.hD.2
  by_cases hN : x.N = 0
  · have hN0 : (x.N : ℝ) = 0 := by exact_mod_cast hN
    rw [hN0] at hDle
    rcases lt_trichotomy ε 0 with hlt | heq | hgt
    · have h0 : (0 : ℝ) ^ ε = 0 := Real.zero_rpow (ne_of_lt hlt)
      rw [h0] at hDle
      have h2 : (1 : ℝ) ≤ (x.D : ℝ) := by exact_mod_cast hD1
      linarith
    · subst heq
      rw [Real.rpow_zero] at hDle
      have h2 : (1 : ℝ) ≤ (x.D : ℝ) := by exact_mod_cast hD1
      have h3 : (x.D : ℝ) = 1 := le_antisymm hDle h2
      exact_mod_cast h3
    · exfalso; linarith
  · have hNpos : 0 < x.N := Nat.pos_of_ne_zero hN
    have h1N : (1 : ℝ) ≤ (x.N : ℝ) := by exact_mod_cast hNpos
    have hpow : (x.N : ℝ) ^ ε ≤ (x.N : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1N hε
    rw [Real.rpow_zero] at hpow
    have h2 : (1 : ℝ) ≤ (x.D : ℝ) := by exact_mod_cast hD1
    have h3 : (x.D : ℝ) = 1 := le_antisymm (le_trans hDle hpow) h2
    exact_mod_cast h3

lemma enc_eq_of_D_one {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc = [x.N, 1, x.pairs.length] ++
      ((List.range x.N).map (fun t => wrInt (x.X t 0)) ++
      ((List.range x.N).map (fun t => wrInt (x.Y 0 t)) ++
      wrPairs x.pairs)) := by
  simp only [ThinInst.enc]
  rw [hD]
  simp only [Nat.mul_one, Nat.one_mul, Nat.div_one, Nat.mod_one]
  rw [List.append_assoc, List.append_assoc]
  congr 2
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

lemma wrPairs_length (l : List (ℕ × ℕ)) : (wrPairs l).length = 2 * l.length := by
  induction l with
  | nil => simp [wrPairs]
  | cons p l ih => simp [wrPairs, ih]; omega

lemma wrPairs_getElem?_fst (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length) :
    (wrPairs l)[2 * j]? = some (l[j]).1 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons p l ih =>
    rcases j with _ | k
    · simp [wrPairs]
    · have hk : k < l.length := by simpa using hj
      simp only [wrPairs, List.length_cons] at *
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ]
      exact ih k hk

lemma wrPairs_getElem?_snd (l : List (ℕ × ℕ)) (j : ℕ) (hj : j < l.length) :
    (wrPairs l)[2 * j + 1]? = some (l[j]).2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons p l ih =>
    rcases j with _ | k
    · simp [wrPairs]
    · have hk : k < l.length := by simpa using hj
      simp only [wrPairs, List.length_cons] at *
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ]
      exact ih k hk

lemma getD_of_getElem? {l : List ℕ} {n v : ℕ} (h : l[n]? = some v) : l.getD n 0 = v := by
  rw [List.getD_eq_getElem?_getD, h]
  rfl

lemma getD_append_left {l1 l2 : List ℕ} {k : ℕ} (h : k < l1.length) :
    (l1 ++ l2).getD k 0 = l1.getD k 0 :=
  List.getD_append l1 l2 0 k h

lemma getD_append_right (l1 l2 : List ℕ) (k : ℕ) :
    (l1 ++ l2).getD (l1.length + k) 0 = l2.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left]

lemma getD_map_range {N : ℕ} {f : ℕ → ℕ} {i : ℕ} (hi : i < N) :
    ((List.range N).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

lemma enc_getD_zero {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc.getD 0 0 = x.N := by
  rw [enc_eq_of_D_one x hD]
  simp [List.getD_cons_zero]

lemma enc_getD_one {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc.getD 1 0 = 1 := by
  rw [enc_eq_of_D_one x hD]
  simp [List.getD_cons_zero, List.getD_cons_succ]

lemma enc_getD_two {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc.getD 2 0 = x.pairs.length := by
  rw [enc_eq_of_D_one x hD]
  simp [List.getD_cons_zero, List.getD_cons_succ]

lemma enc_getElem?_zero {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc[0]? = some x.N := by
  have hlen : 0 < x.enc.length := by rw [enc_eq_of_D_one x hD]; simp
  have h := enc_getD_zero x hD
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at h
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some h

lemma enc_getElem?_one {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc[1]? = some 1 := by
  have hlen : 1 < x.enc.length := by rw [enc_eq_of_D_one x hD]; simp
  have h := enc_getD_one x hD
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at h
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some h

lemma enc_getElem?_two {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc[2]? = some x.pairs.length := by
  have hlen : 2 < x.enc.length := by rw [enc_eq_of_D_one x hD]; simp
  have h := enc_getD_two x hD
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at h
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some h

lemma enc_getD_X {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1)
    {i : ℕ} (hi : i < x.N) :
    x.enc.getD (3 + i) 0 = wrInt (x.X i 0) := by
  rw [enc_eq_of_D_one x hD]
  rw [show 3 + i = ([x.N, 1, x.pairs.length] : List ℕ).length + i by simp]
  rw [getD_append_right]
  rw [getD_append_left (by simpa using hi)]
  rw [getD_map_range hi]

lemma enc_getD_Y {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1)
    {j : ℕ} (hj : j < x.N) :
    x.enc.getD (3 + x.N + j) 0 = wrInt (x.Y 0 j) := by
  rw [enc_eq_of_D_one x hD]
  rw [show 3 + x.N + j = ([x.N, 1, x.pairs.length] : List ℕ).length + (x.N + j) by simp; ring]
  rw [getD_append_right]
  rw [show x.N + j = ((List.range x.N).map (fun t => wrInt (x.X t 0))).length + j by
    simp [List.length_map, List.length_range]]
  rw [getD_append_right]
  rw [getD_append_left (by simpa using hj)]
  rw [getD_map_range hj]

lemma enc_getD_pair_fst {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1)
    {t : ℕ} (ht : t < x.pairs.length) :
    x.enc.getD (3 + 2 * x.N + 2 * t) 0 = (x.pairs.get ⟨t, ht⟩).1 := by
  rw [enc_eq_of_D_one x hD]
  rw [show 3 + 2 * x.N + 2 * t
      = ([x.N, 1, x.pairs.length] : List ℕ).length + (x.N + (x.N + 2 * t)) by simp; ring]
  rw [getD_append_right]
  rw [show x.N + (x.N + 2 * t)
      = ((List.range x.N).map (fun t => wrInt (x.X t 0))).length + (x.N + 2 * t) by
    simp [List.length_map, List.length_range]]
  rw [getD_append_right]
  rw [show x.N + 2 * t
      = ((List.range x.N).map (fun t => wrInt (x.Y 0 t))).length + 2 * t by
    simp [List.length_map, List.length_range]]
  rw [getD_append_right]
  rw [getD_of_getElem? (wrPairs_getElem?_fst x.pairs t ht)]
  rfl

lemma enc_getD_pair_snd {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1)
    {t : ℕ} (ht : t < x.pairs.length) :
    x.enc.getD (3 + 2 * x.N + 2 * t + 1) 0 = (x.pairs.get ⟨t, ht⟩).2 := by
  rw [enc_eq_of_D_one x hD]
  rw [show 3 + 2 * x.N + 2 * t + 1
      = ([x.N, 1, x.pairs.length] : List ℕ).length + (x.N + (x.N + (2 * t + 1))) by simp; ring]
  rw [getD_append_right]
  rw [show x.N + (x.N + (2 * t + 1))
      = ((List.range x.N).map (fun t => wrInt (x.X t 0))).length + (x.N + (2 * t + 1)) by
    simp [List.length_map, List.length_range]]
  rw [getD_append_right]
  rw [show x.N + (2 * t + 1)
      = ((List.range x.N).map (fun t => wrInt (x.Y 0 t))).length + (2 * t + 1) by
    simp [List.length_map, List.length_range]]
  rw [getD_append_right]
  rw [getD_of_getElem? (wrPairs_getElem?_snd x.pairs t ht)]
  rfl

lemma prod_of_D_one {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) (i j : ℕ) :
    x.prod i j = x.X i 0 * x.Y 0 j := by
  unfold ThinInst.prod
  rw [hD]
  simp

lemma enc_length_of_D_one {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.enc.length = 3 + 2 * x.N + 2 * x.pairs.length := by
  rw [enc_eq_of_D_one x hD]
  simp [wrPairs_length]
  ring


/-! ## Size bounds from the word-size condition -/

lemma X_mem_enc {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1)
    {i : ℕ} (hi : i < x.N) : wrInt (x.X i 0) ∈ x.enc := by
  rw [enc_eq_of_D_one x hD]
  apply List.mem_append.mpr; right
  apply List.mem_append.mpr; left
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

lemma Y_mem_enc {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1)
    {j : ℕ} (hj : j < x.N) : wrInt (x.Y 0 j) ∈ x.enc := by
  rw [enc_eq_of_D_one x hD]
  apply List.mem_append.mpr; right
  apply List.mem_append.mpr; right
  apply List.mem_append.mpr; left
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

lemma enc_pow_bound {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) :
    x.enc.length < 2 ^ w ∧ (x.N + 1) ^ (8 * K + 21) ≤ 2 ^ w := by
  have hlog : (8 * K + 20 + 1) * (Nat.log 2 (x.enc.length + 1) + 1) ≤ w := hw.1
  have h1 : x.enc.length + 1 ≤ 2 ^ (Nat.log 2 (x.enc.length + 1) + 1) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (x.enc.length + 1)
    omega
  have h2 : (x.enc.length + 1) ^ (8 * K + 21) ≤ 2 ^ w := by
    have h3 : (x.enc.length + 1) ^ (8 * K + 21)
        ≤ (2 ^ (Nat.log 2 (x.enc.length + 1) + 1)) ^ (8 * K + 21) :=
      Nat.pow_le_pow_left h1 _
    have h4 : (2 ^ (Nat.log 2 (x.enc.length + 1) + 1)) ^ (8 * K + 21)
        = 2 ^ ((Nat.log 2 (x.enc.length + 1) + 1) * (8 * K + 21)) := by
      rw [← Nat.pow_mul]
    rw [h4] at h3
    have h5 : (Nat.log 2 (x.enc.length + 1) + 1) * (8 * K + 21) ≤ w := by
      calc (Nat.log 2 (x.enc.length + 1) + 1) * (8 * K + 21)
          = (8 * K + 20 + 1) * (Nat.log 2 (x.enc.length + 1) + 1) := by ring
        _ ≤ w := hlog
    exact le_trans h3 (Nat.pow_le_pow_right (by norm_num) h5)
  refine ⟨?_, ?_⟩
  · have hle : x.enc.length + 1 ≤ (x.enc.length + 1) ^ (8 * K + 21) := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ x.enc.length + 1) (by omega : 1 ≤ 8 * K + 21)
    omega
  · have hN : x.N + 1 ≤ x.enc.length + 1 := by
      rw [enc_length_of_D_one x hD]; omega
    exact le_trans (Nat.pow_le_pow_left hN _) h2

lemma X_lt_two_pow {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) {i : ℕ} (hi : i < x.N) :
    wrInt (x.X i 0) < 2 ^ w :=
  hw.2 _ (X_mem_enc x hD hi)

lemma Y_lt_two_pow {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) {j : ℕ} (hj : j < x.N) :
    wrInt (x.Y 0 j) < 2 ^ w :=
  hw.2 _ (Y_mem_enc x hD hj)

lemma prod_abs_bound {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1)
    {i j : ℕ} (hi : i < x.N) (hj : j < x.N) :
    (x.X i 0 * x.Y 0 j).natAbs ≤ x.N ^ (2 * K) := by
  have hXb : |x.X i 0| ≤ (x.N : ℤ) ^ K := x.hX i 0 hi (by omega)
  have hYb : |x.Y 0 j| ≤ (x.N : ℤ) ^ K := x.hY 0 j (by omega) hj
  have hprod : |x.X i 0 * x.Y 0 j| ≤ (x.N : ℤ) ^ (2 * K) := by
    rw [abs_mul]
    have h1 : |x.X i 0| * |x.Y 0 j| ≤ (x.N : ℤ) ^ K * (x.N : ℤ) ^ K :=
      mul_le_mul hXb hYb (abs_nonneg _) (by positivity)
    have h2 : (x.N : ℤ) ^ K * (x.N : ℤ) ^ K = (x.N : ℤ) ^ (2 * K) := by
      rw [← pow_add]; ring_nf
    rwa [h2] at h1
  have hcast : ((x.X i 0 * x.Y 0 j).natAbs : ℤ) = |x.X i 0 * x.Y 0 j| := Int.natCast_natAbs _
  rw [← hcast] at hprod
  exact_mod_cast hprod

lemma prod_lt_two_pow {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) {i j : ℕ} (hi : i < x.N) (hj : j < x.N) :
    wrInt (x.X i 0 * x.Y 0 j) < 2 ^ w := by
  have hN1 : 0 < x.N := by omega
  have hbig := (enc_pow_bound x hD hw).2
  have hz := prod_abs_bound x hD hi hj
  have hx1 : 1 ≤ x.N ^ (2 * K) := Nat.one_le_pow _ _ hN1
  have hle : x.N ^ (2 * K) ≤ (x.N + 1) ^ (2 * K) := Nat.pow_le_pow_left (by omega) _
  have h4 : 4 ≤ (x.N + 1) ^ 2 := by nlinarith
  have hmain : 2 * x.N ^ (2 * K) + 1 < (x.N + 1) ^ (8 * K + 21) := by
    have hstep : 2 * x.N ^ (2 * K) + 1 ≤ (x.N + 1) ^ (2 * K + 2) := by
      calc 2 * x.N ^ (2 * K) + 1 ≤ 4 * x.N ^ (2 * K) := by omega
        _ ≤ 4 * (x.N + 1) ^ (2 * K) := by nlinarith
        _ ≤ (x.N + 1) ^ 2 * (x.N + 1) ^ (2 * K) := by nlinarith [Nat.one_le_pow (2*K) (x.N+1) (by omega)]
        _ = (x.N + 1) ^ (2 * K + 2) := by rw [pow_add]; ring
    have hlt : (x.N + 1) ^ (2 * K + 2) < (x.N + 1) ^ (8 * K + 21) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hwr : wrInt (x.X i 0 * x.Y 0 j) ≤ 2 * (x.X i 0 * x.Y 0 j).natAbs + 1 := by
    unfold wrInt
    split <;> omega
  have hle2 : 2 * (x.X i 0 * x.Y 0 j).natAbs + 1 ≤ 2 * x.N ^ (2 * K) + 1 := by omega
  calc wrInt (x.X i 0 * x.Y 0 j) ≤ 2 * (x.X i 0 * x.Y 0 j).natAbs + 1 := hwr
    _ ≤ 2 * x.N ^ (2 * K) + 1 := hle2
    _ < (x.N + 1) ^ (8 * K + 21) := hmain
    _ ≤ 2 ^ w := hbig

lemma prod_abs_lt_two_pow {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) {i j : ℕ} (hi : i < x.N) (hj : j < x.N) :
    (wrInt (x.X i 0) / 2) * (wrInt (x.Y 0 j) / 2) < 2 ^ w := by
  have hN1 : 0 < x.N := by omega
  have hbig := (enc_pow_bound x hD hw).2
  rw [wrInt_div2, wrInt_div2, ← Int.natAbs_mul]
  have hz := prod_abs_bound x hD hi hj
  have h4 : 4 ≤ (x.N + 1) ^ 2 := by nlinarith
  have hle : x.N ^ (2 * K) ≤ (x.N + 1) ^ (2 * K) := Nat.pow_le_pow_left (by omega) _
  have hmain : x.N ^ (2 * K) < (x.N + 1) ^ (8 * K + 21) := by
    calc x.N ^ (2 * K) ≤ (x.N + 1) ^ (2 * K) := hle
      _ < (x.N + 1) ^ (2 * K + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ (x.N + 1) ^ (8 * K + 21) := Nat.pow_le_pow_right (by omega) (by omega)
  omega



/-! ## The loop invariant and the preamble -/

/-- The state at the head of the pair loop (program counter 23), with `t` pairs already
processed.  `inp` is the input encoding, `ans` the list of encoded answers, and `B` the length
of the input (the start of the scratch area). -/
structure PairInv (inp : List ℕ) (N m B t : ℕ) (ans : List ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 23
  r0 : c.reg 0 = 0
  r4 : c.reg 4 = m
  r5 : c.reg 5 = m - t
  r6 : c.reg 6 = 3 + 2 * N + 2 * t
  r7 : c.reg 7 = B + t
  r10 : c.reg 10 = 3
  r11 : c.reg 11 = 3 + N
  r12 : c.reg 12 = 3 + 2 * N
  r13 : c.reg 13 = B
  r15 : c.reg 15 = 1
  r18 : c.reg 18 = 2
  mem : ∀ a, c.mem a = if a < B then inp.getD a 0 else if a < B + t then ans.getD (a - B) 0 else 0

lemma mem_zero_inv {inp : List ℕ} {B : ℕ} (hB : B = inp.length) :
    (fun a => inp.getD a 0) = (fun a => if a < B then inp.getD a 0 else 0) := by
  funext a
  by_cases ha : a < B
  · simp [ha]
  · have h0 : inp.getD a 0 = 0 := by
      rw [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]
      rfl
    rw [if_neg ha, h0]

lemma preamble_run {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) (w : ℕ)
    (hN : x.N < 2 ^ w) (hm : x.pairs.length < 2 ^ w)
    (hB : 3 + 2 * x.N + 2 * x.pairs.length < 2 ^ w)
    (h2m : 2 * x.pairs.length < 2 ^ w) (h3N : 3 + 2 * x.N < 2 ^ w)
    (hN3 : 3 + x.N < 2 ^ w) (hNN : x.N + x.N < 2 ^ w)
    (hpow2 : 2 < 2 ^ w) (hpow1 : 1 < 2 ^ w) (hpow3 : 3 < 2 ^ w)
    (hlen : 3 + 2 * x.N + 2 * x.pairs.length = x.enc.length) :
    ∃ c, (wrStep d1Prog w (fun _ => 0))^[23] (wrInit w x.enc) = c ∧
      PairInv x.enc x.N x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) 0
        (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))) c := by
  let e0 : WRCfg := wrInit w x.enc
  let e1 : WRCfg := { e0 with pc := 1, reg := Function.update e0.reg 8 (0 % 2 ^ w) }
  have q1 : wrStep d1Prog w (fun _ => 0) e0 = e1 :=
    step_const (s := e0) (pc := 0) rfl (d1_0)
  let e2 : WRCfg := { e1 with pc := 2, reg := Function.update e1.reg 2 (e1.mem (e1.reg 8) % 2 ^ w) }
  have q2 : wrStep d1Prog w (fun _ => 0) e1 = e2 :=
    step_load (s := e1) (pc := 1) rfl (d1_1)
  let e3 : WRCfg := { e2 with pc := 3, reg := Function.update e2.reg 8 (1 % 2 ^ w) }
  have q3 : wrStep d1Prog w (fun _ => 0) e2 = e3 :=
    step_const (s := e2) (pc := 2) rfl (d1_2)
  let e4 : WRCfg := { e3 with pc := 4, reg := Function.update e3.reg 3 (e3.mem (e3.reg 8) % 2 ^ w) }
  have q4 : wrStep d1Prog w (fun _ => 0) e3 = e4 :=
    step_load (s := e3) (pc := 3) rfl (d1_3)
  let e5 : WRCfg := { e4 with pc := 5, reg := Function.update e4.reg 8 (2 % 2 ^ w) }
  have q5 : wrStep d1Prog w (fun _ => 0) e4 = e5 :=
    step_const (s := e4) (pc := 4) rfl (d1_4)
  let e6 : WRCfg := { e5 with pc := 6, reg := Function.update e5.reg 4 (e5.mem (e5.reg 8) % 2 ^ w) }
  have q6 : wrStep d1Prog w (fun _ => 0) e5 = e6 :=
    step_load (s := e5) (pc := 5) rfl (d1_5)
  let e7 : WRCfg := { e6 with pc := 7, reg := Function.update e6.reg 10 (3 % 2 ^ w) }
  have q7 : wrStep d1Prog w (fun _ => 0) e6 = e7 :=
    step_const (s := e6) (pc := 6) rfl (d1_6)
  let e8 : WRCfg := { e7 with pc := 8, reg := Function.update e7.reg 8 ((e7.reg 2 * e7.reg 3) % 2 ^ w) }
  have q8 : wrStep d1Prog w (fun _ => 0) e7 = e8 :=
    step_mul (s := e7) (pc := 7) rfl (d1_7)
  let e9 : WRCfg := { e8 with pc := 9, reg := Function.update e8.reg 11 ((e8.reg 10 + e8.reg 8) % 2 ^ w) }
  have q9 : wrStep d1Prog w (fun _ => 0) e8 = e9 :=
    step_add (s := e8) (pc := 8) rfl (d1_8)
  let e10 : WRCfg := { e9 with pc := 10, reg := Function.update e9.reg 9 ((e9.reg 3 * e9.reg 2) % 2 ^ w) }
  have q10 : wrStep d1Prog w (fun _ => 0) e9 = e10 :=
    step_mul (s := e9) (pc := 9) rfl (d1_9)
  let e11 : WRCfg := { e10 with pc := 11, reg := Function.update e10.reg 12 ((e10.reg 11 + e10.reg 9) % 2 ^ w) }
  have q11 : wrStep d1Prog w (fun _ => 0) e10 = e11 :=
    step_add (s := e10) (pc := 10) rfl (d1_10)
  let e12 : WRCfg := { e11 with pc := 12, reg := Function.update e11.reg 14 (2 % 2 ^ w) }
  have q12 : wrStep d1Prog w (fun _ => 0) e11 = e12 :=
    step_const (s := e11) (pc := 11) rfl (d1_11)
  let e13 : WRCfg := { e12 with pc := 13, reg := Function.update e12.reg 9 ((e12.reg 4 * e12.reg 14) % 2 ^ w) }
  have q13 : wrStep d1Prog w (fun _ => 0) e12 = e13 :=
    step_mul (s := e12) (pc := 12) rfl (d1_12)
  let e14 : WRCfg := { e13 with pc := 14, reg := Function.update e13.reg 13 ((e13.reg 12 + e13.reg 9) % 2 ^ w) }
  have q14 : wrStep d1Prog w (fun _ => 0) e13 = e14 :=
    step_add (s := e13) (pc := 13) rfl (d1_13)
  let e15 : WRCfg := { e14 with pc := 15, reg := Function.update e14.reg 15 (1 % 2 ^ w) }
  have q15 : wrStep d1Prog w (fun _ => 0) e14 = e15 :=
    step_const (s := e14) (pc := 14) rfl (d1_14)
  let e16 : WRCfg := { e15 with pc := 16, reg := Function.update e15.reg 18 (2 % 2 ^ w) }
  have q16 : wrStep d1Prog w (fun _ => 0) e15 = e16 :=
    step_const (s := e15) (pc := 15) rfl (d1_15)
  let e17 : WRCfg := { e16 with pc := 17, reg := Function.update e16.reg 0 (0 % 2 ^ w) }
  have q17 : wrStep d1Prog w (fun _ => 0) e16 = e17 :=
    step_const (s := e16) (pc := 16) rfl (d1_16)
  let e18 : WRCfg := { e17 with pc := 18, reg := Function.update e17.reg 5 (0 % 2 ^ w) }
  have q18 : wrStep d1Prog w (fun _ => 0) e17 = e18 :=
    step_const (s := e17) (pc := 17) rfl (d1_17)
  let e19 : WRCfg := { e18 with pc := 19, reg := Function.update e18.reg 5 ((e18.reg 5 + e18.reg 4) % 2 ^ w) }
  have q19 : wrStep d1Prog w (fun _ => 0) e18 = e19 :=
    step_add (s := e18) (pc := 18) rfl (d1_18)
  let e20 : WRCfg := { e19 with pc := 20, reg := Function.update e19.reg 6 (0 % 2 ^ w) }
  have q20 : wrStep d1Prog w (fun _ => 0) e19 = e20 :=
    step_const (s := e19) (pc := 19) rfl (d1_19)
  let e21 : WRCfg := { e20 with pc := 21, reg := Function.update e20.reg 6 ((e20.reg 6 + e20.reg 12) % 2 ^ w) }
  have q21 : wrStep d1Prog w (fun _ => 0) e20 = e21 :=
    step_add (s := e20) (pc := 20) rfl (d1_20)
  let e22 : WRCfg := { e21 with pc := 22, reg := Function.update e21.reg 7 (0 % 2 ^ w) }
  have q22 : wrStep d1Prog w (fun _ => 0) e21 = e22 :=
    step_const (s := e21) (pc := 21) rfl (d1_21)
  let e23 : WRCfg := { e22 with pc := 23, reg := Function.update e22.reg 7 ((e22.reg 7 + e22.reg 13) % 2 ^ w) }
  have q23 : wrStep d1Prog w (fun _ => 0) e22 = e23 :=
    step_add (s := e22) (pc := 22) rfl (d1_22)
  have hrun : (wrStep d1Prog w (fun _ => 0))^[23] e0 = e23 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2, Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4, Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6, Function.iterate_succ_apply, q7, Function.iterate_succ_apply, q8, Function.iterate_succ_apply, q9, Function.iterate_succ_apply, q10, Function.iterate_succ_apply, q11, Function.iterate_succ_apply, q12, Function.iterate_succ_apply, q13, Function.iterate_succ_apply, q14, Function.iterate_succ_apply, q15, Function.iterate_succ_apply, q16, Function.iterate_succ_apply, q17, Function.iterate_succ_apply, q18, Function.iterate_succ_apply, q19, Function.iterate_succ_apply, q20, Function.iterate_succ_apply, q21, Function.iterate_succ_apply, q22, Function.iterate_succ_apply, q23]
    rfl
  refine ⟨e23, hrun, ?_⟩
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e0, wrInit]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · simp [Function.update_apply, enc_getElem?_zero x hD, enc_getElem?_one x hD, enc_getElem?_two x hD,
      Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt h2m,
      Nat.mod_eq_of_lt h3N, Nat.mod_eq_of_lt hN3, Nat.mod_eq_of_lt hNN,
      Nat.mod_eq_of_lt hpow1, Nat.mod_eq_of_lt hpow2, Nat.mod_eq_of_lt hpow3,
      (by ring : 3 + x.N + x.N = 3 + 2 * x.N),
      (by ring : 3 + x.N + x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length),
      (by ring : 3 + 2 * x.N + x.pairs.length * 2 = 3 + 2 * x.N + 2 * x.pairs.length)]
  · intro a
    change e23.mem a = _
    have hmem_eq : e23.mem = e0.mem := rfl
    rw [hmem_eq]
    change x.enc.getD a 0 = (if a < 3 + 2 * x.N + 2 * x.pairs.length then x.enc.getD a 0
      else if a < 3 + 2 * x.N + 2 * x.pairs.length + 0 then
        (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))).getD (a - (3 + 2 * x.N + 2 * x.pairs.length)) 0
      else 0)
    by_cases ha : a < 3 + 2 * x.N + 2 * x.pairs.length
    · simp [ha]
    · rw [if_neg ha, if_neg (by omega : ¬ a < 3 + 2 * x.N + 2 * x.pairs.length + 0)]
      rw [congrFun (mem_zero_inv hlen) a, if_neg ha]


/-! ## The load block (pc 24 to 31) -/

lemma load_block (c : WRCfg) (w N t : ℕ) (i j u v : ℕ)
    (hpc : c.pc = 24)
    (h6 : c.reg 6 = 3 + 2 * N + 2 * t) (h10 : c.reg 10 = 3)
    (h11 : c.reg 11 = 3 + N) (h15 : c.reg 15 = 1)
    (hpair1 : c.mem (3 + 2 * N + 2 * t) = i)
    (hpair2 : c.mem (3 + 2 * N + 2 * t + 1) = j)
    (hu : c.mem (3 + i) = u) (hv : c.mem (3 + N + j) = v)
    (hi : i < 2 ^ w) (hj : j < 2 ^ w)
    (ha1 : 3 + i < 2 ^ w) (ha2 : 3 + 2 * N + 2 * t + 1 < 2 ^ w)
    (ha3 : 3 + N + j < 2 ^ w)
    (huw : u < 2 ^ w) (hvw : v < 2 ^ w) :
    ∃ c', (wrStep d1Prog w (fun _ => 0))^[7] c = c' ∧ c'.pc = 31 ∧
      c'.reg 8 = u ∧ c'.reg 9 = v ∧ c'.mem = c.mem ∧
      (∀ r, r ≠ 8 → r ≠ 9 → c'.reg r = c.reg r)  := by
  let e1 : WRCfg := { c with pc := 25, reg := Function.update c.reg 8 (c.mem (c.reg 6) % 2 ^ w) }
  have q1 : wrStep d1Prog w (fun _ => 0) c = e1 :=
    step_load (s := c) (pc := 24) hpc (d1_24)
  let e2 : WRCfg := { e1 with pc := 26, reg := Function.update e1.reg 8 ((e1.reg 8 + e1.reg 10) % 2 ^ w) }
  have q2 : wrStep d1Prog w (fun _ => 0) e1 = e2 :=
    step_add (s := e1) (pc := 25) rfl (d1_25)
  let e3 : WRCfg := { e2 with pc := 27, reg := Function.update e2.reg 8 (e2.mem (e2.reg 8) % 2 ^ w) }
  have q3 : wrStep d1Prog w (fun _ => 0) e2 = e3 :=
    step_load (s := e2) (pc := 26) rfl (d1_26)
  let e4 : WRCfg := { e3 with pc := 28, reg := Function.update e3.reg 9 ((e3.reg 6 + e3.reg 15) % 2 ^ w) }
  have q4 : wrStep d1Prog w (fun _ => 0) e3 = e4 :=
    step_add (s := e3) (pc := 27) rfl (d1_27)
  let e5 : WRCfg := { e4 with pc := 29, reg := Function.update e4.reg 9 (e4.mem (e4.reg 9) % 2 ^ w) }
  have q5 : wrStep d1Prog w (fun _ => 0) e4 = e5 :=
    step_load (s := e4) (pc := 28) rfl (d1_28)
  let e6 : WRCfg := { e5 with pc := 30, reg := Function.update e5.reg 9 ((e5.reg 9 + e5.reg 11) % 2 ^ w) }
  have q6 : wrStep d1Prog w (fun _ => 0) e5 = e6 :=
    step_add (s := e5) (pc := 29) rfl (d1_29)
  let e7 : WRCfg := { e6 with pc := 31, reg := Function.update e6.reg 9 (e6.mem (e6.reg 9) % 2 ^ w) }
  have q7 : wrStep d1Prog w (fun _ => 0) e6 = e7 :=
    step_load (s := e6) (pc := 30) rfl (d1_30)
  have hrun : (wrStep d1Prog w (fun _ => 0))^[7] c = e7 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2, Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4, Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6, Function.iterate_succ_apply, q7]
    rfl
  refine ⟨e7, hrun, rfl, ?_, ?_, rfl, ?_⟩
  · simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, h6, h10, h11, h15, hpair1, hpair2, hu, hv,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
      Nat.mod_eq_of_lt ha3, Nat.mod_eq_of_lt huw, Nat.mod_eq_of_lt hvw,
      (by omega : i + 3 = 3 + i), (by omega : j + (3 + N) = 3 + N + j)]
  · simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, h6, h10, h11, h15, hpair1, hpair2, hu, hv,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
      Nat.mod_eq_of_lt ha3, Nat.mod_eq_of_lt huw, Nat.mod_eq_of_lt hvw,
      (by omega : i + 3 = 3 + i), (by omega : j + (3 + N) = 3 + N + j)]
  · intro r hr8 hr9
    simp only [e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, hr8, hr9]


/-! ## The arithmetic block (pc 31 to 45) -/

lemma nza_eq (x : ℕ) : 1 - (1 - x) = if x = 0 then 0 else 1 := by
  split <;> omega

lemma mod_two_lt {u w : ℕ} (h : u < 2 ^ w) : u % 2 < 2 ^ w :=
  lt_of_le_of_lt (Nat.mod_le _ _) h

lemma div_two_lt {u w : ℕ} (h : u < 2 ^ w) : u / 2 < 2 ^ w :=
  lt_of_le_of_lt (Nat.div_le_self _ _) h

lemma xor_le_one {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) : Nat.xor x y ≤ 1 := by
  interval_cases x <;> interval_cases y <;> simp

lemma if_le_one_mul (u v : ℕ) :
    (if v ≤ 1 then 0 else u % 2) = (u % 2) * (if v / 2 = 0 then 0 else 1) := by
  have hd : v / 2 = 0 ↔ v ≤ 1 := by
    rw [Nat.div_eq_zero_iff]; omega
  by_cases h : v ≤ 1
  · have h2 : v / 2 = 0 := hd.mpr h
    simp [h, h2]
  · have h2 : v / 2 ≠ 0 := fun h0 => h (hd.mp h0)
    simp [h, h2]

/-- The multiplication the program actually performs, in the exact `1 - (1 - x)` form. -/
def progMul (u v : ℕ) : ℕ :=
  2 * (u / 2 * (v / 2)) + Nat.xor ((u % 2) * (1 - (1 - v / 2)))
    ((v % 2) * (1 - (1 - u / 2)))

lemma progMul_eq_encMul (u v : ℕ) : progMul u v = encMul u v := by
  unfold progMul encMul
  rw [nza_eq, nza_eq]

lemma progMul_wrInt (a b : ℤ) : progMul (wrInt a) (wrInt b) = wrInt (a * b) := by
  rw [progMul_eq_encMul, encMul_wrInt]


lemma arith_block (c : WRCfg) (w : ℕ) (a b : ℤ) (u v : ℕ)
    (hpc : c.pc = 31)
    (h8 : c.reg 8 = u) (h9 : c.reg 9 = v) (h15 : c.reg 15 = 1)
    (hu : u = wrInt a) (hv : v = wrInt b)
    (huw : u < 2 ^ w) (hvw : v < 2 ^ w)
    (hp : (u / 2) * (v / 2) < 2 ^ w)
    (hr : wrInt (a * b) < 2 ^ w) (h1w : 1 < 2 ^ w) :
    ∃ c', (wrStep d1Prog w (fun _ => 0))^[14] c = c' ∧ c'.pc = 45 ∧
      c'.reg 8 = wrInt (a * b) ∧ c'.mem = c.mem ∧
      (∀ r, r ≠ 8 → r ≠ 9 → r ≠ 16 → r ≠ 17 → r ≠ 19 → r ≠ 20 → c'.reg r = c.reg r) := by
  let e1 : WRCfg := { c with pc := 32, reg := Function.update c.reg 16 (((c.reg 8).land (c.reg 15)) % 2 ^ w) }
  have q1 : wrStep d1Prog w (fun _ => 0) c = e1 :=
    step_band (s := c) (pc := 31) hpc (d1_31)
  let e2 : WRCfg := { e1 with pc := 33, reg := Function.update e1.reg 8 (e1.reg 8 / 2 ^ (e1.reg 15) % 2 ^ w) }
  have q2 : wrStep d1Prog w (fun _ => 0) e1 = e2 :=
    step_shr (s := e1) (pc := 32) rfl (d1_32)
  let e3 : WRCfg := { e2 with pc := 34, reg := Function.update e2.reg 17 (((e2.reg 9).land (e2.reg 15)) % 2 ^ w) }
  have q3 : wrStep d1Prog w (fun _ => 0) e2 = e3 :=
    step_band (s := e2) (pc := 33) rfl (d1_33)
  let e4 : WRCfg := { e3 with pc := 35, reg := Function.update e3.reg 9 (e3.reg 9 / 2 ^ (e3.reg 15) % 2 ^ w) }
  have q4 : wrStep d1Prog w (fun _ => 0) e3 = e4 :=
    step_shr (s := e3) (pc := 34) rfl (d1_34)
  let e5 : WRCfg := { e4 with pc := 36, reg := Function.update e4.reg 19 ((e4.reg 15 - e4.reg 8) % 2 ^ w) }
  have q5 : wrStep d1Prog w (fun _ => 0) e4 = e5 :=
    step_sub (s := e4) (pc := 35) rfl (d1_35)
  let e6 : WRCfg := { e5 with pc := 37, reg := Function.update e5.reg 19 ((e5.reg 15 - e5.reg 19) % 2 ^ w) }
  have q6 : wrStep d1Prog w (fun _ => 0) e5 = e6 :=
    step_sub (s := e5) (pc := 36) rfl (d1_36)
  let e7 : WRCfg := { e6 with pc := 38, reg := Function.update e6.reg 20 ((e6.reg 15 - e6.reg 9) % 2 ^ w) }
  have q7 : wrStep d1Prog w (fun _ => 0) e6 = e7 :=
    step_sub (s := e6) (pc := 37) rfl (d1_37)
  let e8 : WRCfg := { e7 with pc := 39, reg := Function.update e7.reg 20 ((e7.reg 15 - e7.reg 20) % 2 ^ w) }
  have q8 : wrStep d1Prog w (fun _ => 0) e7 = e8 :=
    step_sub (s := e7) (pc := 38) rfl (d1_38)
  let e9 : WRCfg := { e8 with pc := 40, reg := Function.update e8.reg 16 ((e8.reg 16 * e8.reg 20) % 2 ^ w) }
  have q9 : wrStep d1Prog w (fun _ => 0) e8 = e9 :=
    step_mul (s := e8) (pc := 39) rfl (d1_39)
  let e10 : WRCfg := { e9 with pc := 41, reg := Function.update e9.reg 17 ((e9.reg 17 * e9.reg 19) % 2 ^ w) }
  have q10 : wrStep d1Prog w (fun _ => 0) e9 = e10 :=
    step_mul (s := e9) (pc := 40) rfl (d1_40)
  let e11 : WRCfg := { e10 with pc := 42, reg := Function.update e10.reg 8 ((e10.reg 8 * e10.reg 9) % 2 ^ w) }
  have q11 : wrStep d1Prog w (fun _ => 0) e10 = e11 :=
    step_mul (s := e10) (pc := 41) rfl (d1_41)
  let e12 : WRCfg := { e11 with pc := 43, reg := Function.update e11.reg 8 (e11.reg 8 * 2 ^ (e11.reg 15) % 2 ^ w) }
  have q12 : wrStep d1Prog w (fun _ => 0) e11 = e12 :=
    step_shl (s := e11) (pc := 42) rfl (d1_42)
  let e13 : WRCfg := { e12 with pc := 44, reg := Function.update e12.reg 16 (((e12.reg 16).xor (e12.reg 17)) % 2 ^ w) }
  have q13 : wrStep d1Prog w (fun _ => 0) e12 = e13 :=
    step_bxor (s := e12) (pc := 43) rfl (d1_43)
  let e14 : WRCfg := { e13 with pc := 45, reg := Function.update e13.reg 8 ((e13.reg 8 + e13.reg 16) % 2 ^ w) }
  have q14 : wrStep d1Prog w (fun _ => 0) e13 = e14 :=
    step_add (s := e13) (pc := 44) rfl (d1_44)
  have hrun : (wrStep d1Prog w (fun _ => 0))^[14] c = e14 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2, Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4, Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6, Function.iterate_succ_apply, q7, Function.iterate_succ_apply, q8, Function.iterate_succ_apply, q9, Function.iterate_succ_apply, q10, Function.iterate_succ_apply, q11, Function.iterate_succ_apply, q12, Function.iterate_succ_apply, q13, Function.iterate_succ_apply, q14]
    rfl
  have hp2 : 2 * ((u / 2) * (v / 2)) < 2 ^ w := by
    have h1 : u / 2 = a.natAbs := by rw [hu, wrInt_div2]
    have h2 : v / 2 = b.natAbs := by rw [hv, wrInt_div2]
    rw [h1, h2]
    have h3 : wrInt (a * b) = 2 * (a * b).natAbs + (if a * b < 0 then 1 else 0) := rfl
    rw [h3, Int.natAbs_mul] at hr
    omega
  have hsa : u % 2 ≤ 1 := by omega
  have hsb : v % 2 ≤ 1 := by omega
  have hnza : (if u / 2 = 0 then 0 else 1) ≤ 1 := by split <;> omega
  have hnzb : (if v / 2 = 0 then 0 else 1) ≤ 1 := by split <;> omega
  have hxor_lt : Nat.xor ((u % 2) * (if v / 2 = 0 then 0 else 1))
      ((v % 2) * (if u / 2 = 0 then 0 else 1)) < 2 ^ w := by
    have h1 : (u % 2) * (if v / 2 = 0 then 0 else 1) ≤ 1 := by
      simpa using Nat.mul_le_mul hsa hnzb
    have h2 : (v % 2) * (if u / 2 = 0 then 0 else 1) ≤ 1 := by
      simpa using Nat.mul_le_mul hsb hnza
    have h3 := xor_le_one h1 h2
    omega
  have hs1 : 1 - u / 2 < 2 ^ w := lt_of_le_of_lt (Nat.sub_le _ _) h1w
  have hs2 : 1 - (1 - u / 2) < 2 ^ w := lt_of_le_of_lt (Nat.sub_le _ _) h1w
  have hs3 : 1 - v / 2 < 2 ^ w := lt_of_le_of_lt (Nat.sub_le _ _) h1w
  have hs4 : 1 - (1 - v / 2) < 2 ^ w := lt_of_le_of_lt (Nat.sub_le _ _) h1w
  have hm1 : (u % 2) * (if v / 2 = 0 then 0 else 1) < 2 ^ w :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul hsa hnzb) h1w
  have hm2 : (v % 2) * (if u / 2 = 0 then 0 else 1) < 2 ^ w :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul hsb hnza) h1w
  refine ⟨e14, hrun, rfl, ?_, rfl, ?_⟩
  · have hsum : 2 * (u / 2 * (v / 2)) +
        Nat.xor ((u % 2) * (1 - (1 - v / 2))) ((v % 2) * (1 - (1 - u / 2))) < 2 ^ w := by
      have h := encMul_wrInt a b
      rw [← hu, ← hv] at h
      have h2 : progMul u v = wrInt (a * b) := by rw [progMul_eq_encMul]; exact h
      have h3 : progMul u v < 2 ^ w := by rw [h2]; exact hr
      exact h3
    have hm1' : (u % 2) * (1 - (1 - v / 2)) < 2 ^ w := by
      have hle : (u % 2) * (1 - (1 - v / 2)) ≤ 1 := by
        simpa using Nat.mul_le_mul hsa (Nat.sub_le (1 : ℕ) (1 - v / 2))
      exact lt_of_le_of_lt hle h1w
    have hm2' : (v % 2) * (1 - (1 - u / 2)) < 2 ^ w := by
      have hle : (v % 2) * (1 - (1 - u / 2)) ≤ 1 := by
        simpa using Nat.mul_le_mul hsb (Nat.sub_le (1 : ℕ) (1 - u / 2))
      exact lt_of_le_of_lt hle h1w
    have hval : e14.reg 8 = progMul u v := by
      simp only [e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
      simp [Function.update_apply, h8, h9, h15, Nat.and_one_is_mod, progMul,
        Nat.mod_eq_of_lt huw, Nat.mod_eq_of_lt hvw, Nat.mod_eq_of_lt hp,
        Nat.mod_eq_of_lt (mod_two_lt huw), Nat.mod_eq_of_lt (mod_two_lt hvw),
        Nat.mod_eq_of_lt (div_two_lt huw), Nat.mod_eq_of_lt (div_two_lt hvw),
        Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2, Nat.mod_eq_of_lt hs3, Nat.mod_eq_of_lt hs4,
        Nat.mod_eq_of_lt hm1', Nat.mod_eq_of_lt hm2',
        (by ring : u / 2 * (v / 2) * 2 = 2 * (u / 2 * (v / 2)))]
      exact Nat.mod_eq_of_lt hsum
    rw [hval, hu, hv, progMul_wrInt]
  · intro r hr8 hr9 hr16 hr17 hr19 hr20
    simp only [e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    simp [Function.update_apply, hr8, hr9, hr16, hr17, hr19, hr20]



/-! ## The store block (pc 45 to 23) -/

lemma store_block (c : WRCfg) (w N t B m : ℕ) (ans : ℕ)
    (hpc : c.pc = 45)
    (h5 : c.reg 5 = m - t) (h6 : c.reg 6 = 3 + 2 * N + 2 * t)
    (h7 : c.reg 7 = B + t) (h8 : c.reg 8 = ans)
    (h15 : c.reg 15 = 1) (h18 : c.reg 18 = 2)
    (h6w : 3 + 2 * N + 2 * t + 2 < 2 ^ w) (h7w : B + t + 1 < 2 ^ w)
    (h5w : m - t - 1 < 2 ^ w) :
    ∃ c', (wrStep d1Prog w (fun _ => 0))^[5] c = c' ∧ c'.pc = 23 ∧
      c'.mem = Function.update c.mem (B + t) ans ∧
      c'.reg 5 = m - (t + 1) ∧ c'.reg 6 = 3 + 2 * N + 2 * (t + 1) ∧
      c'.reg 7 = B + t + 1 ∧
      (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → c'.reg r = c.reg r) := by
  let e1 : WRCfg := { c with pc := 46, mem := Function.update c.mem (c.reg 7) (c.reg 8) }
  have q1 : wrStep d1Prog w (fun _ => 0) c = e1 :=
    step_store (s := c) (pc := 45) hpc (d1_45)
  let e2 : WRCfg := { e1 with pc := 47, reg := Function.update e1.reg 6 ((e1.reg 6 + e1.reg 18) % 2 ^ w) }
  have q2 : wrStep d1Prog w (fun _ => 0) e1 = e2 :=
    step_add (s := e1) (pc := 46) rfl (d1_46)
  let e3 : WRCfg := { e2 with pc := 48, reg := Function.update e2.reg 7 ((e2.reg 7 + e2.reg 15) % 2 ^ w) }
  have q3 : wrStep d1Prog w (fun _ => 0) e2 = e3 :=
    step_add (s := e2) (pc := 47) rfl (d1_47)
  let e4 : WRCfg := { e3 with pc := 49, reg := Function.update e3.reg 5 ((e3.reg 5 - e3.reg 15) % 2 ^ w) }
  have q4 : wrStep d1Prog w (fun _ => 0) e3 = e4 :=
    step_sub (s := e3) (pc := 48) rfl (d1_48)
  let e5 : WRCfg := { e4 with pc := 23 }
  have q5 : wrStep d1Prog w (fun _ => 0) e4 = e5 :=
    step_jmp (s := e4) (pc := 49) rfl (d1_49)
  have hrun : (wrStep d1Prog w (fun _ => 0))^[5] c = e5 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2, Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4, Function.iterate_succ_apply, q5]
    rfl
  refine ⟨e5, hrun, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e5, e4, e3, e2, e1]
    simp [Function.update_apply, h7, h8]
  · simp only [e5, e4, e3, e2, e1]
    simp [Function.update_apply, h5, h15, Nat.mod_eq_of_lt h5w]
    omega
  · simp only [e5, e4, e3, e2, e1]
    simp [Function.update_apply, h6, h18, Nat.mod_eq_of_lt h6w]
    omega
  · simp only [e5, e4, e3, e2, e1]
    simp [Function.update_apply, h7, h15, Nat.mod_eq_of_lt h7w]
  · intro r hr5 hr6 hr7
    simp only [e5, e4, e3, e2, e1]
    simp [Function.update_apply, hr5, hr6, hr7]


/-! ## Memory invariant helpers -/

lemma PairInv.mem_lt {inp : List ℕ} {N m B t : ℕ} {ans : List ℕ} {c : WRCfg}
    (h : PairInv inp N m B t ans c) {a : ℕ} (ha : a < B) :
    c.mem a = inp.getD a 0 := by
  rw [h.mem a, if_pos ha]

lemma mem_step {inp : List ℕ} {N m B t : ℕ} {ans : List ℕ} {c : WRCfg} {v : ℕ}
    (hmem : ∀ a, c.mem a = if a < B then inp.getD a 0
      else if a < B + t then ans.getD (a - B) 0 else 0)
    (hv : v = ans.getD t 0) :
    ∀ a, Function.update c.mem (B + t) v a =
      if a < B then inp.getD a 0
      else if a < B + (t + 1) then ans.getD (a - B) 0 else 0 := by
  intro a
  by_cases ha : a = B + t
  · subst ha
    rw [Function.update_self, hv]
    rw [if_neg (by omega : ¬ B + t < B), if_pos (by omega : B + t < B + (t + 1)),
      Nat.add_sub_cancel_left]
  · rw [Function.update_of_ne ha, hmem a]
    by_cases h1 : a < B
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : a < B + t
      · rw [if_pos h2, if_pos (by omega : a < B + (t + 1))]
      · rw [if_neg h2]
        have h3 : ¬ a < B + (t + 1) := by omega
        rw [if_neg h3]

lemma ans_getD {ε : ℝ} {K : ℕ} (x : ThinInst ε K) {t : ℕ} (ht : t < x.pairs.length) :
    (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))).getD t 0 =
      wrInt (x.prod (x.pairs.get ⟨t, ht⟩).1 (x.pairs.get ⟨t, ht⟩).2) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht]
  rfl

lemma pairs_length_le {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) :
    x.pairs.length ≤ x.N ^ 2 := by
  have h := x.hP.2
  rw [hD] at h
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h
  have h' : (x.pairs.length : ℝ) ≤ ((x.N ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

lemma two_enc_length_lt {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) : 2 * x.enc.length < 2 ^ w := by
  have hbig := (enc_pow_bound x hD hw).2
  have hlog : (8 * K + 20 + 1) * (Nat.log 2 (x.enc.length + 1) + 1) ≤ w := hw.1
  rcases Nat.eq_zero_or_pos x.N with hN | hN
  · have hm : x.pairs.length = 0 := by
      have h := pairs_length_le x hD
      rw [hN] at h
      simpa using h
    have hlen : x.enc.length = 3 := by
      rw [enc_length_of_D_one x hD, hN, hm]
    have hlog4 : Nat.log 2 (x.enc.length + 1) + 1 = 3 := by
      rw [hlen]; norm_num
    have hw3 : 3 ≤ w := by
      have := hlog
      rw [hlog4] at this
      nlinarith
    rw [hlen]
    calc 2 * 3 = 6 := by norm_num
      _ < 8 := by norm_num
      _ = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw3
  · have hm := pairs_length_le x hD
    have hlen := enc_length_of_D_one x hD
    have hbound : x.enc.length + 1 ≤ (x.N + 1) ^ 3 := by
      rw [hlen]
      nlinarith [hm]
    have h4 : 2 * (x.enc.length + 1) ≤ (x.N + 1) ^ 4 := by
      have h2N : 2 ≤ x.N + 1 := by omega
      nlinarith [hbound, h2N]
    have h5 : (x.N + 1) ^ 4 ≤ (x.N + 1) ^ (8 * K + 21) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : 2 * x.enc.length < 2 * (x.enc.length + 1) := by omega
    omega


/-! ## One iteration of the pair loop -/

lemma iterate_trans {α : Type} {f : α → α} {a b c : α} {m n : ℕ}
    (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[m + n] a = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

lemma one_lt_two_pow_of_WROK {wc : ℕ} {input : List ℕ} {w : ℕ} (hw : WROK wc input w) :
    1 < 2 ^ w := by
  have hlog := hw.1
  have h1 : 1 ≤ Nat.log 2 (input.length + 1) + 1 := by omega
  have hw1 : 0 < w := by
    have h2 : wc + 1 ≤ w := by
      calc wc + 1 = (wc + 1) * 1 := by ring
        _ ≤ (wc + 1) * (Nat.log 2 (input.length + 1) + 1) := Nat.mul_le_mul_left _ h1
        _ ≤ w := hlog
    omega
  calc 1 = 2 ^ 0 := by norm_num
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw1

lemma pair_step {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) {t : ℕ} (ht : t < x.pairs.length) {c : WRCfg}
    (hinv : PairInv x.enc x.N x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) t
      (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))) c) :
    ∃ c', (wrStep d1Prog w (fun _ => 0))^[27] c = c' ∧
      PairInv x.enc x.N x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) (t + 1)
        (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))) c' := by
  have h1w : 1 < 2 ^ w := one_lt_two_pow_of_WROK hw
  have hBlt : x.enc.length < 2 ^ w := (enc_pow_bound x hD hw).1
  have h2B : 2 * x.enc.length < 2 ^ w := two_enc_length_lt x hD hw
  have hB : 3 + 2 * x.N + 2 * x.pairs.length = x.enc.length :=
    (enc_length_of_D_one x hD).symm
  have hNlt : x.N < 2 ^ w := by
    have := hBlt; rw [← hB] at this; omega
  have hmlt : x.pairs.length < 2 ^ w := by
    have := hBlt; rw [← hB] at this; omega
  have hBw : 3 + 2 * x.N + 2 * x.pairs.length < 2 ^ w := by
    rw [hB]; exact hBlt
  -- the `jz` at the loop head is not taken
  have h5ne : c.reg 5 ≠ 0 := by rw [hinv.r5]; omega
  let c1 : WRCfg := { c with pc := 24 }
  have hjz : wrStep d1Prog w (fun _ => 0) c = c1 := by
    rw [step_jz (s := c) (pc := 23) hinv.pc (d1_23)]
    simp [c1, h5ne]
  -- the pair currently processed
  set i : ℕ := (x.pairs.get ⟨t, ht⟩).1 with hi_def
  set j : ℕ := (x.pairs.get ⟨t, ht⟩).2 with hj_def
  have hmem_pair := List.get_mem x.pairs ⟨t, ht⟩
  have hiN : i < x.N := (x.hP.1 _ hmem_pair).1
  have hjN : j < x.N := (x.hP.1 _ hmem_pair).2
  have hpair1 : c1.mem (3 + 2 * x.N + 2 * t) = i := by
    have h := hinv.mem (3 + 2 * x.N + 2 * t)
    have hlt : 3 + 2 * x.N + 2 * t < 3 + 2 * x.N + 2 * x.pairs.length := by omega
    rw [if_pos hlt] at h
    change c.mem (3 + 2 * x.N + 2 * t) = i
    rw [h, enc_getD_pair_fst x hD ht]
  have hpair2 : c1.mem (3 + 2 * x.N + 2 * t + 1) = j := by
    have h := hinv.mem (3 + 2 * x.N + 2 * t + 1)
    have hlt : 3 + 2 * x.N + 2 * t + 1 < 3 + 2 * x.N + 2 * x.pairs.length := by omega
    rw [if_pos hlt] at h
    change c.mem (3 + 2 * x.N + 2 * t + 1) = j
    rw [h, enc_getD_pair_snd x hD ht]
  have hu : c1.mem (3 + i) = wrInt (x.X i 0) := by
    have h := hinv.mem (3 + i)
    have hlt : 3 + i < 3 + 2 * x.N + 2 * x.pairs.length := by omega
    rw [if_pos hlt] at h
    change c.mem (3 + i) = wrInt (x.X i 0)
    rw [h, enc_getD_X x hD hiN]
  have hv : c1.mem (3 + x.N + j) = wrInt (x.Y 0 j) := by
    have h := hinv.mem (3 + x.N + j)
    have hlt : 3 + x.N + j < 3 + 2 * x.N + 2 * x.pairs.length := by omega
    rw [if_pos hlt] at h
    change c.mem (3 + x.N + j) = wrInt (x.Y 0 j)
    rw [h, enc_getD_Y x hD hjN]
  -- load
  obtain ⟨c2, hrun2, hpc2, h8_2, h9_2, hmem2, hpres2⟩ :=
    load_block (c := c1) (w := w) (N := x.N) (t := t) (i := i) (j := j)
      (u := wrInt (x.X i 0)) (v := wrInt (x.Y 0 j))
      rfl (by simpa using hinv.r6) (by simpa using hinv.r10)
      (by simpa using hinv.r11) (by simpa using hinv.r15)
      hpair1 hpair2 hu hv
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (X_lt_two_pow x hD hw hiN) (Y_lt_two_pow x hD hw hjN)
  -- arithmetic
  have h15_2 : c2.reg 15 = 1 := by
    rw [hpres2 15 (by norm_num) (by norm_num)]
    exact hinv.r15
  obtain ⟨c3, hrun3, hpc3, h8_3, hmem3, hpres3⟩ :=
    arith_block (c := c2) (w := w) (a := x.X i 0) (b := x.Y 0 j)
      (u := wrInt (x.X i 0)) (v := wrInt (x.Y 0 j))
      hpc2 h8_2 h9_2 h15_2 rfl rfl
      (X_lt_two_pow x hD hw hiN) (Y_lt_two_pow x hD hw hjN)
      (prod_abs_lt_two_pow x hD hw hiN hjN)
      (prod_lt_two_pow x hD hw hiN hjN) h1w
  -- store
  have h5_3 : c3.reg 5 = x.pairs.length - t := by
    rw [hpres3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hpres2 5 (by norm_num) (by norm_num)]
    exact hinv.r5
  have h6_3 : c3.reg 6 = 3 + 2 * x.N + 2 * t := by
    rw [hpres3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hpres2 6 (by norm_num) (by norm_num)]
    exact hinv.r6
  have h7_3 : c3.reg 7 = (3 + 2 * x.N + 2 * x.pairs.length) + t := by
    rw [hpres3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hpres2 7 (by norm_num) (by norm_num)]
    exact hinv.r7
  have h15_3 : c3.reg 15 = 1 := by
    rw [hpres3 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hpres2 15 (by norm_num) (by norm_num)]
    exact hinv.r15
  have h18_3 : c3.reg 18 = 2 := by
    rw [hpres3 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hpres2 18 (by norm_num) (by norm_num)]
    exact hinv.r18
  have h6w : 3 + 2 * x.N + 2 * t + 2 < 2 ^ w := by omega
  have h7w : (3 + 2 * x.N + 2 * x.pairs.length) + t + 1 < 2 ^ w := by
    have h2B' : 2 * (3 + 2 * x.N + 2 * x.pairs.length) < 2 ^ w := by
      rw [hB]; exact h2B
    omega
  have h5w : x.pairs.length - t - 1 < 2 ^ w := by omega
  obtain ⟨c4, hrun4, hpc4, hmem4, h5_4, h6_4, h7_4, hpres4⟩ :=
    store_block (c := c3) (w := w) (N := x.N) (t := t)
      (B := 3 + 2 * x.N + 2 * x.pairs.length) (m := x.pairs.length)
      (ans := wrInt (x.X i 0 * x.Y 0 j))
      hpc3 h5_3 h6_3 h7_3 h8_3 h15_3 h18_3 h6w h7w h5w
  -- memory invariant after the store
  have hv' : wrInt (x.X i 0 * x.Y 0 j) =
      (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))).getD t 0 := by
    rw [ans_getD x ht, ← hi_def, ← hj_def, prod_of_D_one x hD i j]
  have hmem_c4 : c4.mem = Function.update c.mem (3 + 2 * x.N + 2 * x.pairs.length + t)
      (wrInt (x.X i 0 * x.Y 0 j)) := by
    rw [hmem4, hmem3, hmem2]
  refine ⟨c4, ?_, ?_⟩
  · have hstep1 : (wrStep d1Prog w (fun _ => 0))^[1] c = c1 := by simpa using hjz
    have h8 : (wrStep d1Prog w (fun _ => 0))^[8] c = c2 := by
      rw [show 8 = 7 + 1 by norm_num, Function.iterate_add_apply, hstep1, hrun2]
    have h22 : (wrStep d1Prog w (fun _ => 0))^[22] c = c3 := by
      rw [show 22 = 14 + 8 by norm_num, Function.iterate_add_apply, h8, hrun3]
    rw [show 27 = 5 + 22 by norm_num, Function.iterate_add_apply, h22, hrun4]
  · refine ⟨hpc4, ?_, ?_, ?_, h6_4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpres4 0 (by norm_num) (by norm_num) (by norm_num),
        hpres3 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 0 (by norm_num) (by norm_num)]
      exact hinv.r0
    · rw [hpres4 4 (by norm_num) (by norm_num) (by norm_num),
        hpres3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 4 (by norm_num) (by norm_num)]
      exact hinv.r4
    · exact h5_4
    · exact h7_4
    · rw [hpres4 10 (by norm_num) (by norm_num) (by norm_num),
        hpres3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 10 (by norm_num) (by norm_num)]
      exact hinv.r10
    · rw [hpres4 11 (by norm_num) (by norm_num) (by norm_num),
        hpres3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 11 (by norm_num) (by norm_num)]
      exact hinv.r11
    · rw [hpres4 12 (by norm_num) (by norm_num) (by norm_num),
        hpres3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 12 (by norm_num) (by norm_num)]
      exact hinv.r12
    · rw [hpres4 13 (by norm_num) (by norm_num) (by norm_num),
        hpres3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 13 (by norm_num) (by norm_num)]
      exact hinv.r13
    · rw [hpres4 15 (by norm_num) (by norm_num) (by norm_num),
        hpres3 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 15 (by norm_num) (by norm_num)]
      exact hinv.r15
    · rw [hpres4 18 (by norm_num) (by norm_num) (by norm_num),
        hpres3 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hpres2 18 (by norm_num) (by norm_num)]
      exact hinv.r18
    · intro a
      rw [hmem_c4]
      exact mem_step (N := x.N) (m := x.pairs.length) hinv.mem hv' a


/-! ## The pair loop -/

/-- State after the pair loop has finished: control is at the copy setup. -/
structure CopyInv (inp ans : List ℕ) (m B : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 50
  r0 : c.reg 0 = 0
  r4 : c.reg 4 = m
  r13 : c.reg 13 = B
  r15 : c.reg 15 = 1
  r18 : c.reg 18 = 2
  mem : ∀ a, c.mem a = if a < B then inp.getD a 0
    else if a < B + m then ans.getD (a - B) 0 else 0

lemma pair_loop_aux {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) :
    ∀ (n t : ℕ) (c : WRCfg), t + n = x.pairs.length →
      PairInv x.enc x.N x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) t
        (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))) c →
      ∃ c', (wrStep d1Prog w (fun _ => 0))^[27 * n + 1] c = c' ∧
        CopyInv x.enc (x.pairs.map (fun p => wrInt (x.prod p.1 p.2)))
          x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) c' := by
  intro n
  induction n with
  | zero =>
    intro t c ht hinv
    have ht_eq : t = x.pairs.length := by omega
    have h5 : c.reg 5 = 0 := by rw [hinv.r5, ht_eq]; omega
    let c1 : WRCfg := { c with pc := 50 }
    have hjz : wrStep d1Prog w (fun _ => 0) c = c1 := by
      rw [step_jz (s := c) (pc := 23) hinv.pc (d1_23)]
      simp [c1, h5]
    refine ⟨c1, ?_, ?_⟩
    · rw [show 27 * 0 + 1 = 1 by norm_num]
      simpa using hjz
    · exact ⟨rfl, hinv.r0, hinv.r4, hinv.r13, hinv.r15, hinv.r18,
        by simpa [ht_eq] using hinv.mem⟩
  | succ n ih =>
    intro t c ht hinv
    have htlt : t < x.pairs.length := by omega
    obtain ⟨c1, hrun1, hinv1⟩ := pair_step x hD hw htlt hinv
    have ht1 : (t + 1) + n = x.pairs.length := by omega
    obtain ⟨c2, hrun2, hinv2⟩ := ih (t + 1) c1 ht1 hinv1
    refine ⟨c2, ?_, hinv2⟩
    rw [show 27 * (n + 1) + 1 = (27 * n + 1) + 27 by ring,
      Function.iterate_add_apply, hrun1, hrun2]

/-! ## The output copy loop -/

/-- State at the head of the copy loop with `k` entries copied. -/
structure CopyLoopInv (inp ans : List ℕ) (B m k : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 56
  r5 : c.reg 5 = m - k
  r19 : c.reg 19 = B + k
  r20 : c.reg 20 = k
  r0 : c.reg 0 = 0
  r15 : c.reg 15 = 1
  mem : ∀ a, c.mem a = if a < k then ans.getD a 0
    else if a < B then inp.getD a 0
    else if a < B + m then ans.getD (a - B) 0 else 0

/-- State when the copy loop is done and control is at the final `add`. -/
structure CopyMid (inp ans : List ℕ) (B m : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 63
  r20 : c.reg 20 = m
  r0 : c.reg 0 = 0
  r15 : c.reg 15 = 1
  mem : ∀ a, c.mem a = if a < m then ans.getD a 0
    else if a < B then inp.getD a 0
    else if a < B + m then ans.getD (a - B) 0 else 0

/-- Final state: halted with `R 0 = m` and the answer copied to the front of memory. -/
structure CopyDone (inp ans : List ℕ) (B m : ℕ) (c : WRCfg) : Prop where
  pc : c.pc = 65
  r0 : c.reg 0 = m
  mem : ∀ a, c.mem a = if a < m then ans.getD a 0
    else if a < B then inp.getD a 0
    else if a < B + m then ans.getD (a - B) 0 else 0

lemma wrOutput_eq {s : WRCfg} {l : List ℕ} (h0 : s.reg 0 = l.length)
    (hm : ∀ i < l.length, s.mem i = l.getD i 0) : wrOutput s = l := by
  unfold wrOutput
  rw [h0]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    rw [hm i (by simpa using h1), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using h1)]
    rfl

lemma copy_setup (c : WRCfg) (w m B : ℕ) (inp ans : List ℕ)
    (h : CopyInv inp ans m B c) (hBw : B < 2 ^ w) (hmw : m < 2 ^ w) :
    ∃ c', (wrStep d1Prog w (fun _ => 0))^[6] c = c' ∧
      CopyLoopInv inp ans B m 0 c' := by
  let e1 : WRCfg := { c with pc := 51, reg := Function.update c.reg 19 (0 % 2 ^ w) }
  have q1 : wrStep d1Prog w (fun _ => 0) c = e1 :=
    step_const (s := c) (pc := 50) h.pc (d1_50)
  let e2 : WRCfg := { e1 with pc := 52, reg := Function.update e1.reg 19 ((e1.reg 19 + e1.reg 13) % 2 ^ w) }
  have q2 : wrStep d1Prog w (fun _ => 0) e1 = e2 :=
    step_add (s := e1) (pc := 51) rfl (d1_51)
  let e3 : WRCfg := { e2 with pc := 53, reg := Function.update e2.reg 20 (0 % 2 ^ w) }
  have q3 : wrStep d1Prog w (fun _ => 0) e2 = e3 :=
    step_const (s := e2) (pc := 52) rfl (d1_52)
  let e4 : WRCfg := { e3 with pc := 54, reg := Function.update e3.reg 20 ((e3.reg 20 + e3.reg 0) % 2 ^ w) }
  have q4 : wrStep d1Prog w (fun _ => 0) e3 = e4 :=
    step_add (s := e3) (pc := 53) rfl (d1_53)
  let e5 : WRCfg := { e4 with pc := 55, reg := Function.update e4.reg 5 (0 % 2 ^ w) }
  have q5 : wrStep d1Prog w (fun _ => 0) e4 = e5 :=
    step_const (s := e4) (pc := 54) rfl (d1_54)
  let e6 : WRCfg := { e5 with pc := 56, reg := Function.update e5.reg 5 ((e5.reg 5 + e5.reg 4) % 2 ^ w) }
  have q6 : wrStep d1Prog w (fun _ => 0) e5 = e6 :=
    step_add (s := e5) (pc := 55) rfl (d1_55)
  have hrun : (wrStep d1Prog w (fun _ => 0))^[6] c = e6 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4,
      Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6]
    rfl
  refine ⟨e6, hrun, ?_⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [h.r4, Nat.mod_eq_of_lt hmw]
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [h.r13, Nat.mod_eq_of_lt hBw]
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [h.r0]
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [h.r0]
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [h.r15]
  · intro a
    simpa using h.mem a

lemma getD_lt_of_mem {l : List ℕ} {w : ℕ} (h : ∀ x ∈ l, x < 2 ^ w) {k : ℕ}
    (hk : k < l.length) : l.getD k 0 < 2 ^ w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact h _ (List.getElem_mem hk)

lemma copy_mem_step {inp ans : List ℕ} {B m k : ℕ} {c : WRCfg} {v : ℕ}
    (hmem : ∀ a, c.mem a = if a < k then ans.getD a 0
      else if a < B then inp.getD a 0
      else if a < B + m then ans.getD (a - B) 0 else 0)
    (hv : v = ans.getD k 0) :
    ∀ a, Function.update c.mem k v a =
      if a < k + 1 then ans.getD a 0
      else if a < B then inp.getD a 0
      else if a < B + m then ans.getD (a - B) 0 else 0 := by
  intro a
  by_cases ha : a = k
  · subst ha
    rw [Function.update_self, hv, if_pos (by omega)]
  · rw [Function.update_of_ne ha, hmem a]
    by_cases h1 : a < k
    · rw [if_pos h1, if_pos (by omega)]
    · have hk1 : ¬ a < k + 1 := by omega
      rw [if_neg h1, if_neg hk1]

lemma copy_body (c : WRCfg) (w m B k : ℕ) (inp ans : List ℕ)
    (hpc : c.pc = 57)
    (hr5 : c.reg 5 = m - k) (hr19 : c.reg 19 = B + k) (hr20 : c.reg 20 = k)
    (hr0 : c.reg 0 = 0) (hr15 : c.reg 15 = 1)
    (hmem : ∀ a, c.mem a = if a < k then ans.getD a 0
      else if a < B then inp.getD a 0
      else if a < B + m then ans.getD (a - B) 0 else 0)
    (hk : k < m) (hlen : ans.length = m)
    (hBw : B + m < 2 ^ w) (hmw : m < 2 ^ w)
    (hansw : ∀ x ∈ ans, x < 2 ^ w) :
    ∃ c', (wrStep d1Prog w (fun _ => 0))^[6] c = c' ∧
      CopyLoopInv inp ans B m (k + 1) c' := by
  have hkm : k < ans.length := by omega
  have hval : ans.getD k 0 < 2 ^ w := getD_lt_of_mem hansw hkm
  have hmemk : c.mem (B + k) = ans.getD k 0 := by
    rw [hmem (B + k)]
    rw [if_neg (by omega : ¬ B + k < k), if_neg (by omega : ¬ B + k < B),
      if_pos (by omega : B + k < B + m), Nat.add_sub_cancel_left]
  let e1 : WRCfg := { c with pc := 58, reg := Function.update c.reg 8 (c.mem (c.reg 19) % 2 ^ w) }
  have q1 : wrStep d1Prog w (fun _ => 0) c = e1 :=
    step_load (s := c) (pc := 57) hpc (d1_57)
  let e2 : WRCfg := { e1 with pc := 59, mem := Function.update e1.mem (e1.reg 20) (e1.reg 8) }
  have q2 : wrStep d1Prog w (fun _ => 0) e1 = e2 :=
    step_store (s := e1) (pc := 58) rfl (d1_58)
  let e3 : WRCfg := { e2 with pc := 60, reg := Function.update e2.reg 19 ((e2.reg 19 + e2.reg 15) % 2 ^ w) }
  have q3 : wrStep d1Prog w (fun _ => 0) e2 = e3 :=
    step_add (s := e2) (pc := 59) rfl (d1_59)
  let e4 : WRCfg := { e3 with pc := 61, reg := Function.update e3.reg 20 ((e3.reg 20 + e3.reg 15) % 2 ^ w) }
  have q4 : wrStep d1Prog w (fun _ => 0) e3 = e4 :=
    step_add (s := e3) (pc := 60) rfl (d1_60)
  let e5 : WRCfg := { e4 with pc := 62, reg := Function.update e4.reg 5 ((e4.reg 5 - e4.reg 15) % 2 ^ w) }
  have q5 : wrStep d1Prog w (fun _ => 0) e4 = e5 :=
    step_sub (s := e4) (pc := 61) rfl (d1_61)
  let e6 : WRCfg := { e5 with pc := 56 }
  have q6 : wrStep d1Prog w (fun _ => 0) e5 = e6 :=
    step_jmp (s := e5) (pc := 62) rfl (d1_62)
  have hrun : (wrStep d1Prog w (fun _ => 0))^[6] c = e6 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2,
      Function.iterate_succ_apply, q3, Function.iterate_succ_apply, q4,
      Function.iterate_succ_apply, q5, Function.iterate_succ_apply, q6]
    rfl
  have h8 : e1.reg 8 = ans.getD k 0 := by
    simp [e1, hr19, hmemk]
    exact Nat.mod_eq_of_lt hval
  refine ⟨e6, hrun, ?_⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [hr5, hr15, Nat.mod_eq_of_lt (by omega : m - k - 1 < 2 ^ w)]
    omega
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [hr19, hr15, Nat.mod_eq_of_lt (by omega : B + k + 1 < 2 ^ w)]
    omega
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [hr20, hr15, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ w)]
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [hr0]
  · simp only [e6, e5, e4, e3, e2, e1, Function.update_apply]
    simp [hr15]
  · intro a
    have hmem' : e2.mem = Function.update c.mem k (ans.getD k 0) := by
      change Function.update e1.mem (e1.reg 20) (e1.reg 8) =
        Function.update c.mem k (ans.getD k 0)
      rw [show e1.reg 20 = k from hr20, h8]
    rw [show e6.mem = e2.mem from rfl, hmem']
    exact copy_mem_step hmem rfl a

lemma copy_loop_aux (w m B : ℕ) (inp ans : List ℕ)
    (hlen : ans.length = m) (hBw : B + m < 2 ^ w) (hmw : m < 2 ^ w)
    (hansw : ∀ x ∈ ans, x < 2 ^ w) :
    ∀ (n k : ℕ) (c : WRCfg), k + n = m → CopyLoopInv inp ans B m k c →
      ∃ c', (wrStep d1Prog w (fun _ => 0))^[7 * n + 1] c = c' ∧
        CopyMid inp ans B m c' := by
  intro n
  induction n with
  | zero =>
    intro k c hk h
    have hk_eq : k = m := by omega
    have h5 : c.reg 5 = 0 := by rw [h.r5, hk_eq]; omega
    let c1 : WRCfg := { c with pc := 63 }
    have hjz : wrStep d1Prog w (fun _ => 0) c = c1 := by
      rw [step_jz (s := c) (pc := 56) h.pc (d1_56)]
      simp [c1, h5]
    refine ⟨c1, ?_, ?_⟩
    · rw [show 7 * 0 + 1 = 1 by norm_num]
      simpa using hjz
    · exact ⟨rfl, by simpa [hk_eq] using h.r20, h.r0, h.r15,
        by simpa [hk_eq] using h.mem⟩
  | succ n ih =>
    intro k c hk h
    have hklt : k < m := by omega
    have h5ne : c.reg 5 ≠ 0 := by rw [h.r5]; omega
    let c1 : WRCfg := { c with pc := 57 }
    have hjz : wrStep d1Prog w (fun _ => 0) c = c1 := by
      rw [step_jz (s := c) (pc := 56) h.pc (d1_56)]
      simp [c1, h5ne]
    obtain ⟨c2, hrun2, hinv2⟩ :=
      copy_body c1 w m B k inp ans rfl h.r5 h.r19 h.r20 h.r0 h.r15 h.mem hklt hlen hBw hmw hansw
    have hk1 : (k + 1) + n = m := by omega
    obtain ⟨c3, hrun3, hinv3⟩ := ih (k + 1) c2 hk1 hinv2
    refine ⟨c3, ?_, hinv3⟩
    have hA : (wrStep d1Prog w (fun _ => 0))^[1] c = c1 := by simpa using hjz
    have h1 : (wrStep d1Prog w (fun _ => 0))^[7] c = c2 := by
      rw [show 7 = 1 + 6 by norm_num]
      exact iterate_trans hA hrun2
    have h2 : (wrStep d1Prog w (fun _ => 0))^[7 * (n + 1) + 1] c = c3 := by
      rw [show 7 * (n + 1) + 1 = 7 + (7 * n + 1) by ring]
      exact iterate_trans h1 hrun3
    exact h2

lemma copy_finish (c : WRCfg) (w m B : ℕ) (inp ans : List ℕ)
    (h : CopyMid inp ans B m c) (hmw : m < 2 ^ w) :
    ∃ c', (wrStep d1Prog w (fun _ => 0))^[2] c = c' ∧ CopyDone inp ans B m c' := by
  let c1 : WRCfg := { c with pc := 64, reg := Function.update c.reg 0 ((c.reg 20 + c.reg 0) % 2 ^ w) }
  have q1 : wrStep d1Prog w (fun _ => 0) c = c1 :=
    step_add (s := c) (pc := 63) h.pc (d1_63)
  let c2 : WRCfg := { c1 with pc := 65 }
  have q2 : wrStep d1Prog w (fun _ => 0) c1 = c2 :=
    step_halt (s := c1) (pc := 64) rfl (d1_64)
  have hrun : (wrStep d1Prog w (fun _ => 0))^[2] c = c2 := by
    rw [Function.iterate_succ_apply, q1, Function.iterate_succ_apply, q2]
    rfl
  refine ⟨c2, hrun, ?_⟩
  refine ⟨rfl, ?_, ?_⟩
  · simp only [c2, c1, Function.update_apply]
    simp [h.r20, h.r0, Nat.mod_eq_of_lt hmw]
  · intro a
    simpa using h.mem a

lemma wrOutput_of_copyDone {inp ans : List ℕ} {B m : ℕ} {c : WRCfg}
    (h : CopyDone inp ans B m c) (hlen : ans.length = m) :
    wrOutput c = ans := by
  apply wrOutput_eq (l := ans)
  · rw [h.r0, ← hlen]
  · intro i hi
    rw [h.mem i, if_pos (by omega : i < m)]


/-! ## The complete run and the main theorem -/

lemma ans_mem_lt {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) :
    ∀ y ∈ x.pairs.map (fun p => wrInt (x.prod p.1 p.2)), y < 2 ^ w := by
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  have h1 : p.1 < x.N := (x.hP.1 p hp).1
  have h2 : p.2 < x.N := (x.hP.1 p hp).2
  rw [prod_of_D_one x hD p.1 p.2]
  exact prod_lt_two_pow x hD hw h1 h2

lemma d1_run {ε : ℝ} {K : ℕ} (x : ThinInst ε K) (hD : x.D = 1) {w : ℕ}
    (hw : WROK (8 * K + 20) x.enc w) :
    RunsWithin d1Prog w x.enc (34 * x.pairs.length + 33)
      (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))) := by
  have h1w : 1 < 2 ^ w := one_lt_two_pow_of_WROK hw
  have hBlt : x.enc.length < 2 ^ w := (enc_pow_bound x hD hw).1
  have h2B : 2 * x.enc.length < 2 ^ w := two_enc_length_lt x hD hw
  have hB : 3 + 2 * x.N + 2 * x.pairs.length = x.enc.length :=
    (enc_length_of_D_one x hD).symm
  have hBw : 3 + 2 * x.N + 2 * x.pairs.length < 2 ^ w := by rw [hB]; exact hBlt
  have hN : x.N < 2 ^ w := by omega
  have hm : x.pairs.length < 2 ^ w := by omega
  have h2m : 2 * x.pairs.length < 2 ^ w := by omega
  have h3N : 3 + 2 * x.N < 2 ^ w := by omega
  have hN3 : 3 + x.N < 2 ^ w := by omega
  have hNN : x.N + x.N < 2 ^ w := by omega
  have hpow2 : 2 < 2 ^ w := by omega
  have hpow3 : 3 < 2 ^ w := by omega
  have hBm : (3 + 2 * x.N + 2 * x.pairs.length) + x.pairs.length < 2 ^ w := by
    have h2B' : 2 * (3 + 2 * x.N + 2 * x.pairs.length) < 2 ^ w := by
      rw [hB]; exact h2B
    omega
  obtain ⟨c0, hrun0, hinv0⟩ :=
    preamble_run x hD w hN hm hBw h2m h3N hN3 hNN hpow2 h1w hpow3 hB
  obtain ⟨c1, hrun1, hinv1⟩ :=
    pair_loop_aux x hD hw x.pairs.length 0 c0 (by omega) hinv0
  obtain ⟨c2, hrun2, hinv2⟩ :=
    copy_setup c1 w x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) x.enc
      (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))) hinv1 hBw hm
  obtain ⟨c3, hrun3, hinv3⟩ :=
    copy_loop_aux w x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) x.enc
      (x.pairs.map (fun p => wrInt (x.prod p.1 p.2)))
      (by simp [List.length_map]) hBm hm (ans_mem_lt x hD hw)
      x.pairs.length 0 c2 (by omega) hinv2
  obtain ⟨c4, hrun4, hinv4⟩ :=
    copy_finish c3 w x.pairs.length (3 + 2 * x.N + 2 * x.pairs.length) x.enc
      (x.pairs.map (fun p => wrInt (x.prod p.1 p.2))) hinv3 hm
  have hT : (wrStep d1Prog w (fun _ => 0))^[34 * x.pairs.length + 33] (wrInit w x.enc) = c4 := by
    have hA : (wrStep d1Prog w (fun _ => 0))^[23 + (27 * x.pairs.length + 1)]
        (wrInit w x.enc) = c1 := iterate_trans hrun0 hrun1
    have hB' : (wrStep d1Prog w (fun _ => 0))^[23 + (27 * x.pairs.length + 1) + 6]
        (wrInit w x.enc) = c2 := iterate_trans hA hrun2
    have hC : (wrStep d1Prog w (fun _ => 0))^[23 + (27 * x.pairs.length + 1) + 6 + (7 * x.pairs.length + 1)]
        (wrInit w x.enc) = c3 := iterate_trans hB' hrun3
    have hD' : (wrStep d1Prog w (fun _ => 0))^[23 + (27 * x.pairs.length + 1) + 6 + (7 * x.pairs.length + 1) + 2]
        (wrInit w x.enc) = c4 := iterate_trans hC hrun4
    rw [show 34 * x.pairs.length + 33
        = 23 + (27 * x.pairs.length + 1) + 6 + (7 * x.pairs.length + 1) + 2 by ring]
    exact hD'
  refine ⟨?_, ?_⟩
  · unfold WRHalted
    rw [hT, hinv4.pc]
    norm_num [d1Prog]
  · rw [hT]
    exact wrOutput_of_copyDone hinv4 (by simp [List.length_map])


lemma getElem?_some_lt {prog : List WRInstr} {i : ℕ} {ins : WRInstr}
    (h : prog[i]? = some ins) : i < prog.length := by
  by_contra hge
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

lemma wf_d1Prog : WFProg d1Prog := by
  constructor
  · intro i ins t hi ht
    have hi' := getElem?_some_lt hi
    have hi65 : i < 65 := by simpa [d1Prog] using hi'
    interval_cases i <;>
      (simp only [d1Prog, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi
       have hins := (Option.some.inj hi).symm
       subst ins
       simp [wrJumpTarget, d1Prog] at ht ⊢
       try omega)
  · simp [d1Prog]

lemma offlineCost_D1_lower (c y : ℝ) (N m : ℕ) (hc : 1 < c) (hf : f y < 0) (hb : b c y < 0) :
    216 * Real.exp (-(2 * gExp c y)) * (N : ℝ) ^ 2 ≤ offlineCost c y N 1 m := by
  have hpad : padLevel 1 = 1 := by simp [padLevel]
  have hL : 2 ≤ levelCount c 1 := by
    simp only [levelCount, hpad, Nat.cast_one, mul_one]
    have h2 : 1 < ⌈c⌉₊ := Nat.lt_ceil.mpr (by simpa using hc)
    omega
  have hleaf : 216 * Real.exp (-(2 * gExp c y)) * (N : ℝ) ^ 2 ≤ leafOps c y N 1 := by
    unfold leafOps
    rw [hpad]
    norm_num
    have hL2 : (2 : ℝ) ≤ (levelCount c 1 : ℝ) := by exact_mod_cast hL
    have hbase : (216 : ℝ) ≤ 6 * (levelCount c 1 : ℝ) ^ 2 * ((levelCount c 1 : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg ((levelCount c 1 : ℝ) - 2), sq_nonneg ((levelCount c 1 : ℝ) + 1 - 3)]
    have hN : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
    have he : 0 < Real.exp (-(2 * gExp c y)) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right hbase (mul_nonneg hN he.le), he]
  have henc : 0 ≤ encodingOps c N 1 := by
    unfold encodingOps
    positivity
  have hset : 0 ≤ setupOps c N 1 m := by
    unfold setupOps
    positivity
  calc 216 * Real.exp (-(2 * gExp c y)) * (N : ℝ) ^ 2 ≤ leafOps c y N 1 := hleaf
    _ ≤ offlineCost c y N 1 m := by
      unfold offlineCost
      linarith

lemma d1_budget (c y : ℝ) (N m : ℕ) (hc : 1 < c) (hf : f y < 0) (hb : b c y < 0)
    (hm : (m : ℝ) ≤ (N : ℝ) ^ 2) :
    34 * m + 33 ≤ wrBudget (1000 * Real.exp (2 * gExp c y) + 1000)
      (offlineCost c y N 1 m) := by
  unfold wrBudget
  have hT := offlineCost_D1_lower c y N m hc hf hb
  have hExp : Real.exp (2 * gExp c y) * Real.exp (-(2 * gExp c y)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  have hnonneg : (0 : ℝ) ≤ offlineCost c y N 1 m := by
    have h216 : (0:ℝ) ≤ 216 * Real.exp (-(2 * gExp c y)) * (N:ℝ)^2 := by positivity
    linarith
  have hCT : (216000 : ℝ) * (N : ℝ) ^ 2 ≤
      (1000 * Real.exp (2 * gExp c y) + 1000) * offlineCost c y N 1 m := by
    have hpos : (0 : ℝ) ≤ 1000 * Real.exp (2 * gExp c y) := by positivity
    have h := mul_le_mul_of_nonneg_left hT hpos
    have heq : 1000 * Real.exp (2 * gExp c y) *
        (216 * Real.exp (-(2 * gExp c y)) * (N : ℝ) ^ 2) = 216000 * (N : ℝ) ^ 2 := by
      rw [show 1000 * Real.exp (2 * gExp c y) *
          (216 * Real.exp (-(2 * gExp c y)) * (N : ℝ) ^ 2)
          = 216000 * (Real.exp (2 * gExp c y) * Real.exp (-(2 * gExp c y))) * (N : ℝ) ^ 2 by ring]
      rw [hExp]
      ring
    rw [heq] at h
    have h2 : 1000 * Real.exp (2 * gExp c y) * offlineCost c y N 1 m
        ≤ (1000 * Real.exp (2 * gExp c y) + 1000) * offlineCost c y N 1 m := by
      nlinarith [hnonneg]
    linarith
  have hC1000 : (1000 : ℝ) ≤ 1000 * Real.exp (2 * gExp c y) + 1000 := by
    have : 0 < Real.exp (2 * gExp c y) := Real.exp_pos _
    nlinarith
  rw [Nat.le_floor_iff (by nlinarith)]
  push_cast
  nlinarith [hm, hCT, hC1000, sq_nonneg (N : ℝ)]

end
end OpenProblems.QEDM032

open OpenProblems.QEDM032

/-- QED-M032: the `D = 1` case of the offline thin-product algorithm. -/
theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : ThinInst ε K), x.D = 1 → ∀ (w : ℕ),
        WROK A.wc (x.enc) w →
        ∃ out : List ℕ,
          RunsWithin A.prog w (x.enc) (wrBudget C (offlineCost c y x.N x.D x.pairs.length)) out ∧
          (ThinProd ε K).Correct x out := by
  intro K
  refine ⟨⟨d1Prog, 8 * K + 20⟩, 1000 * Real.exp (2 * gExp c y) + 1000,
    by positivity, wf_d1Prog, ?_⟩
  intro x hD w hw
  refine ⟨x.pairs.map (fun p => wrInt (x.prod p.1 p.2)), ?_, ?_⟩
  · apply RunsWithin.mono (d1_run x hD hw)
    have hm : (x.pairs.length : ℝ) ≤ (x.N : ℝ) ^ 2 := by
      have h := pairs_length_le x hD
      exact_mod_cast h
    simpa [hD] using d1_budget c y x.N x.pairs.length hc hf hb hm
  · rfl
