-- Prove2me | Definitions.hex_d8.hex_c4.Def_CountingLinExt33_RAMReloc
-- name    : CountingLinExt33_RAMReloc
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T13:58:37.156884+00:00
-- url     : https://prove2.me/theorems/d8c4b372-c7c4-5363-9f5f-7c7a5d916415
-- title:
--   Even/odd memory-bank RAM program relocator
-- statement:
--   Defines the memory-bank relocation compiler `RAMReloc.relocProgOff` mapping virtual address $r$ to physical address $2r + \mathrm{off}$ (for $\mathrm{off} \in \{20, 21\}$) and proves step-by-step simulation (`relocProgOff_sim`) preserving the complementary memory bank.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n (RAM formalization infrastructure)

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib

set_option autoImplicit false

/-!
# RAM Program Relocator (`RAMReloc`)

Relocates any fixed `prog : List Instr` to execute at `codeBase` inside an enclosing
program `P`, operating exclusively on banked addresses `2 * r + off` (for `r : ℕ`, where
`off ∈ {20, 21}`) and scratch register `4`, using `m 0 = 0` (`rZ`) and `m 2 = off` (`rBase`),
while preserving every address of opposite parity and every address `< off` other than `4`.

The default aliases (`phys`, `relocProg`, `BankMatch`, `Preserved`, `relocProg_sim`) fix
`off = 20` (even bank).

Every simulated step incurs logarithmic cost at most a constant factor (depending only
on `codeBase` and `prog.length`) times the original `stepCost`.
-/

namespace RAMReloc

open MinrankTW RAMLib

/-- Scratch register holding `0`. -/
abbrev rZ : ℕ := 0
/-- Scratch register holding `off` (default `20`). -/
abbrev rBase : ℕ := 2
/-- Scratch register for indirect address computation. -/
abbrev rTmp : ℕ := 4
/-- Default bank offset: virtual register `r` is mapped to physical register `2 * r + 20`. -/
abbrev bankOff : ℕ := 20

@[inline] def physOff (off r : ℕ) : ℕ := 2 * r + off

@[inline] abbrev phys (r : ℕ) : ℕ := physOff bankOff r

/-- A 1-instruction no-op (`[0] := [0] + [0]`, preserving `m 0 = 0`). -/
def nopInstr : Instr := .add rZ rZ rZ

/-- Translate one instruction of `prog` into a 4-instruction block using bank offset `off`. -/
def relocInstrOff (off codeBase progLen : ℕ) : Instr → List Instr
  | .const i v => [.const (physOff off i) v, nopInstr, nopInstr, nopInstr]
  | .add i j k => [.add (physOff off i) (physOff off j) (physOff off k), nopInstr, nopInstr, nopInstr]
  | .sub i j k => [.sub (physOff off i) (physOff off j) (physOff off k), nopInstr, nopInstr, nopInstr]
  | .half i j  => [.half (physOff off i) (physOff off j), nopInstr, nopInstr, nopInstr]
  | .load i j  => [.add rTmp (physOff off j) (physOff off j), .add rTmp rTmp rBase, .load (physOff off i) rTmp, nopInstr]
  | .store i j => [.add rTmp (physOff off i) (physOff off i), .add rTmp rTmp rBase, .store rTmp (physOff off j), nopInstr]
  | .jz i l    =>
      let tgt := if l < progLen then codeBase + 4 * l else codeBase + 4 * progLen
      [.jz (physOff off i) tgt, nopInstr, nopInstr, nopInstr]
  | .halt      => [.jz rZ (codeBase + 4 * progLen), nopInstr, nopInstr, nopInstr]

abbrev relocInstr (codeBase progLen : ℕ) : Instr → List Instr :=
  relocInstrOff bankOff codeBase progLen

lemma relocInstrOff_length (off codeBase progLen : ℕ) (ins : Instr) :
    (relocInstrOff off codeBase progLen ins).length = 4 := by
  cases ins <;> rfl

lemma relocInstr_length (codeBase progLen : ℕ) (ins : Instr) :
    (relocInstr codeBase progLen ins).length = 4 :=
  relocInstrOff_length bankOff codeBase progLen ins

/-- Translate an entire program `prog` to start at `codeBase` using bank offset `off`. -/
def relocProgOff (off codeBase : ℕ) (prog : List Instr) : List Instr :=
  prog.flatMap (relocInstrOff off codeBase prog.length)

abbrev relocProg (codeBase : ℕ) (prog : List Instr) : List Instr :=
  relocProgOff bankOff codeBase prog

lemma relocProgOff_length (off codeBase : ℕ) (prog : List Instr) :
    (relocProgOff off codeBase prog).length = 4 * prog.length := by
  unfold relocProgOff
  rw [List.length_flatMap]
  have hmap : prog.map (fun ins => (relocInstrOff off codeBase prog.length ins).length) =
      List.replicate prog.length 4 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [relocInstrOff_length]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

lemma relocProg_length (codeBase : ℕ) (prog : List Instr) :
    (relocProg codeBase prog).length = 4 * prog.length :=
  relocProgOff_length bankOff codeBase prog

/-- `P` contains `relocProgOff off codeBase prog` starting at `codeBase`. -/
def ContainsRelocOff (off : ℕ) (P : List Instr) (codeBase : ℕ) (prog : List Instr) : Prop :=
  ∀ k < (relocProgOff off codeBase prog).length, P[codeBase + k]? = (relocProgOff off codeBase prog)[k]?

abbrev ContainsReloc (P : List Instr) (codeBase : ℕ) (prog : List Instr) : Prop :=
  ContainsRelocOff bankOff P codeBase prog

lemma flatMap_getElem_of_const_len {α β : Type*} (f : α → List β) (c : ℕ)
    (hlen : ∀ a, (f a).length = c) (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < c) :
    (l.flatMap f)[c * i + j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hlen]; exact hj)]
    | succ i' =>
      have hi' : i' < tl.length := by simpa using hi
      have hmul : c * (i' + 1) = c * i' + c := by ring
      have hge : (f a).length ≤ c * (i' + 1) + j := by rw [hlen]; omega
      rw [List.getElem?_append_right hge, hlen]
      have hsub : c * (i' + 1) + j - c = c * i' + j := by omega
      rw [hsub]
      simpa using ih i' hi'

lemma containsRelocOff_getElem {off : ℕ} {P : List Instr} {codeBase : ℕ} {prog : List Instr}
    (hc : ContainsRelocOff off P codeBase prog) {pc j : ℕ} (hpc : pc < prog.length) (hj : j < 4) :
    P[codeBase + 4 * pc + j]? = (relocInstrOff off codeBase prog.length prog[pc])[j]? := by
  have hk : 4 * pc + j < (relocProgOff off codeBase prog).length := by
    rw [relocProgOff_length]; omega
  have h1 := hc (4 * pc + j) hk
  rw [← Nat.add_assoc] at h1
  rw [h1]
  exact flatMap_getElem_of_const_len (relocInstrOff off codeBase prog.length) 4
    (relocInstrOff_length off codeBase prog.length) prog pc j hpc hj

/-- Memory correspondence: physical bank `2 * r + off` matches virtual memory `m0`,
    and scratch registers `0, 2` hold `0, off`. -/
def BankMatchOff (off : ℕ) (m0 m : ℕ → ℕ) : Prop :=
  m rZ = 0 ∧ m rBase = off ∧ ∀ r, m (physOff off r) = m0 r

abbrev BankMatch (m0 m : ℕ → ℕ) : Prop :=
  BankMatchOff bankOff m0 m

/-- Addresses preserved by the relocated program with offset `off`:
    all addresses of opposite parity to `off`, and all addresses `< off` except `rTmp = 4`. -/
def PreservedOff (off : ℕ) (a : ℕ) : Prop :=
  a ≠ rTmp ∧ (a < off ∨ a % 2 ≠ off % 2)

abbrev Preserved (a : ℕ) : Prop :=
  PreservedOff bankOff a

lemma physOff_ne_rZ {off : ℕ} (hoff : 20 ≤ off) (r : ℕ) : physOff off r ≠ rZ := by
  unfold physOff rZ; omega
lemma physOff_ne_rBase {off : ℕ} (hoff : 20 ≤ off) (r : ℕ) : physOff off r ≠ rBase := by
  unfold physOff rBase; omega
lemma physOff_ne_rTmp {off : ℕ} (hoff : 20 ≤ off) (r : ℕ) : physOff off r ≠ rTmp := by
  unfold physOff rTmp; omega
lemma physOff_not_preserved (off r : ℕ) : ¬ PreservedOff off (physOff off r) := by
  unfold PreservedOff physOff; omega
lemma physOff_inj {off r₁ r₂ : ℕ} (h : physOff off r₁ = physOff off r₂) : r₁ = r₂ := by
  unfold physOff at h; omega

lemma logLen_physOff_le {off : ℕ} (hoff : off ≤ 21) (r : ℕ) :
    logLen (physOff off r) ≤ logLen r + 5 := by
  unfold physOff logLen
  have hlt : r < 2 ^ Nat.size r := Nat.lt_size_self r
  have h1 : 1 ≤ 2 ^ Nat.size r := Nat.one_le_two_pow
  have hsz : Nat.size (2 * r + off) ≤ Nat.size r + 5 := by
    rw [Nat.size_le]
    have hpow : 2 ^ (Nat.size r + 5) = 32 * 2 ^ Nat.size r := by ring
    omega
  omega

lemma logLen_20 : logLen 20 = 6 := by decide
lemma logLen_21 : logLen 21 = 6 := by decide
lemma logLen_off_le {off : ℕ} (hoff : off ≤ 21) : logLen off ≤ 6 := by
  calc logLen off ≤ logLen 21 := logLen_mono hoff
    _ = 6 := logLen_21
lemma logLen_4 : logLen 4 = 4 := by decide
lemma logLen_2 : logLen 2 = 3 := by decide
lemma logLen_0 : logLen 0 = 1 := by decide

lemma stepCost_pos (P : List Instr) (c : Config) : 1 ≤ stepCost P c := by
  unfold stepCost
  cases P[c.pc]? with
  | none => exact le_rfl
  | some ins => cases ins <;> simp only [Nat.add_assoc] <;> omega

lemma exec_nopInstr {P : List Instr} {pc : ℕ} {m : ℕ → ℕ}
    (hins : P[pc]? = some nopInstr) (hm0 : m rZ = 0) :
    step P ⟨pc, m⟩ = ⟨pc + 1, m⟩ ∧ stepCost P ⟨pc, m⟩ = 7 := by
  unfold step stepCost nopInstr at *
  rw [hins]
  refine ⟨?_, ?_⟩
  · simp only [Config.mk.injEq, true_and]
    funext a
    by_cases ha : a = rZ
    · subst ha; simp [hm0]
    · simp [ha]
  · simp [hm0, logLen_0]

lemma exec_nops3 {P : List Instr} {pc : ℕ} {m : ℕ → ℕ}
    (h1 : P[pc]? = some nopInstr) (h2 : P[pc + 1]? = some nopInstr) (h3 : P[pc + 2]? = some nopInstr)
    (hm0 : m rZ = 0) :
    run P ⟨pc, m⟩ 3 = ⟨pc + 3, m⟩ ∧ runCost P ⟨pc, m⟩ 3 = 21 := by
  have s1 := exec_nopInstr h1 hm0
  have s2 := exec_nopInstr h2 hm0
  have h3' : P[pc + 1 + 1]? = some nopInstr := by simpa [Nat.add_assoc] using h3
  have s3 := exec_nopInstr h3' hm0
  refine ⟨?_, ?_⟩
  · rw [run, s1.1, run, s2.1, run, s3.1, run]
  · rw [runCost, s1.1, s1.2, runCost, s2.1, s2.2, runCost, s3.1, s3.2, runCost]

lemma bankMatchOff_update_phys {off : ℕ} (hoff : 20 ≤ off) {m0 m : ℕ → ℕ}
    (hm : BankMatchOff off m0 m) (i v : ℕ) :
    BankMatchOff off (Function.update m0 i v) (Function.update m (physOff off i) v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (physOff_ne_rZ hoff i).symm]; exact hm.1
  · rw [Function.update_of_ne (physOff_ne_rBase hoff i).symm]; exact hm.2.1
  · intro r
    by_cases h : r = i
    · subst h; simp
    · have hne : physOff off r ≠ physOff off i := fun heq => h (physOff_inj heq)
      simp [h, hne, hm.2.2 r]

lemma bankMatchOff_update_rTmp {off : ℕ} (hoff : 20 ≤ off) {m0 m : ℕ → ℕ}
    (hm : BankMatchOff off m0 m) (v : ℕ) :
    BankMatchOff off m0 (Function.update m rTmp v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide)]; exact hm.1
  · rw [Function.update_of_ne (by decide)]; exact hm.2.1
  · intro r
    rw [Function.update_of_ne (physOff_ne_rTmp hoff r)]; exact hm.2.2 r

/-- Cost multiplier constant for `relocProgOff off codeBase prog`. -/
def costFactor (codeBase progLen : ℕ) : ℕ :=
  100 + 2 * logLen (codeBase + 4 * progLen)

/-- Single-step simulation lemma for one non-halted instruction of `prog`. -/
lemma relocProgOff_step {off : ℕ} (hoff1 : 20 ≤ off) (hoff2 : off ≤ 21)
    {P : List Instr} {codeBase : ℕ} {prog : List Instr}
    (hc : ContainsRelocOff off P codeBase prog) {c : Config} {m : ℕ → ℕ}
    (hpc : c.pc < prog.length) (hnh : prog[c.pc] ≠ .halt)
    (hm : BankMatchOff off c.mem m) :
    let c' := step prog c
    let targetPC := if c'.pc < prog.length then codeBase + 4 * c'.pc else codeBase + 4 * prog.length
    ∃ k m',
      run P ⟨codeBase + 4 * c.pc, m⟩ k = ⟨targetPC, m'⟩ ∧
      BankMatchOff off c'.mem m' ∧
      (∀ a, PreservedOff off a → m' a = m a) ∧
      runCost P ⟨codeBase + 4 * c.pc, m⟩ k ≤ costFactor codeBase prog.length * stepCost prog c := by
  intro c' targetPC
  have hget : prog[c.pc]? = some prog[c.pc] := List.getElem?_eq_getElem hpc
  have hcf60 : 100 ≤ costFactor codeBase prog.length := by unfold costFactor; omega
  have h0 := containsRelocOff_getElem hc hpc (j := 0) (by omega)
  have h1 := containsRelocOff_getElem hc hpc (j := 1) (by omega)
  have h2 := containsRelocOff_getElem hc hpc (j := 2) (by omega)
  have h3 := containsRelocOff_getElem hc hpc (j := 3) (by omega)
  simp only [Nat.add_zero] at h0
  simp only [c', targetPC, step, stepCost, hget]
  cases hins : prog[c.pc] with
  | halt => exact absurd hins hnh
  | const i v =>
    rw [hins] at h0 h1 h2 h3
    simp only [relocInstrOff, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
    have htgt : (if c.pc + 1 < prog.length then codeBase + 4 * (c.pc + 1) else codeBase + 4 * prog.length) =
        codeBase + 4 * (c.pc + 1) := by split_ifs with h <;> omega
    let m₁ := Function.update m (physOff off i) v
    have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨codeBase + 4 * c.pc + 1, m₁⟩ := by
      simp only [step, h0, m₁]
    have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ = 1 + logLen (physOff off i) + logLen v := by
      simp only [stepCost, h0]
    have hm1 : BankMatchOff off (Function.update c.mem i v) m₁ := bankMatchOff_update_phys hoff1 hm i v
    have hn3 := exec_nops3 (P := P) (pc := codeBase + 4 * c.pc + 1) (m := m₁)
      h1 (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h3) hm1.1
    refine ⟨4, m₁, ?_, hm1, ?_, ?_⟩
    · rw [run, hs0, hn3.1, htgt]; simp only [Config.mk.injEq, and_true]; omega
    · intro a ha; exact Function.update_of_ne (fun heq => by subst heq; exact physOff_not_preserved off i ha) ..
    · rw [runCost, hs0, hsc0, hn3.2]; dsimp only
      have hli := logLen_physOff_le hoff2 i
      have hmul := Nat.mul_le_mul_right (1 + logLen i + logLen v) hcf60
      omega
  | add i j k =>
    rw [hins] at h0 h1 h2 h3
    simp only [relocInstrOff, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
    have htgt : (if c.pc + 1 < prog.length then codeBase + 4 * (c.pc + 1) else codeBase + 4 * prog.length) =
        codeBase + 4 * (c.pc + 1) := by split_ifs with h <;> omega
    let m₁ := Function.update m (physOff off i) (c.mem j + c.mem k)
    have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨codeBase + 4 * c.pc + 1, m₁⟩ := by
      simp only [step, h0, hm.2.2 j, hm.2.2 k, m₁]
    have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ =
        1 + logLen (physOff off i) + logLen (physOff off j) + logLen (physOff off k) +
          logLen (c.mem j) + logLen (c.mem k) + logLen (c.mem j + c.mem k) := by
      simp only [stepCost, h0, hm.2.2 j, hm.2.2 k]
    have hm1 : BankMatchOff off (Function.update c.mem i (c.mem j + c.mem k)) m₁ := bankMatchOff_update_phys hoff1 hm i _
    have hn3 := exec_nops3 (P := P) (pc := codeBase + 4 * c.pc + 1) (m := m₁)
      h1 (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h3) hm1.1
    refine ⟨4, m₁, ?_, hm1, ?_, ?_⟩
    · rw [run, hs0, hn3.1, htgt]; simp only [Config.mk.injEq, and_true]; omega
    · intro a ha; exact Function.update_of_ne (fun heq => by subst heq; exact physOff_not_preserved off i ha) ..
    · rw [runCost, hs0, hsc0, hn3.2]; dsimp only
      have hli := logLen_physOff_le hoff2 i; have hlj := logLen_physOff_le hoff2 j; have hlk := logLen_physOff_le hoff2 k
      have hmul := Nat.mul_le_mul_right (1 + logLen i + logLen j + logLen k +
        logLen (c.mem j) + logLen (c.mem k) + logLen (c.mem j + c.mem k)) hcf60
      omega
  | sub i j k =>
    rw [hins] at h0 h1 h2 h3
    simp only [relocInstrOff, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
    have htgt : (if c.pc + 1 < prog.length then codeBase + 4 * (c.pc + 1) else codeBase + 4 * prog.length) =
        codeBase + 4 * (c.pc + 1) := by split_ifs with h <;> omega
    let m₁ := Function.update m (physOff off i) (c.mem j - c.mem k)
    have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨codeBase + 4 * c.pc + 1, m₁⟩ := by
      simp only [step, h0, hm.2.2 j, hm.2.2 k, m₁]
    have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ =
        1 + logLen (physOff off i) + logLen (physOff off j) + logLen (physOff off k) +
          logLen (c.mem j) + logLen (c.mem k) + logLen (c.mem j - c.mem k) := by
      simp only [stepCost, h0, hm.2.2 j, hm.2.2 k]
    have hm1 : BankMatchOff off (Function.update c.mem i (c.mem j - c.mem k)) m₁ := bankMatchOff_update_phys hoff1 hm i _
    have hn3 := exec_nops3 (P := P) (pc := codeBase + 4 * c.pc + 1) (m := m₁)
      h1 (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h3) hm1.1
    refine ⟨4, m₁, ?_, hm1, ?_, ?_⟩
    · rw [run, hs0, hn3.1, htgt]; simp only [Config.mk.injEq, and_true]; omega
    · intro a ha; exact Function.update_of_ne (fun heq => by subst heq; exact physOff_not_preserved off i ha) ..
    · rw [runCost, hs0, hsc0, hn3.2]; dsimp only
      have hli := logLen_physOff_le hoff2 i; have hlj := logLen_physOff_le hoff2 j; have hlk := logLen_physOff_le hoff2 k
      have hmul := Nat.mul_le_mul_right (1 + logLen i + logLen j + logLen k +
        logLen (c.mem j) + logLen (c.mem k) + logLen (c.mem j - c.mem k)) hcf60
      omega
  | half i j =>
    rw [hins] at h0 h1 h2 h3
    simp only [relocInstrOff, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
    have htgt : (if c.pc + 1 < prog.length then codeBase + 4 * (c.pc + 1) else codeBase + 4 * prog.length) =
        codeBase + 4 * (c.pc + 1) := by split_ifs with h <;> omega
    let m₁ := Function.update m (physOff off i) (c.mem j / 2)
    have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨codeBase + 4 * c.pc + 1, m₁⟩ := by
      simp only [step, h0, hm.2.2 j, m₁]
    have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ =
        1 + logLen (physOff off i) + logLen (physOff off j) + logLen (c.mem j) + logLen (c.mem j / 2) := by
      simp only [stepCost, h0, hm.2.2 j]
    have hm1 : BankMatchOff off (Function.update c.mem i (c.mem j / 2)) m₁ := bankMatchOff_update_phys hoff1 hm i _
    have hn3 := exec_nops3 (P := P) (pc := codeBase + 4 * c.pc + 1) (m := m₁)
      h1 (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h3) hm1.1
    refine ⟨4, m₁, ?_, hm1, ?_, ?_⟩
    · rw [run, hs0, hn3.1, htgt]; simp only [Config.mk.injEq, and_true]; omega
    · intro a ha; exact Function.update_of_ne (fun heq => by subst heq; exact physOff_not_preserved off i ha) ..
    · rw [runCost, hs0, hsc0, hn3.2]; dsimp only
      have hli := logLen_physOff_le hoff2 i; have hlj := logLen_physOff_le hoff2 j
      have hmul := Nat.mul_le_mul_right (1 + logLen i + logLen j + logLen (c.mem j) + logLen (c.mem j / 2)) hcf60
      omega
  | load i j =>
    rw [hins] at h0 h1 h2 h3
    simp only [relocInstrOff, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
    have htgt : (if c.pc + 1 < prog.length then codeBase + 4 * (c.pc + 1) else codeBase + 4 * prog.length) =
        codeBase + 4 * (c.pc + 1) := by split_ifs with h <;> omega
    let v := c.mem j
    let m₁ := Function.update m rTmp (v + v)
    have hm1 : BankMatchOff off c.mem m₁ := bankMatchOff_update_rTmp hoff1 hm _
    have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨codeBase + 4 * c.pc + 1, m₁⟩ := by
      simp only [step, h0, hm.2.2 j, m₁, v]
    have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ =
        1 + logLen rTmp + logLen (physOff off j) + logLen (physOff off j) + logLen v + logLen v + logLen (v + v) := by
      simp only [stepCost, h0, hm.2.2 j, v]
    have hvv : v + v + off = physOff off v := by unfold physOff; omega
    let m₂ := Function.update m₁ rTmp (physOff off v)
    have hm2 : BankMatchOff off c.mem m₂ := bankMatchOff_update_rTmp hoff1 hm1 _
    have hs1 : step P ⟨codeBase + 4 * c.pc + 1, m₁⟩ = ⟨codeBase + 4 * c.pc + 2, m₂⟩ := by
      simp only [step, h1, m₁, m₂, hm1.2.1, hvv, Function.update_self, Function.update_of_ne (by decide : rBase ≠ rTmp)]
    have hsc1 : stepCost P ⟨codeBase + 4 * c.pc + 1, m₁⟩ =
        1 + logLen rTmp + logLen rTmp + logLen rBase + logLen (v + v) + logLen off + logLen (physOff off v) := by
      simp only [stepCost, h1, m₁, hm1.2.1, hvv, Function.update_self, Function.update_of_ne (by decide : rBase ≠ rTmp)]
    let m₃ := Function.update m₂ (physOff off i) (c.mem v)
    have hm3 : BankMatchOff off (Function.update c.mem i (c.mem v)) m₃ := bankMatchOff_update_phys hoff1 hm2 i (c.mem v)
    have hs2 : step P ⟨codeBase + 4 * c.pc + 2, m₂⟩ = ⟨codeBase + 4 * c.pc + 3, m₃⟩ := by
      have hm2_t : m₂ rTmp = physOff off v := by simp [m₂]
      simp only [step, h2, hm2_t, hm2.2.2 v, m₃]
    have hsc2 : stepCost P ⟨codeBase + 4 * c.pc + 2, m₂⟩ =
        1 + logLen (physOff off i) + logLen rTmp + logLen (physOff off v) + logLen (c.mem v) := by
      have hm2_t : m₂ rTmp = physOff off v := by simp [m₂]
      simp only [stepCost, h2, hm2_t, hm2.2.2 v]
    have hn1 := exec_nopInstr (P := P) (pc := codeBase + 4 * c.pc + 3) (m := m₃) h3 hm3.1
    refine ⟨4, m₃, ?_, hm3, ?_, ?_⟩
    · simp only [run, hs0, hs1, hs2, hn1.1, htgt, Config.mk.injEq, and_true]; omega
    · intro a ha
      have hne1 : a ≠ physOff off i := fun heq => by subst heq; exact physOff_not_preserved off i ha
      have hne2 : a ≠ rTmp := ha.1
      simp [m₃, m₂, m₁, hne1, hne2]
    · have hc_eq : runCost P ⟨codeBase + 4 * c.pc, m⟩ 4 =
          stepCost P ⟨codeBase + 4 * c.pc, m⟩ + stepCost P ⟨codeBase + 4 * c.pc + 1, m₁⟩ +
          stepCost P ⟨codeBase + 4 * c.pc + 2, m₂⟩ + stepCost P ⟨codeBase + 4 * c.pc + 3, m₃⟩ := by
        rw [runCost, hs0, runCost, hs1, runCost, hs2, runCost, hn1.1, runCost]; omega
      rw [hc_eq, hsc0, hsc1, hsc2, hn1.2]; dsimp only
      have hli := logLen_physOff_le hoff2 i; have hlj := logLen_physOff_le hoff2 j; have hlv := logLen_physOff_le hoff2 v
      have h2v : logLen (v + v) ≤ logLen v + 1 := by
        have := logLen_add_le v v; simpa using this
      have hr4 : logLen rTmp = 4 := logLen_4
      have hr2 : logLen rBase = 3 := logLen_2
      have h20 : logLen off ≤ 6 := logLen_off_le hoff2
      have hmul := Nat.mul_le_mul_right (1 + logLen i + logLen j + logLen v + logLen (c.mem v)) hcf60
      change _ ≤ costFactor codeBase prog.length * (1 + logLen i + logLen j + logLen v + logLen (c.mem v))
      omega
  | store i j =>
    rw [hins] at h0 h1 h2 h3
    simp only [relocInstrOff, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
    have htgt : (if c.pc + 1 < prog.length then codeBase + 4 * (c.pc + 1) else codeBase + 4 * prog.length) =
        codeBase + 4 * (c.pc + 1) := by split_ifs with h <;> omega
    let idx := c.mem i
    let val := c.mem j
    let m₁ := Function.update m rTmp (idx + idx)
    have hm1 : BankMatchOff off c.mem m₁ := bankMatchOff_update_rTmp hoff1 hm _
    have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨codeBase + 4 * c.pc + 1, m₁⟩ := by
      simp only [step, h0, hm.2.2 i, m₁, idx]
    have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ =
        1 + logLen rTmp + logLen (physOff off i) + logLen (physOff off i) + logLen idx + logLen idx + logLen (idx + idx) := by
      simp only [stepCost, h0, hm.2.2 i, idx]
    have hii : idx + idx + off = physOff off idx := by unfold physOff; omega
    let m₂ := Function.update m₁ rTmp (physOff off idx)
    have hm2 : BankMatchOff off c.mem m₂ := bankMatchOff_update_rTmp hoff1 hm1 _
    have hs1 : step P ⟨codeBase + 4 * c.pc + 1, m₁⟩ = ⟨codeBase + 4 * c.pc + 2, m₂⟩ := by
      simp only [step, h1, m₁, m₂, hm1.2.1, hii, Function.update_self, Function.update_of_ne (by decide : rBase ≠ rTmp)]
    have hsc1 : stepCost P ⟨codeBase + 4 * c.pc + 1, m₁⟩ =
        1 + logLen rTmp + logLen rTmp + logLen rBase + logLen (idx + idx) + logLen off + logLen (physOff off idx) := by
      simp only [stepCost, h1, m₁, hm1.2.1, hii, Function.update_self, Function.update_of_ne (by decide : rBase ≠ rTmp)]
    let m₃ := Function.update m₂ (physOff off idx) val
    have hm3 : BankMatchOff off (Function.update c.mem idx val) m₃ := bankMatchOff_update_phys hoff1 hm2 idx val
    have hs2 : step P ⟨codeBase + 4 * c.pc + 2, m₂⟩ = ⟨codeBase + 4 * c.pc + 3, m₃⟩ := by
      have hm2_t : m₂ rTmp = physOff off idx := by simp [m₂]
      simp only [step, h2, hm2_t, hm2.2.2 j, m₃, val]
    have hsc2 : stepCost P ⟨codeBase + 4 * c.pc + 2, m₂⟩ =
        1 + logLen rTmp + logLen (physOff off j) + logLen (physOff off idx) + logLen val := by
      have hm2_t : m₂ rTmp = physOff off idx := by simp [m₂]
      simp only [stepCost, h2, hm2_t, hm2.2.2 j, val]
    have hn1 := exec_nopInstr (P := P) (pc := codeBase + 4 * c.pc + 3) (m := m₃) h3 hm3.1
    refine ⟨4, m₃, ?_, hm3, ?_, ?_⟩
    · simp only [run, hs0, hs1, hs2, hn1.1, htgt, Config.mk.injEq, and_true]; omega
    · intro a ha
      have hne1 : a ≠ physOff off idx := fun heq => by subst heq; exact physOff_not_preserved off idx ha
      have hne2 : a ≠ rTmp := ha.1
      simp [m₃, m₂, m₁, hne1, hne2]
    · have hc_eq : runCost P ⟨codeBase + 4 * c.pc, m⟩ 4 =
          stepCost P ⟨codeBase + 4 * c.pc, m⟩ + stepCost P ⟨codeBase + 4 * c.pc + 1, m₁⟩ +
          stepCost P ⟨codeBase + 4 * c.pc + 2, m₂⟩ + stepCost P ⟨codeBase + 4 * c.pc + 3, m₃⟩ := by
        rw [runCost, hs0, runCost, hs1, runCost, hs2, runCost, hn1.1, runCost]; omega
      rw [hc_eq, hsc0, hsc1, hsc2, hn1.2]; dsimp only
      have hli := logLen_physOff_le hoff2 i; have hlj := logLen_physOff_le hoff2 j; have hlidx := logLen_physOff_le hoff2 idx
      have h2i : logLen (idx + idx) ≤ logLen idx + 1 := by
        have := logLen_add_le idx idx; simpa using this
      have hr4 : logLen rTmp = 4 := logLen_4
      have hr2 : logLen rBase = 3 := logLen_2
      have h20 : logLen off ≤ 6 := logLen_off_le hoff2
      have hmul := Nat.mul_le_mul_right (1 + logLen i + logLen j + logLen idx + logLen val) hcf60
      change _ ≤ costFactor codeBase prog.length * (1 + logLen i + logLen j + logLen idx + logLen val)
      omega
  | jz i l =>
    rw [hins] at h0 h1 h2 h3
    simp only [relocInstrOff, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
    let tgt := if l < prog.length then codeBase + 4 * l else codeBase + 4 * prog.length
    have hltgt : logLen tgt ≤ logLen (codeBase + 4 * prog.length) := by
      apply logLen_mono; dsimp only [tgt]; split_ifs with h <;> omega
    by_cases hz : c.mem i = 0
    · have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨tgt, m⟩ := by
        simp only [step, h0, hm.2.2 i, hz, ↓reduceIte, tgt]
      have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ = 1 + logLen (physOff off i) + logLen tgt + logLen 0 := by
        simp only [stepCost, h0, hm.2.2 i, hz, tgt]
      refine ⟨1, m, ?_, by simpa [hz] using hm, fun _ _ => rfl, ?_⟩
      · simp only [run, hs0, hz, ↓reduceIte, tgt]
      · simp only [runCost, hsc0, Nat.add_zero]
        have hli := logLen_physOff_le hoff2 i
        have hl0 : logLen (c.mem i) = logLen 0 := by rw [hz]
        have h1 : 1 ≤ 1 + logLen i + logLen l + logLen (c.mem i) := by omega
        have hmul2 : logLen (codeBase + 4 * prog.length) ≤
            2 * logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i)) := by
          have := Nat.le_mul_of_pos_right (logLen (codeBase + 4 * prog.length)) h1
          have : 2 * logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i)) =
              2 * (logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i))) := by ring
          omega
        have hcf_exp : costFactor codeBase prog.length * (1 + logLen i + logLen l + logLen (c.mem i)) =
            100 * (1 + logLen i + logLen l + logLen (c.mem i)) +
            2 * logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i)) := by
          unfold costFactor; ring
        omega
    · have htgt : (if c.pc + 1 < prog.length then codeBase + 4 * (c.pc + 1) else codeBase + 4 * prog.length) =
          codeBase + 4 * (c.pc + 1) := by split_ifs with h <;> omega
      have hs0 : step P ⟨codeBase + 4 * c.pc, m⟩ = ⟨codeBase + 4 * c.pc + 1, m⟩ := by
        simp only [step, h0, hm.2.2 i, hz, ↓reduceIte]
      have hsc0 : stepCost P ⟨codeBase + 4 * c.pc, m⟩ = 1 + logLen (physOff off i) + logLen tgt + logLen (c.mem i) := by
        simp only [stepCost, h0, hm.2.2 i, tgt]
      have hn3 := exec_nops3 (P := P) (pc := codeBase + 4 * c.pc + 1) (m := m)
        h1 (by simpa [Nat.add_assoc] using h2) (by simpa [Nat.add_assoc] using h3) hm.1
      refine ⟨4, m, ?_, by simpa [hz] using hm, fun _ _ => rfl, ?_⟩
      · rw [run, hs0, hn3.1]; simp only [hz, ↓reduceIte, htgt, Config.mk.injEq, and_true]; omega
      · rw [runCost, hs0, hsc0, hn3.2]; dsimp only
        have hli := logLen_physOff_le hoff2 i
        have h1 : 1 ≤ 1 + logLen i + logLen l + logLen (c.mem i) := by omega
        have hmul2 : logLen (codeBase + 4 * prog.length) ≤
            2 * logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i)) := by
          have := Nat.le_mul_of_pos_right (logLen (codeBase + 4 * prog.length)) h1
          have : 2 * logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i)) =
              2 * (logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i))) := by ring
          omega
        have hcf_exp : costFactor codeBase prog.length * (1 + logLen i + logLen l + logLen (c.mem i)) =
            100 * (1 + logLen i + logLen l + logLen (c.mem i)) +
            2 * logLen (codeBase + 4 * prog.length) * (1 + logLen i + logLen l + logLen (c.mem i)) := by
          unfold costFactor; ring
        omega

/-- Multi-step simulation: if `prog` reaches a halted state in `t` steps from `c`,
    then `relocProgOff off codeBase prog` exits cleanly at `codeBase + 4 * prog.length`. -/
lemma relocProgOff_sim_from {off : ℕ} (hoff1 : 20 ≤ off) (hoff2 : off ≤ 21)
    {P : List Instr} {codeBase : ℕ} {prog : List Instr}
    (hc : ContainsRelocOff off P codeBase prog) :
    ∀ t (c : Config) (m : ℕ → ℕ),
      BankMatchOff off c.mem m →
      IsHalted prog (run prog c t) →
      let startPC := if c.pc < prog.length then codeBase + 4 * c.pc else codeBase + 4 * prog.length
      ∃ k m',
        run P ⟨startPC, m⟩ k = ⟨codeBase + 4 * prog.length, m'⟩ ∧
        BankMatchOff off (run prog c t).mem m' ∧
        (∀ a, PreservedOff off a → m' a = m a) ∧
        runCost P ⟨startPC, m⟩ k ≤ costFactor codeBase prog.length * (runCost prog c t + 1) := by
  intro t
  induction t with
  | zero =>
    intro c m hm hhalt startPC
    simp only [run, runCost] at hhalt ⊢
    by_cases hpc : c.pc < prog.length
    · have hget : prog[c.pc]? = some prog[c.pc] := List.getElem?_eq_getElem hpc
      have hishalt : prog[c.pc] = .halt := by
        rcases hhalt with h | h
        · rw [hget] at h; exact Option.some.inj h
        · rw [hget] at h; cases h
      have h0 := containsRelocOff_getElem hc hpc (j := 0) (by omega)
      simp only [Nat.add_zero, hishalt, relocInstrOff, List.getElem?_cons_zero] at h0
      have hstart : startPC = codeBase + 4 * c.pc := by simp [startPC, hpc]
      refine ⟨1, m, ?_, hm, fun _ _ => rfl, ?_⟩
      · rw [hstart]; simp [run, step, h0, hm.1]
      · rw [hstart]; simp only [runCost, stepCost, h0, hm.1, Nat.add_zero]
        have : logLen rZ = 1 := logLen_0
        have : logLen 0 = 1 := logLen_0
        unfold costFactor; omega
    · have hstart : startPC = codeBase + 4 * prog.length := by simp [startPC, hpc]
      refine ⟨0, m, ?_, hm, fun _ _ => rfl, by simp [runCost]⟩
      rw [hstart]; rfl
  | succ t ih =>
    intro c m hm hhalt startPC
    by_cases hhalt0 : IsHalted prog c
    · have hrun_eq : run prog c (t + 1) = c := run_of_isHalted hhalt0 (t + 1)
      rw [hrun_eq]
      by_cases hpc : c.pc < prog.length
      · have hget : prog[c.pc]? = some prog[c.pc] := List.getElem?_eq_getElem hpc
        have hishalt : prog[c.pc] = .halt := by
          rcases hhalt0 with h | h
          · rw [hget] at h; exact Option.some.inj h
          · rw [hget] at h; cases h
        have h0 := containsRelocOff_getElem hc hpc (j := 0) (by omega)
        simp only [Nat.add_zero, hishalt, relocInstrOff, List.getElem?_cons_zero] at h0
        have hstart : startPC = codeBase + 4 * c.pc := by simp [startPC, hpc]
        refine ⟨1, m, ?_, hm, fun _ _ => rfl, ?_⟩
        · rw [hstart]; simp [run, step, h0, hm.1]
        · rw [hstart]
          change stepCost P ⟨codeBase + 4 * c.pc, m⟩ + 0 ≤ _
          have hsc : stepCost P ⟨codeBase + 4 * c.pc, m⟩ =
              1 + logLen rZ + logLen (codeBase + 4 * prog.length) + logLen 0 := by
            simp only [stepCost, h0, hm.1]
          rw [hsc]
          have h1 : logLen rZ = 1 := logLen_0
          have h2 : logLen 0 = 1 := logLen_0
          have hle1 : costFactor codeBase prog.length ≤
              costFactor codeBase prog.length * (runCost prog c (t + 1) + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hle2 : 1 + logLen rZ + logLen (codeBase + 4 * prog.length) + logLen 0 ≤
              costFactor codeBase prog.length := by unfold costFactor; omega
          omega
      · have hstart : startPC = codeBase + 4 * prog.length := by simp [startPC, hpc]
        refine ⟨0, m, ?_, hm, fun _ _ => rfl, by simp [runCost]⟩
        rw [hstart]; rfl
    · have hpc : c.pc < prog.length := by
        by_contra hge
        exact hhalt0 (Or.inr (List.getElem?_eq_none (Nat.le_of_not_lt hge)))
      have hnh : prog[c.pc] ≠ .halt := by
        intro heq
        exact hhalt0 (Or.inl (by rw [List.getElem?_eq_getElem hpc, heq]))
      have hstart : startPC = codeBase + 4 * c.pc := by simp [startPC, hpc]
      rcases relocProgOff_step hoff1 hoff2 hc hpc hnh hm with ⟨k1, m1, hrun1, hm1, hpres1, hcost1⟩
      have hhalt' : IsHalted prog (run prog (step prog c) t) := by
        simpa [run] using hhalt
      rcases ih (step prog c) m1 hm1 hhalt' with ⟨k2, m2, hrun2, hm2, hpres2, hcost2⟩
      refine ⟨k1 + k2, m2, ?_, by simpa [run] using hm2, fun a ha => (hpres2 a ha).trans (hpres1 a ha), ?_⟩
      · rw [hstart, run_add, hrun1]; exact hrun2
      · rw [hstart, runCost_add, hrun1]
        simp only [runCost]
        have : costFactor codeBase prog.length * (stepCost prog c + runCost prog (step prog c) t + 1) =
            costFactor codeBase prog.length * stepCost prog c +
            costFactor codeBase prog.length * (runCost prog (step prog c) t + 1) := by ring
        omega

/-- Top-level simulation theorem for arbitrary `off ∈ {20, 21}`. -/
theorem relocProgOff_sim {off : ℕ} (hoff1 : 20 ≤ off) (hoff2 : off ≤ 21)
    {P : List Instr} {codeBase B : ℕ} {prog : List Instr}
    {m0 m : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hc : ContainsRelocOff off P codeBase prog)
    (hm : BankMatchOff off m0 m)
    (hhalts : HaltsWithin prog m0 B Q) :
    ∃ k m' m0',
      run P ⟨codeBase, m⟩ k = ⟨codeBase + 4 * prog.length, m'⟩ ∧
      BankMatchOff off m0' m' ∧
      Q m0' ∧
      (∀ a, PreservedOff off a → m' a = m a) ∧
      runCost P ⟨codeBase, m⟩ k ≤ costFactor codeBase prog.length * (B + 1) := by
  rcases hhalts with ⟨t, hhalt, hcost, hQ⟩
  rcases relocProgOff_sim_from hoff1 hoff2 hc t ⟨0, m0⟩ m hm hhalt with ⟨k, m', hrun, hm', hpres, hrc⟩
  have hstart : (if (0 : ℕ) < prog.length then codeBase + 4 * 0 else codeBase + 4 * prog.length) = codeBase := by
    split_ifs with h
    · omega
    · have : prog.length = 0 := by omega
      omega
  rw [hstart] at hrun hrc
  refine ⟨k, m', (run prog ⟨0, m0⟩ t).mem, hrun, hm', hQ, hpres, ?_⟩
  exact le_trans hrc (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcost 1))

/-- Default even-bank simulation theorem (`off = 20`). -/
theorem relocProg_sim {P : List Instr} {codeBase B : ℕ} {prog : List Instr}
    {m0 m : ℕ → ℕ} {Q : (ℕ → ℕ) → Prop}
    (hc : ContainsReloc P codeBase prog)
    (hm : BankMatch m0 m)
    (hhalts : HaltsWithin prog m0 B Q) :
    ∃ k m' m0',
      run P ⟨codeBase, m⟩ k = ⟨codeBase + 4 * prog.length, m'⟩ ∧
      BankMatch m0' m' ∧
      Q m0' ∧
      (∀ a, Preserved a → m' a = m a) ∧
      runCost P ⟨codeBase, m⟩ k ≤ costFactor codeBase prog.length * (B + 1) :=
  relocProgOff_sim (by unfold bankOff; omega) (by unfold bankOff; omega) hc hm hhalts

end RAMReloc


