-- Prove2me | solution 1 for sudoku16_xor_weight55_exterior_witness_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:55:03.145965+00:00
-- url     : https://prove2.me/submissions/d3bb2adf-07e6-4df5-838a-1eebd7e15b36

import Definitions.hex_f3.hex_06.Def_sudoku16_xor_weight55_exterior_witness_columns
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open Weight55Exterior
private def good (i t : Nat) : Bool :=
  let on := (col i).testBit t
  (on == (board t).testBit i) &&
    (if on then !(block t).testBit (2*i) else !(block t).testBit (2*i+1))
private def checkCells (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => good i n && checkCells i n
private theorem allTrue (i n : Nat) (h : checkCells i n = true) : ∀ t < n, good i t = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,prev⟩ := Bool.and_eq_true_iff.mp h
    intro t ht
    by_cases c : t < n
    · exact ih prev t c
    · exact (show t=n by omega) ▸ last
private theorem packedBound : ∀ t : Fin 397, block t.val < 2^512 := by decide +kernel
private theorem c0 : ∀ i : Fin 8, checkCells (0+i.val) 397 = true := by decide +kernel
private theorem c8 : ∀ i : Fin 8, checkCells (8+i.val) 397 = true := by decide +kernel
private theorem c16 : ∀ i : Fin 8, checkCells (16+i.val) 397 = true := by decide +kernel
private theorem c24 : ∀ i : Fin 8, checkCells (24+i.val) 397 = true := by decide +kernel
private theorem c32 : ∀ i : Fin 8, checkCells (32+i.val) 397 = true := by decide +kernel
private theorem c40 : ∀ i : Fin 8, checkCells (40+i.val) 397 = true := by decide +kernel
private theorem c48 : ∀ i : Fin 8, checkCells (48+i.val) 397 = true := by decide +kernel
private theorem c56 : ∀ i : Fin 8, checkCells (56+i.val) 397 = true := by decide +kernel
private theorem c64 : ∀ i : Fin 8, checkCells (64+i.val) 397 = true := by decide +kernel
private theorem c72 : ∀ i : Fin 8, checkCells (72+i.val) 397 = true := by decide +kernel
private theorem c80 : ∀ i : Fin 8, checkCells (80+i.val) 397 = true := by decide +kernel
private theorem c88 : ∀ i : Fin 8, checkCells (88+i.val) 397 = true := by decide +kernel
private theorem c96 : ∀ i : Fin 8, checkCells (96+i.val) 397 = true := by decide +kernel
private theorem c104 : ∀ i : Fin 8, checkCells (104+i.val) 397 = true := by decide +kernel
private theorem c112 : ∀ i : Fin 8, checkCells (112+i.val) 397 = true := by decide +kernel
private theorem c120 : ∀ i : Fin 8, checkCells (120+i.val) 397 = true := by decide +kernel
private theorem c128 : ∀ i : Fin 8, checkCells (128+i.val) 397 = true := by decide +kernel
private theorem c136 : ∀ i : Fin 8, checkCells (136+i.val) 397 = true := by decide +kernel
private theorem c144 : ∀ i : Fin 8, checkCells (144+i.val) 397 = true := by decide +kernel
private theorem c152 : ∀ i : Fin 8, checkCells (152+i.val) 397 = true := by decide +kernel
private theorem c160 : ∀ i : Fin 8, checkCells (160+i.val) 397 = true := by decide +kernel
private theorem c168 : ∀ i : Fin 8, checkCells (168+i.val) 397 = true := by decide +kernel
private theorem c176 : ∀ i : Fin 8, checkCells (176+i.val) 397 = true := by decide +kernel
private theorem c184 : ∀ i : Fin 8, checkCells (184+i.val) 397 = true := by decide +kernel
private theorem c192 : ∀ i : Fin 8, checkCells (192+i.val) 397 = true := by decide +kernel
private theorem c200 : ∀ i : Fin 8, checkCells (200+i.val) 397 = true := by decide +kernel
private theorem c208 : ∀ i : Fin 8, checkCells (208+i.val) 397 = true := by decide +kernel
private theorem c216 : ∀ i : Fin 8, checkCells (216+i.val) 397 = true := by decide +kernel
private theorem c224 : ∀ i : Fin 8, checkCells (224+i.val) 397 = true := by decide +kernel
private theorem c232 : ∀ i : Fin 8, checkCells (232+i.val) 397 = true := by decide +kernel
private theorem c240 : ∀ i : Fin 8, checkCells (240+i.val) 397 = true := by decide +kernel
private theorem c248 : ∀ i : Fin 8, checkCells (248+i.val) 397 = true := by decide +kernel
private theorem checked (i : Nat) (hi : i < 256) (t : Fin 397) : good i t.val = true := by
  by_cases h0 : i < 8
  · have v := c0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h8 : i < 16
  · have v := c8 ⟨i-8,by omega⟩
    rw [show 8+(i-8)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h16 : i < 24
  · have v := c16 ⟨i-16,by omega⟩
    rw [show 16+(i-16)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h24 : i < 32
  · have v := c24 ⟨i-24,by omega⟩
    rw [show 24+(i-24)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h32 : i < 40
  · have v := c32 ⟨i-32,by omega⟩
    rw [show 32+(i-32)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h40 : i < 48
  · have v := c40 ⟨i-40,by omega⟩
    rw [show 40+(i-40)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h48 : i < 56
  · have v := c48 ⟨i-48,by omega⟩
    rw [show 48+(i-48)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h56 : i < 64
  · have v := c56 ⟨i-56,by omega⟩
    rw [show 56+(i-56)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h64 : i < 72
  · have v := c64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h72 : i < 80
  · have v := c72 ⟨i-72,by omega⟩
    rw [show 72+(i-72)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h80 : i < 88
  · have v := c80 ⟨i-80,by omega⟩
    rw [show 80+(i-80)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h88 : i < 96
  · have v := c88 ⟨i-88,by omega⟩
    rw [show 88+(i-88)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h96 : i < 104
  · have v := c96 ⟨i-96,by omega⟩
    rw [show 96+(i-96)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h104 : i < 112
  · have v := c104 ⟨i-104,by omega⟩
    rw [show 104+(i-104)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h112 : i < 120
  · have v := c112 ⟨i-112,by omega⟩
    rw [show 112+(i-112)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h120 : i < 128
  · have v := c120 ⟨i-120,by omega⟩
    rw [show 120+(i-120)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h128 : i < 136
  · have v := c128 ⟨i-128,by omega⟩
    rw [show 128+(i-128)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h136 : i < 144
  · have v := c136 ⟨i-136,by omega⟩
    rw [show 136+(i-136)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h144 : i < 152
  · have v := c144 ⟨i-144,by omega⟩
    rw [show 144+(i-144)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h152 : i < 160
  · have v := c152 ⟨i-152,by omega⟩
    rw [show 152+(i-152)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h160 : i < 168
  · have v := c160 ⟨i-160,by omega⟩
    rw [show 160+(i-160)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h168 : i < 176
  · have v := c168 ⟨i-168,by omega⟩
    rw [show 168+(i-168)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h176 : i < 184
  · have v := c176 ⟨i-176,by omega⟩
    rw [show 176+(i-176)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h184 : i < 192
  · have v := c184 ⟨i-184,by omega⟩
    rw [show 184+(i-184)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h192 : i < 200
  · have v := c192 ⟨i-192,by omega⟩
    rw [show 192+(i-192)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h200 : i < 208
  · have v := c200 ⟨i-200,by omega⟩
    rw [show 200+(i-200)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h208 : i < 216
  · have v := c208 ⟨i-208,by omega⟩
    rw [show 208+(i-208)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h216 : i < 224
  · have v := c216 ⟨i-216,by omega⟩
    rw [show 216+(i-216)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h224 : i < 232
  · have v := c224 ⟨i-224,by omega⟩
    rw [show 224+(i-224)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h232 : i < 240
  · have v := c232 ⟨i-232,by omega⟩
    rw [show 232+(i-232)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h240 : i < 248
  · have v := c240 ⟨i-240,by omega⟩
    rw [show 240+(i-240)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  by_cases h248 : i < 256
  · have v := c248 ⟨i-248,by omega⟩
    rw [show 248+(i-248)=i by omega] at v
    exact allTrue i 397 v t.val t.isLt
  omega
theorem solution : ∀ t : Fin 397, Weight55Exterior.Agrees (Weight55Exterior.witness t) t ∧ (∀ i : Fin 256, Weight55Exterior.witness t i.val = Weight55Exterior.layout t i.val) := by
  intro t
  constructor
  · intro sat
    obtain ⟨l,bit,yes⟩ := sat
    have small : l < 512 := by
      by_contra! h
      have p : 2^512 ≤ 2^l := Nat.pow_le_pow_right (by decide) h
      have q := Nat.testBit_lt_two_pow (lt_of_lt_of_le (packedBound t) p)
      simp [q] at bit
    have g := (Bool.and_eq_true_iff.mp (checked (l/2) (by omega) t)).2
    change (if (col (l/2)).testBit t.val then !(block t.val).testBit (2*(l/2)) else !(block t.val).testBit (2*(l/2)+1)) = true at g
    by_cases h : l%2=0
    · have on : (col (l/2)).testBit t.val = true := by simpa [FastRUP.holds,witness,h] using yes
      simp [on,show 2*(l/2)=l by omega,bit] at g
    · have off : (col (l/2)).testBit t.val = false := by simpa [FastRUP.holds,witness,h] using yes
      simp [off,show 2*(l/2)+1=l by omega,bit] at g
  · intro i
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (checked i.val i.isLt t)).1
