-- Prove2me | Definitions.hex_82.hex_ea.Def_LinearSetReconciliation327_Main_ZR_Emu
-- name    : LinearSetReconciliation327_Main_ZR_Emu
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:11.567724+00:00
-- url     : https://prove2.me/theorems/82eaca47-c648-4095-aa66-adf5e4a4db02
-- title:
--   Theorem 6.5 library chunk Emu
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_d1.hex_f8.Def_LinearSetReconciliation327_Main_ZR_Base

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
namespace Emu
def G0 : EmuGen := ⟨fun _ _ _ => [], fun _ => 0⟩
def cell (cfg i : ℕ) : Ex := .add (.det (.c cfg)) (.c i)
def mm (cfg i : ℕ) : Ex := .m (cell cfg i)
def regE (cfg : ℕ) (i : Fin 16) : Ex := mm cfg (16 + i.val)
def setReg (cfg : ℕ) (d : Fin 16) (e : Ex) : St :=
  .store (cell cfg (16 + d.val)) (.mod e (mm cfg 35))
def decF (cfg : ℕ) : St := .store (cell cfg 34) (.sub (mm cfg 34) (.c 1))
def eA (cfg : ℕ) : Ex := mm cfg 36
def flagE (cfg : ℕ) : Ex := .add (.add (mm cfg 2) (mm cfg 11)) (eA cfg)
def lstE (cfg : ℕ) : Ex := .add (.add (.add (mm cfg 2) (mm cfg 11)) (mm cfg 3)) (mm cfg 33)
def markT (cfg : ℕ) : St :=
  .seq (.store (flagE cfg) (.c 1))
    (.seq (.store (lstE cfg) (eA cfg)) (.store (cell cfg 33) (.add (mm cfg 33) (.c 1))))
def aWcE (cfg : ℕ) : Ex := .mul (eA cfg) (mm cfg 0)
def rawE (cfg : ℕ) : Ex :=
  .add (.shr (.m (mm cfg 38)) (mm cfg 39))
    (.shl (.m (.add (mm cfg 38) (.c 1))) (.sub (mm cfg 12) (mm cfg 39)))
def unpackSt (cfg : ℕ) : St :=
  .seq (.store (cell cfg 37) (.add (mm cfg 4) (aWcE cfg)))
  (.seq (.store (cell cfg 38) (.div (mm cfg 37) (mm cfg 12)))
  (.seq (.store (cell cfg 39) (.mod (mm cfg 37) (mm cfg 12)))
  (.seq (.ite (.lt (mm cfg 5) (.add (aWcE cfg) (mm cfg 0)))
          (.ite (.lt (aWcE cfg) (mm cfg 5))
            (.store (cell cfg 40) (.sub (mm cfg 5) (aWcE cfg)))
            (.store (cell cfg 40) (.c 0)))
          (.store (cell cfg 40) (mm cfg 0)))
  (.store (cell cfg 41) (.mod (rawE cfg) (.shl (.c 1) (mm cfg 40)))))))
def materialize (cfg : ℕ) : St :=
  .seq (unpackSt cfg) (.seq (.store (.add (mm cfg 2) (eA cfg)) (mm cfg 41)) (markT cfg))
def touchLoad (cfg : ℕ) : St :=
  .ite (.lt (eA cfg) (mm cfg 3)) (.ite (.lt (.m (flagE cfg)) (.c 1)) (materialize cfg) .skip) .skip
def touchStore (cfg : ℕ) : St :=
  .ite (.lt (eA cfg) (mm cfg 3)) (.ite (.lt (.m (flagE cfg)) (.c 1)) (markT cfg) .skip) .skip
def arith (cfg : ℕ) (d : Fin 16) (e : Ex) : St := .seq (setReg cfg d e) (decF cfg)
def qry (cfg : ℕ) (cntC : ℕ) (d k : Fin 16) (e : Ex) : St :=
  .seq (.ite (.lt (regE cfg k) (mm cfg cntC)) (setReg cfg d e) (setReg cfg d (.c 0))) (decF cfg)
def body (cfg : ℕ) : Instr → St
  | .imm d v => arith cfg d (.c v)
  | .add d a b => arith cfg d (.add (regE cfg a) (regE cfg b))
  | .sub d a b => arith cfg d (.sub (.add (regE cfg a) (mm cfg 35)) (regE cfg b))
  | .mul d a b => arith cfg d (.mul (regE cfg a) (regE cfg b))
  | .div d a b => arith cfg d (.div (regE cfg a) (regE cfg b))
  | .mod d a b => arith cfg d (.mod (regE cfg a) (regE cfg b))
  | .band d a b => arith cfg d (.band (regE cfg a) (regE cfg b))
  | .bor d a b => arith cfg d (.bor (regE cfg a) (regE cfg b))
  | .bxor d a b => arith cfg d (.bxor (regE cfg a) (regE cfg b))
  | .shl d a b => arith cfg d (.shl (regE cfg a) (regE cfg b))
  | .shr d a b => arith cfg d (.shr (regE cfg a) (regE cfg b))
  | .lt d a b => arith cfg d (.lt (regE cfg a) (regE cfg b))
  | .load d a => .seq (decF cfg) (.seq (.store (cell cfg 36) (regE cfg a))
      (.seq (touchLoad cfg) (setReg cfg d (.m (.add (mm cfg 2) (eA cfg))))))
  | .store a v => .seq (decF cfg) (.seq (.store (cell cfg 36) (regE cfg a))
      (.seq (touchStore cfg) (.store (.add (mm cfg 2) (eA cfg)) (regE cfg v))))
  | .jz _ _ => decF cfg
  | .jmp _ => decF cfg
  | .qDet d a => arith cfg d (.det (.add (mm cfg 6) (regE cfg a)))
  | .qPerm d k a => qry cfg 8 d k (.perm (.add (mm cfg 7) (regE cfg k)) (regE cfg a))
  | .qPermInv d k a => qry cfg 8 d k (.pinv (.add (mm cfg 7) (regE cfg k)) (regE cfg a))
  | .qCoeff d k a => qry cfg 10 d k (.coeff (.add (mm cfg 9) (regE cfg k)) (regE cfg a))
  | .halt => .skip
def tail (cfg : ℕ) (BA : ℕ → ℕ) (i : ℕ) : Instr → List Instr
  | .jz r t => (regE cfg r).compile 0 ++ [.jz (R 0) (BA t), .jmp (BA (i + 1))]
  | .jmp t => [.jmp (BA t)]
  | _ => [.jmp (BA (i + 1))]
def tailLen : Instr → ℕ
  | .jz _ _ => 7
  | _ => 1
def fuelChk (cfg FO : ℕ) : List Instr := (mm cfg 34).compile 0 ++ [.jz (R 0) FO]
def blen (ins : Instr) : ℕ :=
  match ins with
  | .halt => 1
  | _ => 6 + (body 0 ins).len G0 [] + tailLen ins
def block (cfg FO HX : ℕ) (BA : ℕ → ℕ) (i here : ℕ) (ins : Instr) : List Instr :=
  match ins with
  | .halt => [.jmp HX]
  | _ => fuelChk cfg FO ++ (body cfg ins).compile G0 [] (here + 6) ++ tail cfg BA i ins
def proSt (cfg : ℕ) : St :=
  .seq (.store (cell cfg 34) (mm cfg 1))
    (.seq (.store (cell cfg 35) (.shl (.c 1) (mm cfg 0))) (.store (cell cfg 33) (.c 0)))
def foSt (cfg : ℕ) : St := .store (cell cfg 32) (.c 0)
def hxSt (cfg : ℕ) : St := .store (cell cfg 32) (.c 1)
def proL : ℕ := (proSt 0).len G0 []
def decL : ℕ := (decF 0).len G0 []
def stuckLen : ℕ := 6 + decL + 1
def foL : ℕ := (foSt 0).len G0 [] + 1
def hxL : ℕ := (hxSt 0).len G0 []
def off (P : Program) (i : ℕ) : ℕ := ∑ t ∈ range i, blen (P.getD t .halt)
def totLen (P : Program) : ℕ := proL + off P P.length + stuckLen + foL + hxL
def BA (P : Program) (base i : ℕ) : ℕ := base + proL + off P (min i P.length)
def STK (P : Program) (base : ℕ) : ℕ := base + proL + off P P.length
def FOa (P : Program) (base : ℕ) : ℕ := STK P base + stuckLen
def HXa (P : Program) (base : ℕ) : ℕ := FOa P base + foL
def ENDa (P : Program) (base : ℕ) : ℕ := HXa P base + hxL
def blocks (P : Program) (cfg base : ℕ) : List Instr :=
  ((List.range P.length).map (fun i =>
    block cfg (FOa P base) (HXa P base) (BA P base) i (BA P base i) (P.getD i .halt))).flatten
def stuckCode (P : Program) (cfg base : ℕ) : List Instr :=
  fuelChk cfg (FOa P base) ++ (decF cfg).compile G0 [] (STK P base + 6) ++ [.jmp (STK P base)]
def code (P : Program) (cfg base : ℕ) : List Instr :=
  (proSt cfg).compile G0 [] base ++ blocks P cfg base ++ stuckCode P cfg base ++
    ((foSt cfg).compile G0 [] (FOa P base) ++ [.jmp (ENDa P base)]) ++
    (hxSt cfg).compile G0 [] (HXa P base)
end Emu
open Emu in
def emuGen : EmuGen := ⟨Emu.code, Emu.totLen⟩
namespace Emu
theorem lenOK_G0 : LenOK G0 := fun _ _ _ => rfl
theorem compile_len0 (s : St) (base : ℕ) : (s.compile G0 [] base).length = s.len G0 [] :=
  St.compile_length lenOK_G0 s base
theorem body_len (cfg : ℕ) (ins : Instr) : (body cfg ins).len G0 [] = (body 0 ins).len G0 [] := by
  cases ins <;> rfl
theorem block_length (cfg FO HX : ℕ) (BA : ℕ → ℕ) (i here : ℕ) (ins : Instr) :
    (block cfg FO HX BA i here ins).length = blen ins := by
  cases ins <;> simp [block, blen, fuelChk, tail, tailLen, compile_len0, body_len, Ex.compile_length,
    Ex.size, mm, cell, regE] <;> omega
theorem flatten_range_length {α : Type} (f : ℕ → List α) (n : ℕ) :
    (((List.range n).map f).flatten).length = ∑ t ∈ range n, (f t).length := by
  induction n with
  | zero => simp
  | succ k ihk =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ihk,
      Finset.sum_range_succ]
    simp
theorem flatten_range_at {α : Type} (f : ℕ → List α) (n i r : ℕ) (hi : i < n)
    (hr : r < (f i).length) :
    (((List.range n).map f).flatten)[(∑ t ∈ range i, (f t).length) + r]? = (f i)[r]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [List.getElem?_append_left, ih h]
      rw [flatten_range_length]
      have h2 : ∑ t ∈ range i, (f t).length + (f i).length ≤ ∑ t ∈ range n, (f t).length := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
      omega
    · subst h
      rw [List.getElem?_append_right (by rw [flatten_range_length]; omega), flatten_range_length]
      simp
theorem blocks_length (P : Program) (cfg base : ℕ) :
    (blocks P cfg base).length = off P P.length := by
  rw [blocks, flatten_range_length]
  unfold off
  exact Finset.sum_congr rfl (fun t _ => block_length _ _ _ _ _ _ _)
theorem code_length (P : Program) (cfg base : ℕ) : (code P cfg base).length = totLen P := by
  simp only [code, stuckCode, List.length_append, compile_len0, blocks_length, totLen, fuelChk,
    List.length_cons, List.length_nil, Ex.compile_length]
  simp only [proL, stuckLen, foL, hxL, decL]
  rfl
@[simp] theorem mm_size (cfg i : ℕ) : (mm cfg i).size = 5 := rfl
@[simp] theorem pro_len (cfg : ℕ) : (proSt cfg).len G0 [] = proL := rfl
@[simp] theorem dec_len (cfg : ℕ) : (decF cfg).len G0 [] = decL := rfl
@[simp] theorem fo_len (cfg : ℕ) : (foSt cfg).len G0 [] + 1 = foL := rfl
@[simp] theorem fo_len' (cfg : ℕ) : (foSt cfg).len G0 [] = (foSt 0).len G0 [] := rfl
@[simp] theorem hx_len (cfg : ℕ) : (hxSt cfg).len G0 [] = hxL := rfl
theorem lenOK_emuGen : LenOK emuGen := fun P cfg base => code_length P cfg base
section Place
variable {Ph : Program} {P : Program} {cfg base : ℕ} (h : CodeAt Ph base (code P cfg base))
include h
theorem at_pro : CodeAt Ph base ((proSt cfg).compile G0 [] base) := h.left.left.left.left
theorem at_blocks : CodeAt Ph (base + proL) (blocks P cfg base) := by
  have := h.left.left.left.right
  rwa [compile_len0] at this
theorem at_block (i : ℕ) (hi : i < P.length) :
    CodeAt Ph (BA P base i) (block cfg (FOa P base) (HXa P base) (BA P base) i (BA P base i)
      (P.getD i .halt)) := by
  intro r hr
  have hb := at_blocks h
  have hoff : off P i = ∑ t ∈ range i, (block cfg (FOa P base) (HXa P base) (BA P base) t
      (BA P base t) (P.getD t .halt)).length := by
    unfold off; exact Finset.sum_congr rfl (fun t _ => (block_length _ _ _ _ _ _ _).symm)
  have := hb (off P i + r) (by
    rw [blocks_length]
    have h2 : off P i + blen (P.getD i .halt) ≤ off P P.length := by
      unfold off; rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hi)
    rw [block_length] at hr; omega)
  have e1 : BA P base i + r = base + proL + (off P i + r) := by
    simp [BA, Nat.min_eq_left hi.le]; omega
  rw [e1, this, blocks, hoff, flatten_range_at _ _ _ _ hi hr]
theorem at_stuck : CodeAt Ph (STK P base) (stuckCode P cfg base) := by
  have := h.left.left.right
  simp only [List.length_append, compile_len0, blocks_length, pro_len] at this
  simpa [STK, Nat.add_assoc] using this
theorem at_fo : CodeAt Ph (FOa P base) ((foSt cfg).compile G0 [] (FOa P base) ++ [.jmp (ENDa P base)]) := by
  have := h.left.right
  simp only [List.length_append, compile_len0, blocks_length, stuckCode, fuelChk,
    List.length_cons, List.length_nil, pro_len, dec_len, Ex.compile_length, mm_size] at this
  convert this using 1
  simp only [FOa, STK, stuckLen]
  omega
theorem at_hx : CodeAt Ph (HXa P base) ((hxSt cfg).compile G0 [] (HXa P base)) := by
  have := h.right
  simp only [List.length_append, compile_len0, blocks_length, stuckCode, fuelChk,
    List.length_cons, List.length_nil, pro_len, dec_len, Ex.compile_length, mm_size] at this
  convert this using 1
  simp only [HXa, FOa, STK, stuckLen, foL, fo_len']
  omega
end Place
theorem step_imm {Ph : Program} {E : RAMEnv} {s : RAMState} {d : Fin 16} {v : ℕ}
    (h : Ph[s.pc]? = some (.imm d v)) :
    step Ph E s = ⟨s.pc + 1, Function.update s.regs d (v % 2 ^ E.W), s.mem⟩ := by
  simp [step, h]
theorem step_load {Ph : Program} {E : RAMEnv} {s : RAMState} {d a : Fin 16}
    (h : Ph[s.pc]? = some (.load d a)) :
    step Ph E s = ⟨s.pc + 1, Function.update s.regs d (s.mem (s.regs a) % 2 ^ E.W), s.mem⟩ := by
  simp [step, h]
theorem bit_of_mod (x n W : ℕ) (h : n < W) : x % 2 ^ W / 2 ^ n % 2 = x / 2 ^ n % 2 := by
  have e : 2 ^ W = 2 ^ n * 2 ^ (W - n) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self 2 (by omega)
theorem bit_low (x k t i : ℕ) (hi : i < k) : (x + t * 2 ^ k) / 2 ^ i % 2 = x / 2 ^ i % 2 := by
  have e : t * 2 ^ k = 2 ^ i * (2 * (t * 2 ^ (k - i - 1))) := by
    have : 2 ^ k = 2 ^ i * 2 * 2 ^ (k - i - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this]; ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
theorem bit_high (x k t i : ℕ) (hx : x < 2 ^ k) (hi : k ≤ i) :
    (x + t * 2 ^ k) / 2 ^ i = t / 2 ^ (i - k) := by
  have e : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, mul_comm t, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hx, zero_add]
theorem mod_pow_sum (z n : ℕ) : z % 2 ^ n = ∑ i ∈ range n, (z / 2 ^ i % 2) * 2 ^ i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]; ring
def nbOf (g : Cfg) (a : ℕ) : ℕ :=
  if g.Mb < a * g.Wc + g.Wc then (if a * g.Wc < g.Mb then g.Mb - a * g.Wc else 0) else g.Wc
theorem unpack_eval (W : ℕ) (mem : ℕ → ℕ) (g : Cfg) (a : ℕ) (hW : g.Wc < W) :
    ((mem ((g.bo + a * g.Wc) / W) % 2 ^ W) / 2 ^ ((g.bo + a * g.Wc) % W) +
      (mem ((g.bo + a * g.Wc) / W + 1) % 2 ^ W * 2 ^ (W - (g.bo + a * g.Wc) % W)) % 2 ^ W)
      % 2 ^ nbOf g a = unpackW W mem g a := by
  set p := g.bo + a * g.Wc with hp
  set q := p / W
  set r := p % W
  have hrW : r < W := Nat.mod_lt _ (by omega)
  have hpq : p = q * W + r := by rw [mul_comm]; exact (Nat.div_add_mod p W).symm
  set nb := nbOf g a with hnb
  have hnbW : nb ≤ g.Wc := by simp only [hnb, nbOf]; split_ifs <;> omega
  have hiff : ∀ i < g.Wc, (a * g.Wc + i < g.Mb ↔ i < nb) := by
    intro i hi; simp only [hnb, nbOf]; split_ifs <;> omega
  set v0 := mem q % 2 ^ W
  set v1 := mem (q + 1) % 2 ^ W
  have hW' : 2 ^ W = 2 ^ r * 2 ^ (W - r) := by rw [← pow_add]; congr 1; omega
  have hy : v1 * 2 ^ (W - r) % 2 ^ W = v1 % 2 ^ r * 2 ^ (W - r) := by
    rw [hW', Nat.mul_mod_mul_right]
  have hx : v0 / 2 ^ r < 2 ^ (W - r) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← mul_comm, ← hW']
    exact Nat.mod_lt _ (by positivity)
  rw [hy]
  set z := v0 / 2 ^ r + v1 % 2 ^ r * 2 ^ (W - r)
  rw [mod_pow_sum]
  unfold unpackW
  rw [← Finset.sum_filter]
  have hfilt : (range g.Wc).filter (fun i => a * g.Wc + i < g.Mb) = range nb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact (hiff i h1).mp h2
    · intro h; exact ⟨by omega, (hiff i (by omega)).mpr h⟩
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  unfold bitAt
  rw [← hp]
  have hWp : 0 < W := by omega
  by_cases hri : r + i < W
  · have e : p + i = (r + i) + W * q := by rw [hpq]; ring
    rw [e, Nat.add_mul_div_left _ _ hWp, Nat.div_eq_of_lt hri, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hri]
    rw [bit_low _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, bit_of_mod _ _ _ hri]
  · have e : p + i = (r + i - W) + W * (q + 1) := by rw [hpq]; zify [show W ≤ r + i by omega]; ring
    have hlt : r + i - W < W := by omega
    rw [e, Nat.add_mul_div_left _ _ hWp, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [bit_high _ _ _ _ hx (by omega), show i - (W - r) = r + i - W by omega,
      bit_of_mod _ _ _ (by omega), bit_of_mod _ _ _ hlt]
theorem nbOf_le (g : Cfg) (a : ℕ) : nbOf g a ≤ g.Wc := by
  unfold nbOf; split_ifs <;> omega
theorem unpackW_lt (W : ℕ) (mem : ℕ → ℕ) (g : Cfg) (a : ℕ) (hW : g.Wc < W) :
    unpackW W mem g a < 2 ^ g.Wc := by
  rw [← unpack_eval W mem g a hW]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) (nbOf_le g a))
structure Facts (W cfg : ℕ) (g : Cfg) (m : ℕ → ℕ) : Prop where
  wc1 : 1 ≤ g.Wc
  wcW : g.Wc + 2 ≤ W
  vs : 2 ^ g.Wc + 1 ≤ g.vsize
  top : g.S + g.vsize + 2 * g.pw < 2 ^ W
  cfgW : cfg + 64 < 2 ^ W
  disj : cfg + 64 ≤ g.S ∨ g.S + g.vsize + 2 * g.pw ≤ cfg
  fuel : g.fuel < 2 ^ W
  det : g.detBase + 2 ^ g.Wc < 2 ^ W
  perm : g.permOff + g.permCnt ≤ 2 ^ W
  coeff : g.coeffOff + g.coeffCnt ≤ 2 ^ W
  pcnt : g.permCnt < 2 ^ W
  ccnt : g.coeffCnt < 2 ^ W
  mb : g.Mb ≤ g.pw * g.Wc
  bo : g.bo + g.pw * g.Wc < 2 ^ W
  payS : (g.bo + g.pw * g.Wc) / W + 2 ≤ g.S
  payC : (g.bo + g.pw * g.Wc) / W + 2 ≤ cfg
  regs0 : ∀ i < 16, m (cfg + 16 + i) ≤ 2 ^ g.Wc
  flags0 : ∀ a < g.pw, m (g.flag a) = 0
  m0 : m cfg = g.Wc
  m1 : m (cfg + 1) = g.fuel
  m2 : m (cfg + 2) = g.S
  m3 : m (cfg + 3) = g.pw
  m4 : m (cfg + 4) = g.bo
  m5 : m (cfg + 5) = g.Mb
  m6 : m (cfg + 6) = g.detBase
  m7 : m (cfg + 7) = g.permOff
  m8 : m (cfg + 8) = g.permCnt
  m9 : m (cfg + 9) = g.coeffOff
  m10 : m (cfg + 10) = g.coeffCnt
  m11 : m (cfg + 11) = g.vsize
  m12 : m (cfg + 12) = W
theorem facts_of {W : ℕ} {m : ℕ → ℕ} {cfg : ℕ} (h : EmuPre W m cfg) :
    Facts W cfg (readCfg m cfg) m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, h12, hpc, hcc⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hpc, hcc, a11, a12, a13, a14, a15, a16,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h12⟩
structure Inv (W cfg : ℕ) (g : Cfg) (m mt : ℕ → ℕ) (cs : RAMState) (j : ℕ) : Prop where
  jle : j ≤ g.fuel
  fuel : mt (cfg + 34) = g.fuel - j
  modc : mt (cfg + 35) = 2 ^ g.Wc
  regs : ∀ i : Fin 16, mt (cfg + 16 + i.val) = cs.regs i
  regsle : ∀ i : Fin 16, cs.regs i ≤ 2 ^ g.Wc
  vv : ∀ a < g.vsize, VV W mt g a = cs.mem a
  zero : ∀ a, g.vsize ≤ a → cs.mem a = 0
  touched : TouchedOK mt cfg g
  frame : ∀ x, (x < g.S ∨ g.S + g.vsize + 2 * g.pw ≤ x) → (x < cfg + 16 ∨ cfg + 64 ≤ x) → mt x = m x
  cntj : mt (cfg + 33) ≤ j
section Lemmas
variable {W cfg : ℕ} {g : Cfg} {m mt : ℕ → ℕ} {cs : RAMState} {j : ℕ}
theorem Facts.Wpos (F : Facts W cfg g m) : 3 ≤ W := by have := F.wc1; have := F.wcW; omega
theorem Facts.wc_lt (F : Facts W cfg g m) : 2 ^ g.Wc < 2 ^ W :=
  Nat.pow_lt_pow_right (by norm_num) (by have := F.wcW; omega)
theorem Facts.wc2_lt (F : Facts W cfg g m) : 2 ^ g.Wc + 2 ^ g.Wc ≤ 2 ^ W := by
  have : 2 ^ (g.Wc + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by have := F.wcW; omega)
  rw [pow_succ] at this; omega
theorem Facts.dvd (F : Facts W cfg g m) : 2 ^ g.Wc ∣ 2 ^ W :=
  Nat.pow_dvd_pow 2 (by have := F.wcW; omega)
theorem Inv.cell (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) (i : ℕ) (hi : i < 16) :
    mt (cfg + i) = m (cfg + i) := by
  apply I.frame
  · rcases F.disj with h | h
    · left; omega
    · right; omega
  · left; omega
theorem VV_congr (F : Facts W cfg g m) {mt mt' : ℕ → ℕ}
    (hreg : ∀ x, g.S ≤ x → x < g.S + g.vsize + 2 * g.pw → mt' x = mt x)
    (hpay : ∀ x, x ≤ (g.bo + g.pw * g.Wc) / W → mt' x = mt x) (a : ℕ) (ha : a < g.vsize) :
    VV W mt' g a = VV W mt g a := by
  unfold VV
  have hSa : mt' (g.S + a) = mt (g.S + a) := hreg _ (by omega) (by omega)
  by_cases hap : a < g.pw
  · have hf : mt' (g.flag a) = mt (g.flag a) := hreg _ (by simp [Cfg.flag]; omega)
      (by simp [Cfg.flag]; omega)
    have hu : unpackW W mt' g a = unpackW W mt g a := by
      unfold unpackW
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · unfold bitAt
        rw [hpay]
        apply Nat.div_le_div_right
        have := F.mb
        omega
      · rfl
    rw [hf, hu, hSa]
  · simp [hap, hSa]
theorem TouchedOK_congr (F : Facts W cfg g m) {mt mt' : ℕ → ℕ}
    (hreg : ∀ x, g.S ≤ x → x < g.S + g.vsize + 2 * g.pw → mt' x = mt x)
    (h33 : mt' (cfg + 33) = mt (cfg + 33)) (h : TouchedOK mt cfg g) : TouchedOK mt' cfg g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl : ∀ i < mt (cfg + 33), mt' (g.lst i) = mt (g.lst i) := fun i hi =>
    hreg _ (by simp only [Cfg.lst]; omega) (by simp only [Cfg.lst]; omega)
  have hf : ∀ a < g.pw, mt' (g.flag a) = mt (g.flag a) := fun a ha =>
    hreg _ (by simp only [Cfg.flag]; omega) (by simp only [Cfg.flag]; omega)
  refine ⟨by rw [h33]; exact h1, ?_, ?_, ?_⟩
  · intro i hi; rw [h33] at hi; rw [hl i hi]; exact h2 i hi
  · intro i hi j hj; rw [h33] at hi hj; rw [hl i hi, hl j hj]; exact h3 i hi j hj
  · intro a ha
    rw [hf a ha, h4 a ha, h33]
    have : (∃ i < mt (cfg + 33), mt' (g.lst i) = a) ↔ (∃ i < mt (cfg + 33), mt (g.lst i) = a) :=
      ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, (hl i hi) ▸ he⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, (hl i hi).symm ▸ he⟩⟩
    simp only [this]
theorem inv_cfgchange (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) {mt' : ℕ → ℕ}
    {cs' : RAMState} {j' : ℕ}
    (hag : ∀ x, (x < cfg + 16 ∨ cfg + 64 ≤ x) → mt' x = mt x)
    (h33 : mt' (cfg + 33) = mt (cfg + 33)) (hf : mt' (cfg + 34) = g.fuel - j') (hj' : j' ≤ g.fuel)
    (hm : mt' (cfg + 35) = 2 ^ g.Wc) (hr : ∀ i : Fin 16, mt' (cfg + 16 + i.val) = cs'.regs i)
    (hrle : ∀ i : Fin 16, cs'.regs i ≤ 2 ^ g.Wc) (hmem : cs'.mem = cs.mem) (hjj : j ≤ j') :
    Inv W cfg g m mt' cs' j' := by
  have hreg : ∀ x, g.S ≤ x → x < g.S + g.vsize + 2 * g.pw → mt' x = mt x := by
    intro x h1 h2; apply hag; rcases F.disj with h | h <;> omega
  have hpay : ∀ x, x ≤ (g.bo + g.pw * g.Wc) / W → mt' x = mt x := by
    intro x hx; apply hag; have := F.payC; omega
  refine ⟨hj', hf, hm, hr, hrle, ?_, ?_, ?_, ?_, by rw [h33]; exact le_trans I.cntj hjj⟩
  · intro a ha; rw [VV_congr F hreg hpay a ha, I.vv a ha, hmem]
  · intro a ha; rw [hmem]; exact I.zero a ha
  · exact TouchedOK_congr F hreg h33 I.touched
  · intro x h1 h2; rw [hag x h2]; exact I.frame x h1 h2
end Lemmas
section Ctx
variable {E : RAMEnv} {c B : ℕ} {g : Cfg} {m mt : ℕ → ℕ}
theorem ev_cell (hB : E.det (c % 2 ^ E.W) % 2 ^ E.W = B) {i : ℕ} (hi : B + i < 2 ^ E.W) :
    (cell c i).eval E mt = B + i := by
  simp only [cell, Ex.eval, hB]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ E.W by omega), Nat.mod_eq_of_lt hi]
theorem ev_mm (hB : E.det (c % 2 ^ E.W) % 2 ^ E.W = B) {i : ℕ} (hi : B + i < 2 ^ E.W) :
    (mm c i).eval E mt = mt (B + i) % 2 ^ E.W := by
  simp only [mm, Ex.eval, ev_cell hB hi]
theorem ev_mm' (hB : E.det (c % 2 ^ E.W) % 2 ^ E.W = B) {i : ℕ} (hi : B + i < 2 ^ E.W)
    (hv : mt (B + i) < 2 ^ E.W) : (mm c i).eval E mt = mt (B + i) := by
  rw [ev_mm hB hi, Nat.mod_eq_of_lt hv]
end Ctx
theorem block_nh {cfg FO HX : ℕ} {BAf : ℕ → ℕ} {i here : ℕ} {ins : Instr} (h : ins ≠ .halt) :
    block cfg FO HX BAf i here ins =
      fuelChk cfg FO ++ (body cfg ins).compile G0 [] (here + 6) ++ tail cfg BAf i ins := by
  cases ins <;> first | rfl | exact absurd rfl h
def HT (E : RAMEnv) (s : St) (mt : ℕ → ℕ) (K : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  WP G0 [] E s mt (fun c m' => c ≤ K ∧ P m')
section HTs
variable {E : RAMEnv} {mt : ℕ → ℕ} {P P' : (ℕ → ℕ) → Prop}
theorem ht_skip (h : P mt) : HT E .skip mt 0 P := wp_skip ⟨Nat.le_refl 0, h⟩
theorem ht_mono {s : St} {K K' : ℕ} (h : HT E s mt K P) (hK : K ≤ K') (hP : ∀ m', P m' → P' m') :
    HT E s mt K' P' :=
  wp_mono h (fun _ m' h' => ⟨le_trans h'.1 hK, hP m' h'.2⟩)
theorem ht_store {a v : Ex} (ha : a.depth ≤ 16) (hv : v.depth ≤ 15)
    (h : P (Function.update mt (a.eval E mt) (v.eval E mt))) :
    HT E (.store a v) mt (a.size + v.size + 1) P :=
  wp_store ha hv ⟨Nat.le_refl _, h⟩
theorem ht_seq {s t : St} {K1 K2 : ℕ} {P1 : (ℕ → ℕ) → Prop} (h1 : HT E s mt K1 P1)
    (h2 : ∀ m1, P1 m1 → HT E t m1 K2 P) : HT E (.seq s t) mt (K1 + K2) P := by
  have hG := lenOK_G0
  unfold HT at *
  refine wp_seq (wp_mono h1 ?_)
  rintro c1 m1 ⟨hc1, hp1⟩
  exact wp_mono (h2 m1 hp1) (fun c2 m2 h' => ⟨by have := h'.1; omega, h'.2⟩)
theorem ht_ite {c : Ex} {s t : St} {K1 K2 : ℕ} (hc : c.depth ≤ 16)
    (h1 : c.eval E mt ≠ 0 → HT E s mt K1 P) (h2 : c.eval E mt = 0 → HT E t mt K2 P) :
    HT E (.ite c s t) mt (c.size + 2 + K1 + K2) P := by
  have hG := lenOK_G0
  unfold HT at *
  refine wp_ite hc (fun hz => wp_mono (h1 hz) ?_) (fun hz => wp_mono (h2 hz) ?_)
  · exact fun c1 m1 h' => ⟨by have := h'.1; omega, h'.2⟩
  · exact fun c1 m1 h' => ⟨by have := h'.1; omega, h'.2⟩
theorem ht_st {a v : Ex} (ha : a.depth ≤ 16) (hv : v.depth ≤ 15) {x y : ℕ}
    (hx : a.eval E mt = x) (hy : v.eval E mt = y) :
    HT E (.store a v) mt (a.size + v.size + 1) (fun m' => m' = Function.update mt x y) :=
  ht_store ha hv (by rw [hx, hy])
theorem ev_c {v : ℕ} (hv : v < 2 ^ E.W) : (Ex.c v).eval E mt = v := by
  simp only [Ex.eval]; exact Nat.mod_eq_of_lt hv
theorem ht_run {Ph : Program} {s : St} {K : ℕ} {Q : (ℕ → ℕ) → Prop} {st : RAMState}
    (h : HT E s mt K Q) (hc : CodeAt Ph st.pc (s.compile G0 [] st.pc)) (hm : st.mem = mt) :
    ∃ k ≤ K, ((step Ph E)^[k] st).pc = st.pc + s.len G0 [] ∧ Q ((step Ph E)^[k] st).mem := by
  obtain ⟨k, h1, h2, h3⟩ := h Ph st.pc st (place_of_codeAt lenOK_G0 hc) rfl hm
  exact ⟨k, h2, h1, h3⟩
end HTs
@[simp] theorem cell_size (c i : ℕ) : (cell c i).size = 4 := rfl
@[simp] theorem regE_size (c : ℕ) (i : Fin 16) : (regE c i).size = 5 := rfl
@[simp] theorem eA_size (c : ℕ) : (eA c).size = 5 := rfl
@[simp] theorem cell_depth (c i : ℕ) : (cell c i).depth = 2 := rfl
@[simp] theorem mm_depth (c i : ℕ) : (mm c i).depth = 2 := rfl
@[simp] theorem regE_depth (c : ℕ) (i : Fin 16) : (regE c i).depth = 2 := rfl
@[simp] theorem eA_depth (c : ℕ) : (eA c).depth = 2 := rfl
section Lemmas2
variable {W cfg : ℕ} {g : Cfg} {m mt : ℕ → ℕ} {cs : RAMState} {j : ℕ}
theorem Facts.wc4 (F : Facts W cfg g m) : 4 * 2 ^ g.Wc ≤ 2 ^ W := by
  have : 2 ^ (g.Wc + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) F.wcW
  rw [pow_add] at this; omega
theorem Facts.W_lt (F : Facts W cfg g m) : W < 2 ^ W := Nat.lt_two_pow_self
theorem Facts.wcW' (F : Facts W cfg g m) : g.Wc < 2 ^ W := by
  have := F.W_lt; have := F.wcW; omega
theorem Inv.congr_cs (I : Inv W cfg g m mt cs j) {cs' : RAMState} (hr : cs'.regs = cs.regs)
    (hm : cs'.mem = cs.mem) : Inv W cfg g m mt cs' j := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := I
  refine ⟨a1, a2, a3, ?_, ?_, ?_, ?_, a8, a9, a10⟩
  · intro i; rw [hr]; exact a4 i
  · intro i; rw [hr]; exact a5 i
  · intro a ha; rw [hm]; exact a6 a ha
  · intro a ha; rw [hm]; exact a7 a ha
theorem Inv.reg_lt (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) (i : Fin 16) :
    cs.regs i < 2 ^ W := lt_of_le_of_lt (I.regsle i) F.wc_lt
theorem upd_reg (mt : ℕ → ℕ) (r : Fin 16 → ℕ) (B : ℕ) (d i : Fin 16) (x : ℕ)
    (h : mt (B + 16 + i.val) = r i) :
    Function.update mt (B + 16 + d.val) x (B + 16 + i.val) = Function.update r d x i := by
  by_cases hid : i = d
  · subst hid; simp
  · rw [Function.update_of_ne (by intro h'; apply hid; ext; omega), Function.update_of_ne hid, h]
theorem inv_scr (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) {i : ℕ} (hi1 : 36 ≤ i)
    (hi2 : i < 64) (v : ℕ) : Inv W cfg g m (Function.update mt (cfg + i) v) cs j :=
  inv_cfgchange I F (fun x hx => Function.update_of_ne (by omega) _ _)
    (Function.update_of_ne (by omega) _ _) (by rw [Function.update_of_ne (by omega)]; exact I.fuel)
    I.jle (by rw [Function.update_of_ne (by omega)]; exact I.modc)
    (fun i => by rw [Function.update_of_ne (by omega)]; exact I.regs i) I.regsle rfl (le_refl _)
theorem Facts.pay_lt (F : Facts W cfg g m) {x : ℕ} (hx : x ≤ (g.bo + g.pw * g.Wc) / W) :
    x + 2 ≤ g.S ∧ x + 2 ≤ cfg := by
  have := F.payS; have := F.payC; omega
theorem Facts.rne (F : Facts W cfg g m) {x : ℕ} (h1 : g.S ≤ x) (h2 : x < g.S + g.vsize + 2 * g.pw)
    {i : ℕ} (hi : i < 64) : x ≠ cfg + i := by
  rcases F.disj with h | h <;> omega
theorem unpackW_congr (F : Facts W cfg g m) {mt mt' : ℕ → ℕ}
    (hpay : ∀ x, x ≤ (g.bo + g.pw * g.Wc) / W → mt' x = mt x) {a : ℕ} (ha : a < g.pw) :
    unpackW W mt' g a = unpackW W mt g a := by
  unfold unpackW
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · unfold bitAt
    rw [hpay]
    apply Nat.div_le_div_right
    have := F.mb
    omega
  · rfl
theorem VV_pt (F : Facts W cfg g m) {mt mt' : ℕ → ℕ} {a : ℕ}
    (hS : mt' (g.S + a) = mt (g.S + a)) (hf : a < g.pw → mt' (g.flag a) = mt (g.flag a))
    (hpay : ∀ x, x ≤ (g.bo + g.pw * g.Wc) / W → mt' x = mt x) :
    VV W mt' g a = VV W mt g a := by
  unfold VV
  by_cases hap : a < g.pw
  · rw [hf hap, unpackW_congr F hpay hap, hS]
  · simp [hap, hS]
theorem TouchedOK_congr2 {mt mt' : ℕ → ℕ}
    (hl : ∀ i < mt (cfg + 33), mt' (g.lst i) = mt (g.lst i))
    (hf : ∀ a < g.pw, mt' (g.flag a) = mt (g.flag a))
    (h33 : mt' (cfg + 33) = mt (cfg + 33)) (h : TouchedOK mt cfg g) : TouchedOK mt' cfg g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [h33]; exact h1, ?_, ?_, ?_⟩
  · intro i hi; rw [h33] at hi; rw [hl i hi]; exact h2 i hi
  · intro i hi j hj; rw [h33] at hi hj; rw [hl i hi, hl j hj]; exact h3 i hi j hj
  · intro a ha
    rw [hf a ha, h4 a ha, h33]
    have : (∃ i < mt (cfg + 33), mt' (g.lst i) = a) ↔ (∃ i < mt (cfg + 33), mt (g.lst i) = a) :=
      ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, (hl i hi) ▸ he⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, (hl i hi).symm ▸ he⟩⟩
    simp only [this]
theorem flag_ne0 {mt : ℕ → ℕ} (h : TouchedOK mt cfg g) {a : ℕ} (ha : a < g.pw) :
    mt (g.flag a) ≠ 0 ↔ ∃ i < mt (cfg + 33), mt (g.lst i) = a := by
  rw [h.2.2.2 a ha]; split_ifs with h' <;> simp [h']
theorem flag_le1 {mt : ℕ → ℕ} (h : TouchedOK mt cfg g) {a : ℕ} (ha : a < g.pw) :
    mt (g.flag a) ≤ 1 := by
  rw [h.2.2.2 a ha]; split_ifs <;> simp
theorem cnt_lt {mt : ℕ → ℕ} (h : TouchedOK mt cfg g) {A : ℕ} (hA : A < g.pw)
    (hf0 : mt (g.flag A) = 0) : mt (cfg + 33) < g.pw := by
  rcases Nat.lt_or_ge (mt (cfg + 33)) g.pw with hc | hc
  · exact hc
  exfalso
  have hc' : mt (cfg + 33) = g.pw := le_antisymm h.1 hc
  have hsub : (Finset.range g.pw).image (fun i => mt (g.lst i)) ⊆ Finset.range g.pw := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
    obtain ⟨i, hi, rfl⟩ := hy
    exact h.2.1 i (by omega)
  have hcard : ((Finset.range g.pw).image (fun i => mt (g.lst i))).card = g.pw := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact h.2.2.1 i (by omega) j (by omega) hij
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hAm : A ∈ (Finset.range g.pw).image (fun i => mt (g.lst i)) := by
    rw [heq]; exact Finset.mem_range.mpr hA
  simp only [Finset.mem_image, Finset.mem_range] at hAm
  obtain ⟨i, hi, he⟩ := hAm
  exact (flag_ne0 h hA).mpr ⟨i, by omega, he⟩ hf0
theorem inv_mark (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) {A : ℕ} (hA : A < g.pw)
    (hAv : A < g.vsize) (hf0 : mt (g.flag A) = 0) (hcj : mt (cfg + 33) < j) :
    Inv W cfg g m (Function.update (Function.update (Function.update mt (g.flag A) 1)
      (g.lst (mt (cfg + 33))) A) (cfg + 33) (mt (cfg + 33) + 1))
      ⟨cs.pc, cs.regs, Function.update cs.mem A (mt (g.S + A))⟩ j := by
  have hc := cnt_lt I.touched hA hf0
  set cnt := mt (cfg + 33) with hcnt
  set M := Function.update (Function.update (Function.update mt (g.flag A) 1)
      (g.lst cnt) A) (cfg + 33) (cnt + 1) with hMdef
  have htop := F.top
  have hdisj := F.disj
  have hMo : ∀ x, x ≠ g.flag A → x ≠ g.lst cnt → x ≠ cfg + 33 → M x = mt x := by
    intro x h1 h2 h3
    rw [hMdef, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hM33 : M (cfg + 33) = cnt + 1 := by rw [hMdef]; simp
  have hMlc : M (g.lst cnt) = A := by
    rw [hMdef, Function.update_of_ne (by simp only [Cfg.lst]; rcases hdisj with h | h <;> omega)]
    simp
  have hMfA : M (g.flag A) = 1 := by
    rw [hMdef, Function.update_of_ne (by simp only [Cfg.flag]; rcases hdisj with h | h <;> omega),
      Function.update_of_ne (by simp only [Cfg.flag, Cfg.lst]; omega)]
    simp
  have hcfg : ∀ i, i < 64 → i ≠ 33 → M (cfg + i) = mt (cfg + i) := by
    intro i hi h33
    apply hMo
    · simp only [Cfg.flag]; rcases hdisj with h | h <;> omega
    · simp only [Cfg.lst]; rcases hdisj with h | h <;> omega
    · omega
  have hMl : ∀ i < cnt, M (g.lst i) = mt (g.lst i) := by
    intro i hi
    apply hMo
    · simp only [Cfg.flag, Cfg.lst]; omega
    · simp only [Cfg.lst]; omega
    · simp only [Cfg.lst]; rcases hdisj with h | h <;> omega
  have hMf : ∀ a < g.pw, a ≠ A → M (g.flag a) = mt (g.flag a) := by
    intro a ha haA
    apply hMo
    · simp only [Cfg.flag]; omega
    · simp only [Cfg.flag, Cfg.lst]; omega
    · simp only [Cfg.flag]; rcases hdisj with h | h <;> omega
  have hMS : ∀ a < g.vsize, M (g.S + a) = mt (g.S + a) := by
    intro a ha
    apply hMo
    · simp only [Cfg.flag]; omega
    · simp only [Cfg.lst]; omega
    · rcases hdisj with h | h <;> omega
  have hpay : ∀ x, x ≤ (g.bo + g.pw * g.Wc) / W → M x = mt x := by
    intro x hx
    have := F.pay_lt hx
    apply hMo
    · simp only [Cfg.flag]; omega
    · simp only [Cfg.lst]; omega
    · omega
  refine ⟨I.jle, ?_, ?_, ?_, I.regsle, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcfg 34 (by omega) (by omega)]; exact I.fuel
  · rw [hcfg 35 (by omega) (by omega)]; exact I.modc
  · intro i; rw [Nat.add_assoc, hcfg _ (by omega) (by omega), ← Nat.add_assoc]; exact I.regs i
  · intro a ha
    by_cases haA : a = A
    · subst haA
      simp only [Function.update_self]
      unfold VV
      rw [hMfA, if_neg (by simp), hMS a ha]
    · simp only [Function.update_of_ne haA]
      rw [← I.vv a ha]
      exact VV_pt F (hMS a ha) (fun h => hMf a h haA) hpay
  · intro a ha
    simp only [Function.update_of_ne (show a ≠ A by omega)]
    exact I.zero a ha
  · obtain ⟨t1, t2, t3, t4⟩ := I.touched
    refine ⟨by rw [hM33]; omega, ?_, ?_, ?_⟩
    · intro i hi
      rw [hM33] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [hMl i hi]; exact t2 i hi
      · rw [hi, hMlc]; exact hA
    · intro i hi k hk hik
      rw [hM33] at hi hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · rw [hMl i hi, hMl k hk] at hik; exact t3 i hi k hk hik
      · rw [hMl i hi, hk, hMlc] at hik
        exact absurd ((flag_ne0 I.touched hA).mpr ⟨i, hi, hik⟩) (by rw [hf0]; simp)
      · rw [hMl k hk, hi, hMlc] at hik
        exact absurd ((flag_ne0 I.touched hA).mpr ⟨k, hk, hik.symm⟩) (by rw [hf0]; simp)
      · omega
    · intro a ha
      rw [hM33]
      by_cases haA : a = A
      · subst haA
        rw [hMfA, if_pos ⟨cnt, by omega, hMlc⟩]
      · rw [hMf a ha haA, t4 a ha]
        have : (∃ i < cnt + 1, M (g.lst i) = a) ↔ (∃ i < cnt, mt (g.lst i) = a) := by
          constructor
          · rintro ⟨i, hi, he⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
            · exact ⟨i, hi, (hMl i hi) ▸ he⟩
            · rw [hi, hMlc] at he; exact absurd he.symm haA
          · rintro ⟨i, hi, he⟩; exact ⟨i, by omega, (hMl i hi).symm ▸ he⟩
        simp only [this, ← hcnt]
  · intro x h1 h2
    rw [hMo x (by simp only [Cfg.flag]; omega) (by simp only [Cfg.lst]; omega) (by omega)]
    exact I.frame x h1 h2
  · rw [hM33]; omega
theorem inv_regw (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) {A v : ℕ} (hA : A < g.vsize)
    {cs' : RAMState} (hr : cs'.regs = cs.regs) (hz : ∀ a, g.vsize ≤ a → cs'.mem a = 0)
    (hvv : ∀ a < g.vsize, VV W (Function.update mt (g.S + A) v) g a = cs'.mem a) :
    Inv W cfg g m (Function.update mt (g.S + A) v) cs' j := by
  have hdisj := F.disj
  have hcfg : ∀ i, i < 64 → Function.update mt (g.S + A) v (cfg + i) = mt (cfg + i) := by
    intro i hi; exact Function.update_of_ne (by rcases hdisj with h | h <;> omega) _ _
  refine ⟨I.jle, ?_, ?_, ?_, ?_, hvv, hz, ?_, ?_, ?_⟩
  · rw [hcfg 34 (by omega)]; exact I.fuel
  · rw [hcfg 35 (by omega)]; exact I.modc
  · intro i; rw [Nat.add_assoc, hcfg _ (by omega), ← Nat.add_assoc, hr]; exact I.regs i
  · intro i; rw [hr]; exact I.regsle i
  · refine TouchedOK_congr2 (fun i hi => Function.update_of_ne ?_ _ _)
      (fun a ha => Function.update_of_ne ?_ _ _) (hcfg 33 (by omega)) I.touched
    · simp only [Cfg.lst]; omega
    · simp only [Cfg.flag]; omega
  · intro x h1 h2
    rw [Function.update_of_ne (by omega)]; exact I.frame x h1 h2
  · rw [hcfg 33 (by omega)]; exact I.cntj
theorem VV_regw (F : Facts W cfg g m) {mt : ℕ → ℕ} {A v a : ℕ} (hA : A < g.vsize) (haA : a ≠ A) :
    VV W (Function.update mt (g.S + A) v) g a = VV W mt g a := by
  refine VV_pt F (Function.update_of_ne (by omega) _ _)
    (fun _ => Function.update_of_ne (by simp only [Cfg.flag]; omega) _ _) ?_
  intro x hx; have := F.pay_lt hx; exact Function.update_of_ne (by omega) _ _
theorem inv_store (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) {A v : ℕ} (hA : A < g.vsize)
    (hfl : A < g.pw → mt (g.flag A) ≠ 0) :
    Inv W cfg g m (Function.update mt (g.S + A) v)
      ⟨cs.pc + 1, cs.regs, Function.update cs.mem A v⟩ j := by
  refine inv_regw I F hA rfl ?_ ?_
  · intro a ha; simp only [Function.update_of_ne (show a ≠ A by omega)]; exact I.zero a ha
  · intro a ha
    by_cases haA : a = A
    · subst haA
      simp only [Function.update_self]
      unfold VV
      rw [Function.update_of_ne (by simp only [Cfg.flag]; omega)]
      by_cases hp : a < g.pw
      · rw [if_neg (by simp [hfl hp])]; simp
      · rw [if_neg (by simp [hp])]; simp
    · simp only [Function.update_of_ne haA]; rw [VV_regw F hA haA]; exact I.vv a ha
theorem inv_mat (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) {A v : ℕ} (hA : A < g.vsize)
    (hp : A < g.pw) (hf0 : mt (g.flag A) = 0) :
    Inv W cfg g m (Function.update mt (g.S + A) v) cs j := by
  refine inv_regw I F hA rfl I.zero ?_
  intro a ha
  by_cases haA : a = A
  · subst haA
    rw [← I.vv a ha]
    unfold VV
    rw [Function.update_of_ne (by simp only [Cfg.flag]; omega), if_pos ⟨hp, hf0⟩, if_pos ⟨hp, hf0⟩]
    refine unpackW_congr F (fun x hx => ?_) hp
    have := F.pay_lt hx; exact Function.update_of_ne (by omega) _ _
  · rw [VV_regw F hA haA]; exact I.vv a ha
theorem inv_32 (I : Inv W cfg g m mt cs j) (F : Facts W cfg g m) (v : ℕ) :
    Inv W cfg g m (Function.update mt (cfg + 32) v) cs j :=
  inv_cfgchange I F (fun x hx => Function.update_of_ne (by omega) _ _)
    (Function.update_of_ne (by omega) _ _) (by rw [Function.update_of_ne (by omega)]; exact I.fuel)
    I.jle (by rw [Function.update_of_ne (by omega)]; exact I.modc)
    (fun i => by rw [Function.update_of_ne (by omega)]; exact I.regs i) I.regsle rfl (le_refl _)
theorem halted_iff (P : Program) (s : RAMState) : Halted P s ↔ P[s.pc]? = some .halt := by
  unfold Halted
  cases h : P[s.pc]? with
  | none => simp
  | some x => cases x <;> simp
theorem inv_init {W B : ℕ} {m : ℕ → ℕ} (F : Facts W B (readCfg m B) m) :
    Inv W B (readCfg m B) m (Function.update (Function.update (Function.update m (B + 34)
      (readCfg m B).fuel) (B + 35) (2 ^ (readCfg m B).Wc)) (B + 33) 0) (childStart W m B) 0 := by
  set g := readCfg m B with hg
  set m1 := Function.update (Function.update (Function.update m (B + 34) g.fuel) (B + 35)
      (2 ^ g.Wc)) (B + 33) 0 with hm1
  have hdisj := F.disj
  have hoth : ∀ x, x ≠ B + 33 → x ≠ B + 34 → x ≠ B + 35 → m1 x = m x := by
    intro x h1 h2 h3
    rw [hm1, Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]
  have hreg : ∀ x, g.S ≤ x → x < g.S + g.vsize + 2 * g.pw → m1 x = m x := by
    intro x h1 h2; apply hoth <;> rcases hdisj with h | h <;> omega
  have hpay : ∀ x, x ≤ (g.bo + g.pw * g.Wc) / W → m1 x = m x := by
    intro x hx; have := F.pay_lt hx; apply hoth <;> omega
  have h33 : m1 (B + 33) = 0 := by rw [hm1]; simp
  refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h33]⟩
  · rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
  · rw [hm1, Function.update_of_ne (by omega)]; simp
  · intro i; rw [hoth _ (by omega) (by omega) (by omega)]; rfl
  · intro i; exact F.regs0 i.val i.isLt
  · intro a ha
    simp only [childStart, ← hg, if_pos ha]
    exact VV_congr F hreg hpay a ha
  · intro a ha
    simp only [childStart, ← hg, if_neg (show ¬ a < g.vsize by omega)]
  · refine ⟨by rw [h33]; omega, fun i hi => by rw [h33] at hi; omega,
      fun i hi => by rw [h33] at hi; omega, fun a ha => ?_⟩
    rw [h33, hreg _ (by simp only [Cfg.flag]; omega) (by simp only [Cfg.flag]; omega), F.flags0 a ha]
    simp
  · intro x h1 h2; apply hoth <;> omega
end Lemmas2
section Ev
variable {E : RAMEnv} {cfg B : ℕ} {g : Cfg} {m mt : ℕ → ℕ} {cs : RAMState} {j : ℕ}
  (F : Facts E.W B g m) (hB : E.det (cfg % 2 ^ E.W) % 2 ^ E.W = B)
include F hB
theorem ec (i : ℕ) (hi : i < 64) : (cell cfg i).eval E mt = B + i :=
  ev_cell hB (by have := F.cfgW; omega)
theorem em (i : ℕ) (hi : i < 64) : (mm cfg i).eval E mt = mt (B + i) % 2 ^ E.W :=
  ev_mm hB (by have := F.cfgW; omega)
theorem emc (I : Inv E.W B g m mt cs j) (i : ℕ) (hi : i < 16) {v : ℕ} (hv : m (B + i) = v)
    (hlt : v < 2 ^ E.W) : (mm cfg i).eval E mt = v := by
  rw [em F hB i (by omega), I.cell F i hi, hv, Nat.mod_eq_of_lt hlt]
theorem ev_reg (I : Inv E.W B g m mt cs j) (a : Fin 16) : (regE cfg a).eval E mt = cs.regs a := by
  rw [regE, em F hB _ (by omega), ← Nat.add_assoc, I.regs a, Nat.mod_eq_of_lt (I.reg_lt F a)]
theorem ev_35 (I : Inv E.W B g m mt cs j) : (mm cfg 35).eval E mt = 2 ^ g.Wc := by
  rw [em F hB 35 (by omega), I.modc, Nat.mod_eq_of_lt F.wc_lt]
theorem ht_setReg (I : Inv E.W B g m mt cs j) (d : Fin 16) (e : Ex) (he : e.depth ≤ 15) (x : ℕ)
    (hx : e.eval E mt % 2 ^ g.Wc = x) {cs' : RAMState}
    (hr : cs'.regs = Function.update cs.regs d x) (hmem : cs'.mem = cs.mem) :
    HT E (setReg cfg d e) mt (e.size + 11) (fun mt' => Inv E.W B g m mt' cs' j) := by
  have hxl : x < 2 ^ g.Wc := hx ▸ Nat.mod_lt _ (by positivity)
  refine ht_mono (ht_store (by simp) (by simp [Ex.depth]; omega) ?_) (by simp [Ex.size]; omega)
    (fun _ h => h)
  rw [ec F hB _ (by omega)]
  simp only [Ex.eval]
  rw [ev_35 F hB I, hx,
    Nat.mod_eq_of_lt (lt_trans hxl F.wc_lt), ← Nat.add_assoc]
  refine inv_cfgchange I F (fun y hy => Function.update_of_ne (by omega) _ _)
    (Function.update_of_ne (by omega) _ _) (by rw [Function.update_of_ne (by omega)]; exact I.fuel)
    I.jle (by rw [Function.update_of_ne (by omega)]; exact I.modc) ?_ ?_ (by rw [hmem]) (le_refl _)
  · intro i; rw [hr]; exact upd_reg mt cs.regs B d i x (I.regs i)
  · intro i; rw [hr]
    by_cases hid : i = d
    · subst hid; simp; omega
    · rw [Function.update_of_ne hid]; exact I.regsle i
theorem ht_decF (I : Inv E.W B g m mt cs j) (hj : j < g.fuel) :
    HT E (decF cfg) mt 12 (fun mt' => Inv E.W B g m mt' cs (j + 1) ∧ mt' (B + 33) = mt (B + 33)) := by
  refine ht_mono (ht_store (by simp) (by simp [Ex.depth]) ?_) (by simp [Ex.size]) (fun _ h => h)
  have h1 : 1 % 2 ^ E.W = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by have := F.Wpos; omega))
  have hf : g.fuel - j < 2 ^ E.W := by have := F.fuel; omega
  rw [ec F hB 34 (by omega)]
  simp only [Ex.eval]
  rw [em F hB 34 (by omega), I.fuel, Nat.mod_eq_of_lt hf, h1,
    show g.fuel - j + 2 ^ E.W - 1 = (g.fuel - (j + 1)) + 2 ^ E.W by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  refine ⟨inv_cfgchange I F (fun y hy => Function.update_of_ne (by omega) _ _)
    (Function.update_of_ne (by omega) _ _) (by simp) (by omega)
    (by rw [Function.update_of_ne (by omega)]; exact I.modc)
    (fun i => by rw [Function.update_of_ne (by omega)]; exact I.regs i) I.regsle rfl (Nat.le_succ _),
    Function.update_of_ne (by omega) _ _⟩
theorem ht_decF1 (I : Inv E.W B g m mt cs j) (hj : j < g.fuel) :
    HT E (decF cfg) mt 12 (fun mt' => Inv E.W B g m mt' cs (j + 1)) :=
  ht_mono (ht_decF F hB I hj) le_rfl (fun _ h => h.1)
theorem ht_arith (I : Inv E.W B g m mt cs j) (hj : j < g.fuel) (d : Fin 16) (e : Ex)
    (he : e.depth ≤ 15) (x : ℕ) (hx : e.eval E mt % 2 ^ g.Wc = x) {cs' : RAMState}
    (hr : cs'.regs = Function.update cs.regs d x) (hmem : cs'.mem = cs.mem) :
    HT E (arith cfg d e) mt (e.size + 23) (fun mt' => Inv E.W B g m mt' cs' (j + 1)) :=
  ht_mono (ht_seq (ht_setReg F hB I d e he x hx hr hmem) (fun _ h1 => ht_decF1 F hB h1 hj))
    (by omega) (fun _ h => h)
theorem ht_qry (I : Inv E.W B g m mt cs j) (hj : j < g.fuel) (cntC : ℕ) (hc16 : cntC < 16)
    {cnt : ℕ} (hcnt : m (B + cntC) = cnt) (hcl : cnt < 2 ^ E.W) (d k : Fin 16) (e : Ex)
    (he : e.depth ≤ 15) (x : ℕ) (hx1 : cs.regs k < cnt → e.eval E mt % 2 ^ g.Wc = x)
    (hx0 : ¬ cs.regs k < cnt → x = 0) {cs' : RAMState}
    (hr : cs'.regs = Function.update cs.regs d x) (hmem : cs'.mem = cs.mem) :
    HT E (qry cfg cntC d k e) mt (e.size + 60) (fun mt' => Inv E.W B g m mt' cs' (j + 1)) := by
  have hc : (Ex.lt (regE cfg k) (mm cfg cntC)).eval E mt =
      if cs.regs k < cnt then 1 else 0 := by
    simp only [Ex.eval]
    rw [ev_reg F hB I, emc F hB I cntC hc16 hcnt hcl]
    have := F.Wpos
    split_ifs <;> simp <;> omega
  refine ht_mono (ht_seq (ht_ite (by simp [Ex.depth]) (fun h1 => ht_setReg F hB I d e he x ?_ hr hmem)
    (fun h0 => ht_setReg F hB I d (.c 0) (by simp [Ex.depth]) x ?_ hr hmem))
    (fun _ h1 => ht_decF1 F hB h1 hj)) (by simp [Ex.size]; omega) (fun _ h => h)
  · rw [hc] at h1
    by_cases h : cs.regs k < cnt
    · exact hx1 h
    · rw [if_neg h] at h1; exact absurd rfl h1
  · rw [hc] at h0
    by_cases h : cs.regs k < cnt
    · rw [if_pos h] at h0; exact absurd h0 one_ne_zero
    · rw [hx0 h]; simp [Ex.eval]
theorem body_ok {P : Program} {Ec : RAMEnv} (hag : EmuAgree E Ec g) (I : Inv E.W B g m mt cs j)
    (hj : j < g.fuel) {ins : Instr} (hins : P[cs.pc]? = some ins) (hnh : ins ≠ .halt)
    (hload : ∀ d a, ins = .load d a →
      HT E (body cfg ins) mt 400 (fun mt' => Inv E.W B g m mt' (step P Ec cs) (j + 1)))
    (hstore : ∀ a v, ins = .store a v →
      HT E (body cfg ins) mt 400 (fun mt' => Inv E.W B g m mt' (step P Ec cs) (j + 1))) :
    HT E (body cfg ins) mt 400 (fun mt' => Inv E.W B g m mt' (step P Ec cs) (j + 1)) := by
  have hW : Ec.W = g.Wc := hag.1
  have hdv := F.dvd
  cases ins with
  | load d a => exact hload d a rfl
  | store a v => exact hstore a v rfl
  | halt => exact absurd rfl hnh
  | jz r t =>
    exact ht_mono (ht_decF F hB I hj) (by norm_num) fun _ h => h.1.congr_cs (by simp [step, hins])
      (by simp [step, hins])
  | jmp t =>
    exact ht_mono (ht_decF F hB I hj) (by norm_num) fun _ h => h.1.congr_cs (by simp [step, hins])
      (by simp [step, hins])
  | imm d v =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth]) (v % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval]; exact Nat.mod_mod_of_dvd _ hdv
  | add d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth]) ((cs.regs a + cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | sub d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      ((cs.regs a + 2 ^ g.Wc - cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I, ev_35 F hB I]
    have h1 := I.regsle a; have h2 := I.regsle b; have h4 := F.wc4
    rw [Nat.mod_eq_of_lt (show cs.regs a + 2 ^ g.Wc < 2 ^ E.W by omega),
      show cs.regs a + 2 ^ g.Wc + 2 ^ E.W - cs.regs b = (cs.regs a + 2 ^ g.Wc - cs.regs b) + 2 ^ E.W
        by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show cs.regs a + 2 ^ g.Wc - cs.regs b < 2 ^ E.W by omega)]
  | mul d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth]) ((cs.regs a * cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | div d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth]) ((cs.regs a / cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | mod d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth]) ((cs.regs a % cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | band d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      ((cs.regs a &&& cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | bor d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      ((cs.regs a ||| cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | bxor d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      ((cs.regs a ^^^ cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | shl d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      ((cs.regs a * 2 ^ cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | shr d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      ((cs.regs a / 2 ^ cs.regs b) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | lt d a b =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      ((if cs.regs a < cs.regs b then 1 else 0) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    simp only [Ex.eval, ev_reg F hB I]; exact Nat.mod_mod_of_dvd _ hdv
  | qDet d a =>
    refine ht_mono (ht_arith F hB I hj d _ (by simp [Ex.depth])
      (Ec.det (cs.regs a) % 2 ^ g.Wc) ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    have h1 := I.regsle a; have h2 := F.det
    simp only [Ex.eval, ev_reg F hB I]
    rw [emc F hB I 6 (by omega) F.m6 (by omega),
      Nat.mod_eq_of_lt (show g.detBase + cs.regs a < 2 ^ E.W by omega),
      Nat.mod_mod_of_dvd _ hdv, hag.2.1 _ h1]
  | qPerm d k a =>
    refine ht_mono (ht_qry F hB I hj 8 (by omega) F.m8 F.pcnt d k _ (by simp [Ex.depth])
      (Ec.perm (cs.regs k) (cs.regs a) % 2 ^ g.Wc) ?_ ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    · intro hlt
      have h1 := F.perm
      simp only [Ex.eval, ev_reg F hB I]
      rw [em F hB 7 (by omega), I.cell F 7 (by omega), F.m7,
        Nat.mod_eq_of_lt (show g.permOff < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show g.permOff + cs.regs k < 2 ^ E.W by omega),
        Nat.mod_mod_of_dvd _ hdv, hag.2.2.1 _ _ (I.regsle k) (I.regsle a), if_pos hlt]
    · intro hlt; rw [hag.2.2.1 _ _ (I.regsle k) (I.regsle a), if_neg hlt]; simp
  | qPermInv d k a =>
    refine ht_mono (ht_qry F hB I hj 8 (by omega) F.m8 F.pcnt d k _ (by simp [Ex.depth])
      (Ec.permInv (cs.regs k) (cs.regs a) % 2 ^ g.Wc) ?_ ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    · intro hlt
      have h1 := F.perm
      simp only [Ex.eval, ev_reg F hB I]
      rw [em F hB 7 (by omega), I.cell F 7 (by omega), F.m7,
        Nat.mod_eq_of_lt (show g.permOff < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show g.permOff + cs.regs k < 2 ^ E.W by omega),
        Nat.mod_mod_of_dvd _ hdv, hag.2.2.2.1 _ _ (I.regsle k) (I.regsle a), if_pos hlt]
    · intro hlt; rw [hag.2.2.2.1 _ _ (I.regsle k) (I.regsle a), if_neg hlt]; simp
  | qCoeff d k a =>
    refine ht_mono (ht_qry F hB I hj 10 (by omega) F.m10 F.ccnt d k _ (by simp [Ex.depth])
      (Ec.coeff (cs.regs k) (cs.regs a) % 2 ^ g.Wc) ?_ ?_
      (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
    · intro hlt
      have h1 := F.coeff
      simp only [Ex.eval, ev_reg F hB I]
      rw [em F hB 9 (by omega), I.cell F 9 (by omega), F.m9,
        Nat.mod_eq_of_lt (show g.coeffOff < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show g.coeffOff + cs.regs k < 2 ^ E.W by omega),
        Nat.mod_mod_of_dvd _ hdv, hag.2.2.2.2 _ _ (I.regsle k) (I.regsle a), if_pos hlt]
    · intro hlt; rw [hag.2.2.2.2 _ _ (I.regsle k) (I.regsle a), if_neg hlt]; simp
theorem emv {mt' : ℕ → ℕ} (i : ℕ) (hi : i < 64) {v : ℕ} (hv : mt' (B + i) = v)
    (hl : v < 2 ^ E.W) : (mm cfg i).eval E mt' = v := by
  rw [em F hB i hi, hv, Nat.mod_eq_of_lt hl]
theorem mm_congr {mt' : ℕ → ℕ} {i : ℕ} (hi : i < 64) (h : mt' (B + i) = mt (B + i)) :
    (mm cfg i).eval E mt' = (mm cfg i).eval E mt := by
  rw [em F hB i hi, em F hB i hi, h]
theorem ht_markT (I : Inv E.W B g m mt cs j) {A : ℕ} (hA : mt (B + 36) = A) (hApw : A < g.pw)
    (hAv : A < g.vsize) (hf0 : mt (g.flag A) = 0) (hcj : mt (B + 33) < j) :
    HT E (markT cfg) mt 60 (fun mt' => mt' (B + 36) = A ∧ mt' (g.S + A) = mt (g.S + A) ∧
      mt' (g.flag A) = 1 ∧
      Inv E.W B g m mt' ⟨cs.pc, cs.regs, Function.update cs.mem A (mt (g.S + A))⟩ j) := by
  have hc := cnt_lt I.touched hApw hf0
  have htop := F.top
  have hdisj := F.disj
  have hW1 : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by have := F.Wpos; omega)
  have hAl : A < 2 ^ E.W := by omega
  set cnt := mt (B + 33) with hcnt
  have hfA : ∀ i < 64, B + i ≠ g.flag A := fun i hi =>
    (F.rne (by simp only [Cfg.flag]; omega) (by simp only [Cfg.flag]; omega) hi).symm
  have hlc : ∀ i < 64, B + i ≠ g.lst cnt := fun i hi =>
    (F.rne (by simp only [Cfg.lst]; omega) (by simp only [Cfg.lst]; omega) hi).symm
  have v2 := emc F hB I 2 (by omega) F.m2 (show g.S < 2 ^ E.W by omega)
  have v11 := emc F hB I 11 (by omega) F.m11 (show g.vsize < 2 ^ E.W by omega)
  have v3 := emc F hB I 3 (by omega) F.m3 (show g.pw < 2 ^ E.W by omega)
  have v36 := emv F hB (mt' := mt) 36 (by omega) hA hAl
  have v33 := emv F hB (mt' := mt) 33 (by omega) rfl (show cnt < 2 ^ E.W by omega)
  set m1 := Function.update mt (g.flag A) 1 with hm1
  set m2 := Function.update m1 (g.lst cnt) A with hm2
  have c1 : ∀ i < 64, m1 (B + i) = mt (B + i) := fun i hi => Function.update_of_ne (hfA i hi) _ _
  have c2 : ∀ i < 64, m2 (B + i) = mt (B + i) := fun i hi =>
    (Function.update_of_ne (hlc i hi) _ _).trans (c1 i hi)
  have s1 : HT E (.store (flagE cfg) (.c 1)) mt _ (fun m' => m' = m1) :=
    ht_st (by simp [flagE, Ex.depth]) (by simp [Ex.depth])
      (by simp only [flagE, eA, Ex.eval]
          rw [v2, v11, v36, Nat.mod_eq_of_lt (show g.S + g.vsize < 2 ^ E.W by omega),
            Nat.mod_eq_of_lt (show g.S + g.vsize + A < 2 ^ E.W by omega)]; rfl) (ev_c hW1)
  have s2 : HT E (.store (lstE cfg) (eA cfg)) m1 _ (fun m' => m' = m2) :=
    ht_st (by simp [lstE, Ex.depth]) (by simp)
      (by simp only [lstE, Ex.eval]
          rw [mm_congr F hB (by omega) (c1 2 (by omega)), mm_congr F hB (by omega) (c1 11 (by omega)),
            mm_congr F hB (by omega) (c1 3 (by omega)), mm_congr F hB (by omega) (c1 33 (by omega)),
            v2, v11, v3, v33, Nat.mod_eq_of_lt (show g.S + g.vsize < 2 ^ E.W by omega),
            Nat.mod_eq_of_lt (show g.S + g.vsize + g.pw < 2 ^ E.W by omega),
            Nat.mod_eq_of_lt (show g.S + g.vsize + g.pw + cnt < 2 ^ E.W by omega)]; rfl)
      (by rw [eA, mm_congr F hB (by omega) (c1 36 (by omega)), v36])
  have s3 : HT E (.store (cell cfg 33) (.add (mm cfg 33) (.c 1))) m2 _
      (fun m' => m' = Function.update m2 (B + 33) (cnt + 1)) :=
    ht_st (by simp) (by simp [Ex.depth]) (ec F hB 33 (by omega))
      (by simp only [Ex.eval]
          rw [mm_congr F hB (by omega) (c2 33 (by omega)), v33, Nat.mod_eq_of_lt hW1,
            Nat.mod_eq_of_lt (show cnt + 1 < 2 ^ E.W by omega)])
  have s3' : ∀ m', m' = m2 → HT E (.store (cell cfg 33) (.add (mm cfg 33) (.c 1))) m' 12
      (fun mt' => mt' (B + 36) = A ∧ mt' (g.S + A) = mt (g.S + A) ∧ mt' (g.flag A) = 1 ∧
        Inv E.W B g m mt' ⟨cs.pc, cs.regs, Function.update cs.mem A (mt (g.S + A))⟩ j) := by
    rintro _ rfl
    refine ht_mono s3 (by simp [Ex.size]) (fun _ h3 => ?_)
    subst h3
    have hfl : g.flag A ≠ g.lst cnt := by simp only [Cfg.flag, Cfg.lst]; omega
    have hSf : g.S + A ≠ g.flag A := by simp only [Cfg.flag]; omega
    have hSl : g.S + A ≠ g.lst cnt := by simp only [Cfg.lst]; omega
    refine ⟨?_, ?_, ?_, inv_mark I F hApw hAv hf0 hcj⟩
    · rw [Function.update_of_ne (by omega), c2 36 (by omega), hA]
    · rw [Function.update_of_ne (by rcases hdisj with h | h <;> omega), hm2,
        Function.update_of_ne hSl, hm1, Function.update_of_ne hSf]
    · rw [Function.update_of_ne (hfA 33 (by omega)).symm, hm2, Function.update_of_ne hfl, hm1]
      simp
  have s23 := ht_seq s2 s3'
  have s123 := ht_seq s1 (fun m' (h : m' = m1) => by subst h; exact s23)
  exact ht_mono s123 (by simp [Ex.size, flagE, lstE]) (fun _ h => h)
theorem ht_unpack (I : Inv E.W B g m mt cs j) {A : ℕ} (hA : mt (B + 36) = A) (hApw : A < g.pw) :
    HT E (unpackSt cfg) mt 200 (fun mt' => Inv E.W B g m mt' cs j ∧
      (∀ x, (x < B + 37 ∨ B + 42 ≤ x) → mt' x = mt x) ∧ mt' (B + 41) = unpackW E.W mt g A) := by
  have htop := F.top
  have hbo := F.bo
  have hW3 := F.Wpos
  have hWl := F.W_lt
  have hwcW := F.wcW
  have hWc := F.wcW'
  have hW1 : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by omega)
  have hAW : A * g.Wc + g.Wc ≤ g.pw * g.Wc := by
    have := Nat.mul_le_mul_right g.Wc (show A + 1 ≤ g.pw by omega)
    rw [Nat.add_mul, one_mul] at this; exact this
  have hAl : A < 2 ^ E.W := by omega
  have hMb := F.mb
  set p := g.bo + A * g.Wc with hp
  set q := p / E.W with hq
  set r := p % E.W with hr
  set nb := nbOf g A with hnb
  have hpl : p < 2 ^ E.W := by omega
  have hqb : q ≤ (g.bo + g.pw * g.Wc) / E.W := Nat.div_le_div_right (by omega)
  have hqS := F.pay_lt hqb
  have hrW : r < E.W := Nat.mod_lt _ (by omega)
  have hnbW : nb < E.W := by have := nbOf_le g A; omega
  have v0 := emc F hB I 0 (by omega) (by simpa using F.m0) hWc
  have v4 := emc F hB I 4 (by omega) F.m4 (show g.bo < 2 ^ E.W by omega)
  have v5 := emc F hB I 5 (by omega) F.m5 (show g.Mb < 2 ^ E.W by omega)
  have v12 := emc F hB I 12 (by omega) F.m12 hWl
  have v36 := emv F hB (mt' := mt) 36 (by omega) hA hAl
  have vaw : ∀ mt' : ℕ → ℕ, (∀ i < 64, i ≠ 37 → i ≠ 38 → i ≠ 39 → i ≠ 40 → i ≠ 41 →
      mt' (B + i) = mt (B + i)) → (aWcE cfg).eval E mt' = A * g.Wc := by
    intro mt' h
    simp only [aWcE, eA, Ex.eval]
    rw [mm_congr F hB (by omega) (h 36 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)),
      mm_congr F hB (by omega) (h 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)),
      v36, v0, Nat.mod_eq_of_lt (by omega)]
  set m1 := Function.update mt (B + 37) p with hm1
  set m2 := Function.update m1 (B + 38) q with hm2
  set m3 := Function.update m2 (B + 39) r with hm3
  set m4 := Function.update m3 (B + 40) nb with hm4
  have c4 : ∀ x, (x < B + 37 ∨ B + 41 ≤ x) → m4 x = mt x := by
    intro x hx
    rw [hm4, hm3, hm2, hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have c3 : ∀ x, (x < B + 37 ∨ B + 40 ≤ x) → m3 x = mt x := by
    intro x hx
    rw [hm3, hm2, hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have cc : ∀ (mt' : ℕ → ℕ) (k : ℕ), (∀ x, (x < B + 37 ∨ B + k ≤ x) → mt' x = mt x) → k ≤ 42 →
      ∀ i < 64, i ≠ 37 → i ≠ 38 → i ≠ 39 → i ≠ 40 → i ≠ 41 → mt' (B + i) = mt (B + i) := by
    intro mt' k h hk i hi h1 h2 h3 h4 h5; exact h _ (by omega)
  have I1 : Inv E.W B g m m1 cs j := inv_scr I F (by omega) (by omega) p
  have I2 : Inv E.W B g m m2 cs j := inv_scr I1 F (by omega) (by omega) q
  have I3 : Inv E.W B g m m3 cs j := inv_scr I2 F (by omega) (by omega) r
  have I4 : Inv E.W B g m m4 cs j := inv_scr I3 F (by omega) (by omega) nb
  have v1_37 : (mm cfg 37).eval E m1 = p := emv F hB 37 (by omega) (by simp [hm1]) hpl
  have v2_37 : (mm cfg 37).eval E m2 = p := emv F hB 37 (by omega) (by simp [hm2, hm1]) hpl
  have s1 : HT E (.store (cell cfg 37) (.add (mm cfg 4) (aWcE cfg))) mt _ (fun m' => m' = m1) :=
    ht_st (by simp) (by simp [aWcE, Ex.depth]) (ec F hB 37 (by omega))
      (by simp only [Ex.eval]; rw [v4, vaw mt (fun i _ _ _ _ _ _ => rfl), Nat.mod_eq_of_lt hpl])
  have s2 : HT E (.store (cell cfg 38) (.div (mm cfg 37) (mm cfg 12))) m1 _ (fun m' => m' = m2) :=
    ht_st (by simp) (by simp [Ex.depth]) (ec F hB 38 (by omega))
      (by simp only [Ex.eval]
          rw [v1_37, mm_congr F hB (by omega) (show m1 (B + 12) = mt (B + 12) by simp [hm1]), v12,
            Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hpl)])
  have s3 : HT E (.store (cell cfg 39) (.mod (mm cfg 37) (mm cfg 12))) m2 _ (fun m' => m' = m3) :=
    ht_st (by simp) (by simp [Ex.depth]) (ec F hB 39 (by omega))
      (by simp only [Ex.eval]
          rw [v2_37, mm_congr F hB (by omega) (show m2 (B + 12) = mt (B + 12) by simp [hm2, hm1]),
            v12, Nat.mod_eq_of_lt (by omega)])
  have c3i := cc m3 40 c3 (by omega)
  have v3_5 : (mm cfg 5).eval E m3 = g.Mb := by
    rw [mm_congr F hB (by omega) (c3i 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), v5]
  have v3_0 : (mm cfg 0).eval E m3 = g.Wc := by
    rw [mm_congr F hB (by omega) (c3i 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), v0]
  have vaw3 := vaw m3 c3i
  have s4 : HT E (.ite (.lt (mm cfg 5) (.add (aWcE cfg) (mm cfg 0)))
          (.ite (.lt (aWcE cfg) (mm cfg 5))
            (.store (cell cfg 40) (.sub (mm cfg 5) (aWcE cfg)))
            (.store (cell cfg 40) (.c 0)))
          (.store (cell cfg 40) (mm cfg 0))) m3 90 (fun m' => m' = m4) := by
    refine ht_mono (ht_ite (by simp [aWcE, Ex.depth]) (fun h1 => ht_ite (by simp [aWcE, Ex.depth])
      (fun h2 => ht_st (by simp) (by simp [aWcE, Ex.depth]) (ec F hB 40 (by omega)) ?_)
      (fun h2 => ht_st (by simp) (by simp [Ex.depth]) (ec F hB 40 (by omega)) ?_))
      (fun h1 => ht_st (by simp) (by simp [Ex.depth]) (ec F hB 40 (by omega)) ?_))
      (by simp [Ex.size, aWcE]) (fun _ h => h)
    all_goals simp only [Ex.eval, v3_5, v3_0, vaw3] at h1 ⊢
    all_goals rw [Nat.mod_eq_of_lt (show A * g.Wc + g.Wc < 2 ^ E.W by omega)] at h1
    · simp only [Ex.eval, v3_5, vaw3] at h2
      have h1' : g.Mb < A * g.Wc + g.Wc := by by_contra hc; simp [hc] at h1
      have h2' : A * g.Wc < g.Mb := by by_contra hc; simp [hc] at h2
      rw [show g.Mb + 2 ^ E.W - A * g.Wc = (g.Mb - A * g.Wc) + 2 ^ E.W by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      simp only [hnb, nbOf, if_pos h1', if_pos h2']
    · simp only [Ex.eval, v3_5, vaw3] at h2
      have h1' : g.Mb < A * g.Wc + g.Wc := by by_contra hc; simp [hc] at h1
      have h2' : ¬ A * g.Wc < g.Mb := by intro hc; simp [hc] at h2; omega
      rw [Nat.zero_mod]
      simp only [hnb, nbOf, if_pos h1', if_neg h2']
    · have h1' : ¬ g.Mb < A * g.Wc + g.Wc := by intro hc; simp [hc] at h1; omega
      simp only [hnb, nbOf, if_neg h1']
  have c4i := cc m4 41 c4 (by omega)
  have hq1 : q + 1 < 2 ^ E.W := by omega
  have hpow : 2 ^ nb < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) hnbW
  have hdvd : 2 ^ nb ∣ 2 ^ E.W := Nat.pow_dvd_pow 2 hnbW.le
  have s5 : ∀ m', m' = m4 → HT E (.store (cell cfg 41) (.mod (rawE cfg) (.shl (.c 1) (mm cfg 40))))
      m' 50 (fun mt' => Inv E.W B g m mt' cs j ∧
        (∀ x, (x < B + 37 ∨ B + 42 ≤ x) → mt' x = mt x) ∧ mt' (B + 41) = unpackW E.W mt g A) := by
    rintro _ rfl
    have v38 : (mm cfg 38).eval E m4 = q := emv F hB 38 (by omega) (by simp [hm4, hm3, hm2]) (by omega)
    have v39 : (mm cfg 39).eval E m4 = r := emv F hB 39 (by omega) (by simp [hm4, hm3]) (by omega)
    have v40 : (mm cfg 40).eval E m4 = nb := emv F hB 40 (by omega) (by simp [hm4]) (by omega)
    have v12' : (mm cfg 12).eval E m4 = E.W := by
      rw [mm_congr F hB (by omega) (c4i 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)), v12]
    refine ht_mono (ht_st (by simp) (by simp [rawE, Ex.depth]) (ec F hB 41 (by omega)) rfl)
      (by simp [Ex.size, rawE]) (fun _ h => ?_)
    subst h
    refine ⟨inv_scr I4 F (by omega) (by omega) _, ?_, ?_⟩
    · intro x hx
      rw [Function.update_of_ne (by omega)]; exact c4 x (by omega)
    · rw [Function.update_self]
      simp only [rawE, Ex.eval, v38, v39, v40, v12']
      rw [Nat.mod_eq_of_lt (show q + 1 % 2 ^ E.W < 2 ^ E.W by rw [Nat.mod_eq_of_lt hW1]; omega),
        Nat.mod_eq_of_lt hW1, one_mul, Nat.mod_eq_of_lt hpow,
        show E.W + 2 ^ E.W - r = (E.W - r) + 2 ^ E.W by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show E.W - r < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show m4 q % 2 ^ E.W / 2 ^ r < 2 ^ E.W from
          lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by positivity))),
        Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) hpow)]
      rw [hq, hr, hp, unpack_eval E.W m4 g A (by omega)]
      refine unpackW_congr F (fun x hx => ?_) hApw
      have := F.pay_lt hx; exact c4 x (by omega)
  have s45 := ht_seq s4 s5
  have s345 := ht_seq s3 (fun m' (h : m' = m3) => by subst h; exact s45)
  have s2345 := ht_seq s2 (fun m' (h : m' = m2) => by subst h; exact s345)
  have s12345 := ht_seq s1 (fun m' (h : m' = m1) => by subst h; exact s2345)
  exact ht_mono s12345 (by simp [Ex.size, aWcE]) (fun _ h => h)
theorem ev_flagE (I : Inv E.W B g m mt cs j) {A : ℕ} (hA : mt (B + 36) = A) (hApw : A < g.pw) :
    (flagE cfg).eval E mt = g.flag A := by
  have htop := F.top
  simp only [flagE, eA, Ex.eval]
  rw [emc F hB I 2 (by omega) F.m2 (show g.S < 2 ^ E.W by omega),
    emc F hB I 11 (by omega) F.m11 (show g.vsize < 2 ^ E.W by omega),
    emv F hB 36 (by omega) hA (show A < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show g.S + g.vsize < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show g.S + g.vsize + A < 2 ^ E.W by omega)]; rfl
theorem ht_mat (I : Inv E.W B g m mt cs j) {A : ℕ} (hA : mt (B + 36) = A) (hApw : A < g.pw)
    (hAv : A < g.vsize) (hf0 : mt (g.flag A) = 0) (hcj : mt (B + 33) < j) :
    HT E (materialize cfg) mt 300 (fun mt' => mt' (B + 36) = A ∧ mt' (g.S + A) = cs.mem A ∧
      Inv E.W B g m mt' cs j) := by
  have htop := F.top
  have hdisj := F.disj
  have hu : unpackW E.W mt g A = cs.mem A := by
    rw [← I.vv A hAv]; unfold VV; rw [if_pos ⟨hApw, hf0⟩]
  have hul : unpackW E.W mt g A < 2 ^ E.W :=
    lt_trans (unpackW_lt _ _ _ _ (by have := F.wcW; omega)) F.wc_lt
  refine ht_seq (K2 := 100) (ht_unpack F hB I hA hApw) (fun m5 h5 => ?_)
  obtain ⟨I5, f5, u5⟩ := h5
  have hSA : ∀ i < 64, B + i ≠ g.S + A := fun i hi => (F.rne (by omega) (by omega) hi).symm
  have hfl5 : m5 (g.flag A) = 0 := by
    rw [f5 _ (by simp only [Cfg.flag]; rcases hdisj with h | h <;> omega)]; exact hf0
  have st : HT E (.store (.add (mm cfg 2) (eA cfg)) (mm cfg 41)) m5 _
      (fun m' => m' = Function.update m5 (g.S + A) (unpackW E.W mt g A)) :=
    ht_st (by simp [Ex.depth]) (by simp)
      (by simp only [eA, Ex.eval]
          rw [emc F hB I5 2 (by omega) F.m2 (show g.S < 2 ^ E.W by omega),
            emv F hB 36 (by omega) (by rw [f5 _ (by omega)]; exact hA) (show A < 2 ^ E.W by omega),
            Nat.mod_eq_of_lt (show g.S + A < 2 ^ E.W by omega)])
      (emv F hB 41 (by omega) u5 hul)
  refine ht_mono (ht_seq (K2 := 60) st (fun m6 h6 => ?_)) (by simp [Ex.size]) (fun _ h => h)
  subst h6
  have I6 := inv_mat I5 F (v := unpackW E.W mt g A) hAv hApw hfl5
  have h36 : Function.update m5 (g.S + A) (unpackW E.W mt g A) (B + 36) = A := by
    rw [Function.update_of_ne (hSA 36 (by omega)), f5 _ (by omega)]; exact hA
  have h33 : Function.update m5 (g.S + A) (unpackW E.W mt g A) (B + 33) < j := by
    rw [Function.update_of_ne (hSA 33 (by omega)), f5 _ (by omega)]; exact hcj
  have hfl6 : Function.update m5 (g.S + A) (unpackW E.W mt g A) (g.flag A) = 0 := by
    rw [Function.update_of_ne (by simp only [Cfg.flag]; omega)]; exact hfl5
  refine ht_mono (ht_markT F hB I6 h36 hApw hAv hfl6 h33) (le_refl _) (fun m7 h7 => ?_)
  obtain ⟨a1, a2, -, a4⟩ := h7
  rw [Function.update_self] at a2 a4
  refine ⟨a1, by rw [a2, hu], a4.congr_cs rfl ?_⟩
  simp only
  rw [hu, Function.update_eq_self]
theorem ht_touchLoad (I : Inv E.W B g m mt cs j) {A : ℕ} (hA : mt (B + 36) = A)
    (hAv : A < g.vsize) (hcj : mt (B + 33) < j) :
    HT E (touchLoad cfg) mt 400 (fun mt' => mt' (B + 36) = A ∧ mt' (g.S + A) = cs.mem A ∧
      Inv E.W B g m mt' cs j) := by
  have htop := F.top
  have hW1 : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by have := F.Wpos; omega)
  have hskip : (A < g.pw → mt (g.flag A) ≠ 0) →
      HT E .skip mt 0 (fun mt' => mt' (B + 36) = A ∧ mt' (g.S + A) = cs.mem A ∧
        Inv E.W B g m mt' cs j) := by
    intro hfl
    refine ht_skip ⟨hA, ?_, I⟩
    rw [← I.vv A hAv]; unfold VV
    by_cases hp : A < g.pw
    · rw [if_neg (by simp [hfl hp])]
    · rw [if_neg (by simp [hp])]
  have hc1 : (Ex.lt (eA cfg) (mm cfg 3)).eval E mt = if A < g.pw then 1 else 0 := by
    simp only [Ex.eval, eA, emv F hB 36 (by omega) hA (show A < 2 ^ E.W by omega),
      emc F hB I 3 (by omega) F.m3 (show g.pw < 2 ^ E.W by omega)]
    split_ifs <;> simp [Nat.mod_eq_of_lt hW1]
  refine ht_mono (ht_ite (K1 := 330) (K2 := 0) (by simp [Ex.depth]) (fun h1 => ?_) (fun h1 => ?_))
    (by simp [Ex.size]) (fun _ h => h)
  · have hp : A < g.pw := by rw [hc1] at h1; by_contra hc; simp [hc] at h1
    have hfle := flag_le1 I.touched hp
    have hc2 : (Ex.lt (.m (flagE cfg)) (.c 1)).eval E mt = if mt (g.flag A) < 1 then 1 else 0 := by
      simp only [Ex.eval, ev_flagE F hB I hA hp,
        Nat.mod_eq_of_lt (show mt (g.flag A) < 2 ^ E.W by omega), Nat.mod_eq_of_lt hW1]
      split_ifs <;> simp [Nat.mod_eq_of_lt hW1]
    refine ht_mono (ht_ite (K1 := 300) (K2 := 0) (by simp [flagE, Ex.depth]) (fun h2 => ?_)
      (fun h2 => hskip ?_)) (by simp [Ex.size, flagE]) (fun _ h => h)
    · have h0 : mt (g.flag A) = 0 := by rw [hc2] at h2; by_contra hc; simp at h2; omega
      exact ht_mat F hB I hA hp hAv h0 hcj
    · intro _ h0; rw [hc2, h0] at h2; simp at h2
  · exact hskip (fun hp => by rw [hc1, if_pos hp] at h1; simp [Nat.mod_eq_of_lt hW1] at h1)
theorem ht_touchStore (I : Inv E.W B g m mt cs j) {A : ℕ} (hA : mt (B + 36) = A)
    (hAv : A < g.vsize) (hcj : mt (B + 33) < j) :
    HT E (touchStore cfg) mt 200 (fun mt' => mt' (B + 36) = A ∧ (A < g.pw → mt' (g.flag A) ≠ 0) ∧
      ∃ mem' : ℕ → ℕ, (∀ x, x ≠ A → mem' x = cs.mem x) ∧
        Inv E.W B g m mt' ⟨cs.pc, cs.regs, mem'⟩ j) := by
  have htop := F.top
  have hW1 : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by have := F.Wpos; omega)
  have hskip : (A < g.pw → mt (g.flag A) ≠ 0) →
      HT E .skip mt 0 (fun mt' => mt' (B + 36) = A ∧ (A < g.pw → mt' (g.flag A) ≠ 0) ∧
        ∃ mem' : ℕ → ℕ, (∀ x, x ≠ A → mem' x = cs.mem x) ∧
          Inv E.W B g m mt' ⟨cs.pc, cs.regs, mem'⟩ j) := by
    intro hfl
    exact ht_skip ⟨hA, hfl, cs.mem, fun _ _ => rfl, I.congr_cs rfl rfl⟩
  have hc1 : (Ex.lt (eA cfg) (mm cfg 3)).eval E mt = if A < g.pw then 1 else 0 := by
    simp only [Ex.eval, eA, emv F hB 36 (by omega) hA (show A < 2 ^ E.W by omega),
      emc F hB I 3 (by omega) F.m3 (show g.pw < 2 ^ E.W by omega)]
    split_ifs <;> simp [Nat.mod_eq_of_lt hW1]
  refine ht_mono (ht_ite (K1 := 90) (K2 := 0) (by simp [Ex.depth]) (fun h1 => ?_) (fun h1 => ?_))
    (by simp [Ex.size]) (fun _ h => h)
  · have hp : A < g.pw := by rw [hc1] at h1; by_contra hc; simp [hc] at h1
    have hfle := flag_le1 I.touched hp
    have hc2 : (Ex.lt (.m (flagE cfg)) (.c 1)).eval E mt = if mt (g.flag A) < 1 then 1 else 0 := by
      simp only [Ex.eval, ev_flagE F hB I hA hp,
        Nat.mod_eq_of_lt (show mt (g.flag A) < 2 ^ E.W by omega), Nat.mod_eq_of_lt hW1]
      split_ifs <;> simp [Nat.mod_eq_of_lt hW1]
    refine ht_mono (ht_ite (K1 := 60) (K2 := 0) (by simp [flagE, Ex.depth]) (fun h2 => ?_)
      (fun h2 => hskip ?_)) (by simp [Ex.size, flagE]) (fun _ h => h)
    · have h0 : mt (g.flag A) = 0 := by rw [hc2] at h2; by_contra hc; simp at h2; omega
      refine ht_mono (ht_markT F hB I hA hp hAv h0 hcj) (le_refl _) (fun m' h => ?_)
      obtain ⟨a1, -, a3, a4⟩ := h
      refine ⟨a1, fun _ => by rw [a3]; simp, _, fun x hx => Function.update_of_ne hx _ _, a4⟩
    · intro _ h0; rw [hc2, h0] at h2; simp at h2
  · exact hskip (fun hp => by rw [hc1, if_pos hp] at h1; simp [Nat.mod_eq_of_lt hW1] at h1)
theorem ht_load {P : Program} {Ec : RAMEnv} (hag : EmuAgree E Ec g) (I : Inv E.W B g m mt cs j)
    (hj : j < g.fuel) {d a : Fin 16} (hins : P[cs.pc]? = some (.load d a)) :
    HT E (body cfg (.load d a)) mt 500 (fun mt' => Inv E.W B g m mt' (step P Ec cs) (j + 1)) := by
  have hW : Ec.W = g.Wc := hag.1
  have htop := F.top
  have hra := I.regsle a
  have hvs := F.vs
  refine ht_mono (ht_seq (K2 := 433) (ht_decF F hB I hj) (fun m1 h1 => ?_)) (by norm_num)
    (fun _ h => h)
  obtain ⟨I1, h133⟩ := h1
  have hcj1 : m1 (B + 33) < j + 1 := by rw [h133]; have := I.cntj; omega
  refine ht_mono (ht_seq (K2 := 423) (P1 := fun m2 => m2 = Function.update m1 (B + 36) (cs.regs a))
    (ht_st (by simp) (by simp) (ec F hB 36 (by omega)) (ev_reg F hB I1 a)) (fun m2 h2 => ?_))
    (by simp) (fun _ h => h)
  subst h2
  have I2 := inv_scr I1 F (i := 36) (by omega) (by omega) (cs.regs a)
  refine ht_mono (ht_seq (K2 := 23) (ht_touchLoad F hB I2 (A := cs.regs a) (by simp) (by omega)
    (by rw [Function.update_of_ne (by omega)]; exact hcj1)) (fun m3 h3 => ?_)) (by norm_num)
    (fun _ h => h)
  obtain ⟨a1, a2, I3⟩ := h3
  refine ht_mono (ht_setReg F hB I3 d _ (by simp [Ex.depth]) (cs.mem (cs.regs a) % 2 ^ g.Wc) ?_
    (by simp [step, hins, hW]) (by simp [step, hins])) (by simp [Ex.size]) (fun _ h => h)
  simp only [Ex.eval, eA]
  rw [emc F hB I3 2 (by omega) F.m2 (show g.S < 2 ^ E.W by omega),
    emv F hB 36 (by omega) a1 (show cs.regs a < 2 ^ E.W by have := F.wc_lt; omega),
    Nat.mod_eq_of_lt (show g.S + cs.regs a < 2 ^ E.W by omega), a2, Nat.mod_mod_of_dvd _ F.dvd]
theorem ht_storeB {P : Program} {Ec : RAMEnv} (I : Inv E.W B g m mt cs j)
    (hj : j < g.fuel) {a v : Fin 16} (hins : P[cs.pc]? = some (.store a v)) :
    HT E (body cfg (.store a v)) mt 500 (fun mt' => Inv E.W B g m mt' (step P Ec cs) (j + 1)) := by
  have htop := F.top
  have hra := I.regsle a
  have hvs := F.vs
  refine ht_mono (ht_seq (K2 := 227) (ht_decF F hB I hj) (fun m1 h1 => ?_)) (by norm_num)
    (fun _ h => h)
  obtain ⟨I1, h133⟩ := h1
  have hcj1 : m1 (B + 33) < j + 1 := by rw [h133]; have := I.cntj; omega
  refine ht_mono (ht_seq (K2 := 217) (P1 := fun m2 => m2 = Function.update m1 (B + 36) (cs.regs a))
    (ht_st (by simp) (by simp) (ec F hB 36 (by omega)) (ev_reg F hB I1 a)) (fun m2 h2 => ?_))
    (by simp) (fun _ h => h)
  subst h2
  have I2 := inv_scr I1 F (i := 36) (by omega) (by omega) (cs.regs a)
  refine ht_mono (ht_seq (K2 := 17) (ht_touchStore F hB I2 (A := cs.regs a) (by simp) (by omega)
    (by rw [Function.update_of_ne (by omega)]; exact hcj1)) (fun m3 h3 => ?_)) (by norm_num)
    (fun _ h => h)
  obtain ⟨a1, a2, mem', hmem', I3⟩ := h3
  refine ht_mono (ht_st (by simp [Ex.depth]) (by simp) (x := g.S + cs.regs a) (y := cs.regs v) ?_
    (ev_reg F hB I3 v)) (by simp [Ex.size]) (fun m4 h4 => ?_)
  · simp only [Ex.eval, eA]
    rw [emc F hB I3 2 (by omega) F.m2 (show g.S < 2 ^ E.W by omega),
      emv F hB 36 (by omega) a1 (show cs.regs a < 2 ^ E.W by have := F.wc_lt; omega),
      Nat.mod_eq_of_lt (show g.S + cs.regs a < 2 ^ E.W by omega)]
  · subst h4
    refine Inv.congr_cs (cs' := step P Ec cs) (inv_store I3 F (by omega) a2) (by simp [step, hins]) ?_
    simp only [step, hins]
    funext x
    by_cases hx : x = cs.regs a
    · subst hx; simp
    · simp [Function.update_of_ne hx, hmem' x hx]
theorem body_full {P : Program} {Ec : RAMEnv} (hag : EmuAgree E Ec g)
    (I : Inv E.W B g m mt cs j) (hj : j < g.fuel) {ins : Instr} (hins : P[cs.pc]? = some ins)
    (hnh : ins ≠ .halt) :
    HT E (body cfg ins) mt 500 (fun mt' => Inv E.W B g m mt' (step P Ec cs) (j + 1)) := by
  cases ins with
  | load d a => exact ht_load F hB hag I hj hins
  | store a v => exact ht_storeB F hB I hj hins
  | _ => exact ht_mono (body_ok F hB hag I hj hins hnh (by intros; contradiction)
      (by intros; contradiction)) (by norm_num) (fun _ h => h)
theorem fuel_chk {Ph : Program} {st : RAMState} {FO : ℕ} (hc : CodeAt Ph st.pc (fuelChk cfg FO))
    (I : Inv E.W B g m mt cs j) (hm : st.mem = mt) :
    ((step Ph E)^[6] st).mem = mt ∧
    ((step Ph E)^[6] st).pc = if j = g.fuel then FO else st.pc + 6 := by
  obtain ⟨h1, h2, h3⟩ := cond_run Ph E (mm cfg 34) st (by simp) hc.left
  simp only [mm_size] at h1 h2 h3
  have hj := hc.right
  simp only [Ex.compile_length, mm_size] at hj
  rw [← h1] at hj
  have hs := step_jz (E := E) hj.single
  have hf : g.fuel - j < 2 ^ E.W := by have := F.fuel; omega
  rw [hm, em F hB 34 (by omega), I.fuel, Nat.mod_eq_of_lt hf] at h3
  have hjl := I.jle
  rw [show (step Ph E)^[6] st = step Ph E ((step Ph E)^[5] st) from
    Function.iterate_succ_apply' _ 5 _, hs, h3]
  refine ⟨h2.trans hm, ?_⟩
  simp only
  by_cases hjf : j = g.fuel
  · rw [if_pos (by omega), if_pos hjf]
  · rw [if_neg (by omega), if_neg hjf, h1]
theorem tail_ok {Ph P : Program} {Ec : RAMEnv} {base : ℕ} {s7 : RAMState} {mt' : ℕ → ℕ}
    {ins : Instr} (hins : P[cs.pc]? = some ins) (hnh : ins ≠ .halt)
    (hc : CodeAt Ph s7.pc (tail cfg (BA P base) cs.pc ins)) (hm : s7.mem = mt')
    (I' : Inv E.W B g m mt' (step P Ec cs) (j + 1)) :
    ∃ n ≤ 7, ((step Ph E)^[n] s7).pc = BA P base (step P Ec cs).pc ∧
      ((step Ph E)^[n] s7).mem = mt' := by
  cases ins with
  | halt => exact absurd rfl hnh
  | jz r t =>
    have hreg : (step P Ec cs).regs = cs.regs := by simp [step, hins]
    have hpc : (step P Ec cs).pc = if cs.regs r = 0 then t else cs.pc + 1 := by simp [step, hins]
    have hc : CodeAt Ph s7.pc ((regE cfg r).compile 0 ++ [.jz (R 0) (BA P base t)] ++
        [.jmp (BA P base (cs.pc + 1))]) := by rw [List.append_assoc]; exact hc
    have e6' : (step Ph E)^[6] s7 = step Ph E ((step Ph E)^[5] s7) :=
      Function.iterate_succ_apply' _ 5 _
    have e7' : (step Ph E)^[7] s7 = step Ph E ((step Ph E)^[6] s7) :=
      Function.iterate_succ_apply' _ 6 _
    obtain ⟨h1, h2, h3⟩ := cond_run Ph E (regE cfg r) s7 (by simp) hc.left.left
    simp only [regE_size] at h1 h2 h3
    rw [hm, ev_reg F hB I', hreg] at h3
    have hj := hc.left.right
    simp only [Ex.compile_length, regE_size] at hj
    rw [← h1] at hj
    have hs := step_jz (E := E) hj.single
    by_cases hz : cs.regs r = 0
    · refine ⟨6, by norm_num, ?_, ?_⟩
      · rw [e6', hs, h3, hpc, if_pos hz, if_pos hz]
      · rw [e6', hs, h2, hm]
    · have hjm := hc.right
      simp only [List.length_append, Ex.compile_length, regE_size, List.length_singleton] at hjm
      have e6 : (step Ph E)^[6] s7 = ⟨s7.pc + 5 + 1, ((step Ph E)^[5] s7).regs, mt'⟩ := by
        rw [e6', hs, h3, if_neg hz, h1, h2, hm]
      rw [show s7.pc + (5 + 1) = ((step Ph E)^[6] s7).pc by rw [e6]] at hjm
      have hs2 := step_jmp (E := E) hjm.single
      refine ⟨7, le_refl _, ?_, ?_⟩
      · rw [e7', hs2, hpc, if_neg hz]
      · rw [e7', hs2, e6]
  | jmp t =>
    have hs := step_jmp (E := E) hc.single
    refine ⟨1, by norm_num, ?_, ?_⟩
    · simp only [Function.iterate_one, hs]; simp [step, hins]
    · simp only [Function.iterate_one, hs]; exact hm
  | _ =>
    have hs := step_jmp (E := E) hc.single
    refine ⟨1, by norm_num, ?_, ?_⟩
    · simp only [Function.iterate_one, hs]; simp [step, hins]
    · simp only [Function.iterate_one, hs]; exact hm
theorem block_ok {Ph P : Program} {Ec : RAMEnv} {base : ℕ}
    (hcode : CodeAt Ph base (code P cfg base)) (hag : EmuAgree E Ec g)
    (I : Inv E.W B g m mt cs j) {ins : Instr} (hins : P[cs.pc]? = some ins) (hnh : ins ≠ .halt)
    {st : RAMState} (hst : st.pc = BA P base cs.pc) (hm : st.mem = mt) :
    (j = g.fuel → ((step Ph E)^[6] st).pc = FOa P base ∧ ((step Ph E)^[6] st).mem = mt) ∧
    (j < g.fuel → ∃ n ≤ 520, ((step Ph E)^[n] st).pc = BA P base (step P Ec cs).pc ∧
      Inv E.W B g m ((step Ph E)^[n] st).mem (step P Ec cs) (j + 1)) := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hins
  have hgd : P.getD cs.pc .halt = ins := by rw [List.getD_eq_getElem?_getD, hins]; rfl
  have hb := at_block hcode cs.pc hlt
  rw [hgd, block_nh hnh, ← hst] at hb
  obtain ⟨f1, f2⟩ := fuel_chk F hB hb.left.left I hm
  constructor
  · intro hj; rw [if_pos hj] at f2; exact ⟨f2, f1⟩
  · intro hj
    rw [if_neg (by omega)] at f2
    have hbody := hb.left.right
    have hfl : (fuelChk cfg (FOa P base)).length = 6 := by simp [fuelChk, Ex.compile_length]
    rw [hfl, ← f2] at hbody
    obtain ⟨k, hk, hkp, hkI⟩ := ht_run (body_full F hB hag I hj hins hnh) hbody f1
    have htail := hb.right
    simp only [List.length_append, hfl, compile_len0] at htail
    rw [show st.pc + (6 + (body cfg ins).len G0 []) = ((step Ph E)^[k] ((step Ph E)^[6] st)).pc by
      rw [hkp, f2]; omega] at htail
    obtain ⟨n, hn, hnp, hnm⟩ := tail_ok F hB hins hnh htail rfl hkI
    refine ⟨n + (k + 6), by omega, ?_, ?_⟩
    · rw [← it_add, ← it_add, hnp]
    · rw [← it_add, ← it_add, hnm]; exact hkI
theorem stuck_ok {Ph P : Program} {Ec : RAMEnv} {base : ℕ}
    (hcode : CodeAt Ph base (code P cfg base)) (I : Inv E.W B g m mt cs j)
    (hins : P[cs.pc]? = none) {st : RAMState} (hst : st.pc = BA P base cs.pc) (hm : st.mem = mt) :
    (j = g.fuel → ((step Ph E)^[6] st).pc = FOa P base ∧ ((step Ph E)^[6] st).mem = mt) ∧
    (j < g.fuel → ∃ n ≤ 520, ((step Ph E)^[n] st).pc = BA P base (step P Ec cs).pc ∧
      Inv E.W B g m ((step Ph E)^[n] st).mem (step P Ec cs) (j + 1)) := by
  have hstep : step P Ec cs = cs := by simp [step, hins]
  have hlen : P.length ≤ cs.pc := List.getElem?_eq_none_iff.mp hins
  have hBA : BA P base cs.pc = STK P base := by simp [BA, STK, Nat.min_eq_right hlen]
  rw [hstep, hBA]
  rw [hBA] at hst
  have hb := at_stuck hcode
  rw [stuckCode, ← hst] at hb
  obtain ⟨f1, f2⟩ := fuel_chk F hB hb.left.left I hm
  constructor
  · intro hj; rw [if_pos hj] at f2; exact ⟨f2, f1⟩
  · intro hj
    rw [if_neg (by omega)] at f2
    have hbody := hb.left.right
    have hfl : (fuelChk cfg (FOa P base)).length = 6 := by simp [fuelChk, Ex.compile_length]
    rw [hfl, ← f2] at hbody
    obtain ⟨k, hk, hkp, hkI⟩ := ht_run (ht_decF1 F hB I hj) hbody f1
    have hj2 := hb.right
    simp only [List.length_append, hfl, compile_len0] at hj2
    rw [show st.pc + (6 + (decF cfg).len G0 []) = ((step Ph E)^[k] ((step Ph E)^[6] st)).pc by
      rw [hkp, f2]; omega] at hj2
    have hs := step_jmp (E := E) hj2.single
    refine ⟨1 + (k + 6), by have : k ≤ 12 := hk; omega, ?_, ?_⟩
    · rw [← it_add, ← it_add, Function.iterate_one, hs, hst]
    · rw [← it_add, ← it_add, Function.iterate_one, hs]; exact hkI
theorem any_ok {Ph P : Program} {Ec : RAMEnv} {base : ℕ}
    (hcode : CodeAt Ph base (code P cfg base)) (hag : EmuAgree E Ec g)
    (I : Inv E.W B g m mt cs j) (hnh : ¬ Halted P cs)
    {st : RAMState} (hst : st.pc = BA P base cs.pc) (hm : st.mem = mt) :
    (j = g.fuel → ((step Ph E)^[6] st).pc = FOa P base ∧ ((step Ph E)^[6] st).mem = mt) ∧
    (j < g.fuel → ∃ n ≤ 520, ((step Ph E)^[n] st).pc = BA P base (step P Ec cs).pc ∧
      Inv E.W B g m ((step Ph E)^[n] st).mem (step P Ec cs) (j + 1)) := by
  rw [halted_iff] at hnh
  cases h : P[cs.pc]? with
  | none => exact stuck_ok F hB hcode I h hst hm
  | some ins => exact block_ok F hB hcode hag I h (by rintro rfl; exact hnh h) hst hm
theorem halt_exit {Ph P : Program} {base : ℕ} (hcode : CodeAt Ph base (code P cfg base))
    (hins : P[cs.pc]? = some .halt) {st : RAMState} (hst : st.pc = BA P base cs.pc)
    (hm : st.mem = mt) :
    ∃ n ≤ 10, ((step Ph E)^[n] st).pc = ENDa P base ∧
      ((step Ph E)^[n] st).mem = Function.update mt (B + 32) 1 := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hins
  have hgd : P.getD cs.pc .halt = .halt := by rw [List.getD_eq_getElem?_getD, hins]; rfl
  have hb := at_block hcode cs.pc hlt
  rw [hgd, ← hst] at hb
  have hs := step_jmp (E := E) (CodeAt.single (a := st.pc) hb)
  have hx := at_hx hcode
  rw [show HXa P base = (step Ph E st).pc by rw [hs]] at hx
  have hW1 : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by have := F.Wpos; omega)
  obtain ⟨k, hk, hkp, hkm⟩ := ht_run (ht_st (E := E) (mt := mt) (a := cell cfg 32) (v := .c 1)
    (by simp) (by simp [Ex.depth]) (ec F hB 32 (by omega)) (ev_c hW1)) hx (by rw [hs, hm])
  refine ⟨k + 1, by simp [Ex.size] at hk; omega, ?_, ?_⟩
  · rw [← it_add, Function.iterate_one, hkp, hs]
    show HXa P base + (hxSt cfg).len G0 [] = ENDa P base
    rw [hx_len]; rfl
  · rw [← it_add, Function.iterate_one]; exact hkm
theorem fo_exit {Ph P : Program} {base : ℕ} (hcode : CodeAt Ph base (code P cfg base))
    {st : RAMState} (hst : st.pc = FOa P base) (hm : st.mem = mt) :
    ∃ n ≤ 10, ((step Ph E)^[n] st).pc = ENDa P base ∧
      ((step Ph E)^[n] st).mem = Function.update mt (B + 32) 0 := by
  have hx := at_fo hcode
  rw [← hst] at hx
  obtain ⟨k, hk, hkp, hkm⟩ := ht_run (ht_st (E := E) (mt := mt) (a := cell cfg 32) (v := .c 0)
    (by simp) (by simp [Ex.depth]) (ec F hB 32 (by omega)) (ev_c (by positivity))) hx.left hm
  have hj := hx.right
  rw [compile_len0, show (foSt cfg).len G0 [] = (St.store (cell cfg 32) (Ex.c 0)).len G0 [] from rfl,
    ← hkp] at hj
  have hs := step_jmp (E := E) hj.single
  refine ⟨1 + k, by simp [Ex.size] at hk; omega, ?_, ?_⟩
  · rw [← it_add, Function.iterate_one, hs]
  · rw [← it_add, Function.iterate_one, hs]; exact hkm
theorem main_loop {Ph P : Program} {Ec : RAMEnv} {base : ℕ}
    (hcode : CodeAt Ph base (code P cfg base)) (hag : EmuAgree E Ec g) (hg : g = readCfg m B) :
    ∀ d j (cs : RAMState) (mt : ℕ → ℕ) (st : RAMState) (acc : ℕ), g.fuel - j = d →
      Inv E.W B g m mt cs j → cs = (step P Ec)^[j] (childStart E.W m B) →
      (∀ i < j, ¬ Halted P ((step P Ec)^[i] (childStart E.W m B))) →
      st.pc = BA P base cs.pc → st.mem = mt → acc ≤ 1000 * j + 100 →
      ∃ n, ((step Ph E)^[n] st).pc = ENDa P base ∧
        EmuPost E.W Ec P B m ((step Ph E)^[n] st).mem (acc + n) := by
  subst hg
  have hhalt : ∀ j (cs : RAMState) (mt : ℕ → ℕ) (st : RAMState) (acc : ℕ),
      Inv E.W B (readCfg m B) m mt cs j → cs = (step P Ec)^[j] (childStart E.W m B) →
      (∀ i < j, ¬ Halted P ((step P Ec)^[i] (childStart E.W m B))) →
      st.pc = BA P base cs.pc → st.mem = mt → acc ≤ 1000 * j + 100 → Halted P cs →
      ∃ n, ((step Ph E)^[n] st).pc = ENDa P base ∧
        EmuPost E.W Ec P B m ((step Ph E)^[n] st).mem (acc + n) := by
    intro j cs mt st acc I hcs hnh hst hm hacc hh
    obtain ⟨n, hn, hp, hmem⟩ := halt_exit F hB hcode ((halted_iff P cs).mp hh) hst hm
    refine ⟨n, hp, ?_⟩
    rw [hmem]
    have I' := inv_32 I F 1
    subst hcs
    exact ⟨I'.frame, Or.inl ⟨j, I.jle, hh, hnh, by simp, by unfold emuK; omega, I'.regs, I'.vv,
      I'.zero, I'.touched, I'.cntj⟩⟩
  have hfo : ∀ j (cs : RAMState) (mt : ℕ → ℕ) (st : RAMState) (acc : ℕ),
      Inv E.W B (readCfg m B) m mt cs j → cs = (step P Ec)^[j] (childStart E.W m B) →
      (∀ i < j, ¬ Halted P ((step P Ec)^[i] (childStart E.W m B))) →
      st.pc = BA P base cs.pc → st.mem = mt → acc ≤ 1000 * j + 100 → ¬ Halted P cs →
      j = (readCfg m B).fuel →
      ∃ n, ((step Ph E)^[n] st).pc = ENDa P base ∧
        EmuPost E.W Ec P B m ((step Ph E)^[n] st).mem (acc + n) := by
    intro j cs mt st acc I hcs hnh hst hm hacc hh hj
    obtain ⟨h6p, h6m⟩ := (any_ok F hB hcode hag I hh hst hm).1 hj
    obtain ⟨n, hn, hp, hmem⟩ := fo_exit F hB hcode h6p h6m
    refine ⟨n + 6, by rw [← it_add, hp], ?_⟩
    rw [← it_add, hmem]
    have I' := inv_32 I F 0
    refine ⟨I'.frame, Or.inr ⟨fun k hk => ?_, by simp, by unfold emuK; rw [← hj]; omega⟩⟩
    rcases Nat.lt_or_ge k j with hkj | hkj
    · exact hnh k hkj
    · rw [show k = j by omega, ← hcs]; exact hh
  intro d
  induction d with
  | zero =>
    intro j cs mt st acc hd I hcs hnh hst hm hacc
    by_cases hh : Halted P cs
    · exact hhalt j cs mt st acc I hcs hnh hst hm hacc hh
    · exact hfo j cs mt st acc I hcs hnh hst hm hacc hh (by have := I.jle; omega)
  | succ d ih =>
    intro j cs mt st acc hd I hcs hnh hst hm hacc
    by_cases hh : Halted P cs
    · exact hhalt j cs mt st acc I hcs hnh hst hm hacc hh
    · obtain ⟨n1, hn1, hp1, I1⟩ := (any_ok F hB hcode hag I hh hst hm).2 (by omega)
      obtain ⟨n2, hp2, hpost⟩ := ih (j + 1) (step P Ec cs) _ _ (acc + n1) (by omega) I1
        (by rw [hcs, Function.iterate_succ_apply'])
        (by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hnh i hi
          · rw [hi, ← hcs]; exact hh)
        hp1 rfl (by omega)
      refine ⟨n2 + n1, by rw [← it_add]; exact hp2, ?_⟩
      rw [← it_add, show acc + (n2 + n1) = acc + n1 + n2 by omega]
      exact hpost
end Ev
theorem pro_ht {E : RAMEnv} {cfg B : ℕ} {m : ℕ → ℕ} (F : Facts E.W B (readCfg m B) m)
    (hB : E.det (cfg % 2 ^ E.W) % 2 ^ E.W = B) :
    HT E (proSt cfg) m 40 (fun m1 => Inv E.W B (readCfg m B) m m1 (childStart E.W m B) 0) := by
  set g := readCfg m B with hg
  have hW1 : 1 < 2 ^ E.W := Nat.one_lt_two_pow (by have := F.Wpos; omega)
  have v1 : (mm cfg 1).eval E m = g.fuel := by
    rw [em F hB 1 (by omega), F.m1, Nat.mod_eq_of_lt F.fuel]
  set m1 := Function.update m (B + 34) g.fuel with hm1
  set m2 := Function.update m1 (B + 35) (2 ^ g.Wc) with hm2
  have v0 : (Ex.shl (.c 1) (mm cfg 0)).eval E m1 = 2 ^ g.Wc := by
    simp only [Ex.eval]
    rw [em F hB 0 (by omega), hm1, Function.update_of_ne (by omega), Nat.add_zero, F.m0,
      Nat.mod_eq_of_lt F.wcW', Nat.mod_eq_of_lt hW1, one_mul, Nat.mod_eq_of_lt F.wc_lt]
  have s1 : HT E (.store (cell cfg 34) (mm cfg 1)) m _ (fun m' => m' = m1) :=
    ht_st (by simp) (by simp) (ec F hB 34 (by omega)) v1
  have s2 : HT E (.store (cell cfg 35) (.shl (.c 1) (mm cfg 0))) m1 _ (fun m' => m' = m2) :=
    ht_st (by simp) (by simp [Ex.depth]) (ec F hB 35 (by omega)) v0
  have s3 : HT E (.store (cell cfg 33) (.c 0)) m2 _
      (fun m' => m' = Function.update m2 (B + 33) 0) :=
    ht_st (by simp) (by simp [Ex.depth]) (ec F hB 33 (by omega)) (ev_c (by positivity))
  have s3' : ∀ m', m' = m2 → HT E (.store (cell cfg 33) (.c 0)) m' 6
      (fun m1 => Inv E.W B (readCfg m B) m m1 (childStart E.W m B) 0) := by
    rintro _ rfl
    exact ht_mono s3 (by simp [Ex.size]) (fun _ h => by rw [h]; exact inv_init F)
  have s23 := ht_seq s2 s3'
  have s123 := ht_seq s1 (fun m' (h : m' = m1) => by subst h; exact s23)
  exact ht_mono s123 (by simp [Ex.size]) (fun _ h => h)
theorem emu_wp (progs : List Program) (k cfg : ℕ) (E Ec : RAMEnv) (m : ℕ → ℕ)
    (Q : ℕ → (ℕ → ℕ) → Prop)
    (hag : EmuAgree E Ec (readCfg m (E.det (cfg % 2 ^ E.W) % 2 ^ E.W)))
    (hpre : EmuPre E.W m (E.det (cfg % 2 ^ E.W) % 2 ^ E.W))
    (hQ : ∀ c m', EmuPost E.W Ec (progs.getD k []) (E.det (cfg % 2 ^ E.W) % 2 ^ E.W) m m' c →
      Q c m') :
    WP emuGen progs E (.emu k cfg) m Q := by
  set B := E.det (cfg % 2 ^ E.W) % 2 ^ E.W with hB
  set P := progs.getD k [] with hP
  have F := facts_of hpre
  intro Ph base st hplace hpc hm
  have hcode : CodeAt Ph base (code P cfg base) := by
    intro i hi; rw [code_length] at hi; exact hplace i hi
  obtain ⟨k0, hk0, hp0, I0⟩ := ht_run (pro_ht F hB.symm) (by rw [hpc]; exact at_pro hcode) hm
  obtain ⟨n, hn1, hn2⟩ := main_loop F hB.symm hcode hag rfl _ 0 _ _ _ k0 rfl I0 rfl
    (fun i hi => absurd hi (Nat.not_lt_zero _))
    (by rw [hp0, hpc]; simp [BA, off, childStart]) rfl (by omega)
  refine ⟨n + k0, ?_, ?_⟩
  · rw [← it_add, hn1]
    show ENDa P base = base + totLen P
    simp only [ENDa, HXa, FOa, STK, totLen]; omega
  · rw [← it_add]
    exact hQ _ _ (by rw [show n + k0 = k0 + n by omega]; exact hn2)
theorem emuGen_ok_lt : LenOK emuGen ∧ ∀ (progs : List Program) (k cfg : ℕ) (E Ec : RAMEnv)
    (m : ℕ → ℕ) (Q : ℕ → (ℕ → ℕ) → Prop), cfg < 2 ^ E.W →
    EmuAgree E Ec (readCfg m (E.det cfg % 2 ^ E.W)) → EmuPre E.W m (E.det cfg % 2 ^ E.W) →
    (∀ c m', EmuPost E.W Ec (progs.getD k []) (E.det cfg % 2 ^ E.W) m m' c → Q c m') →
    WP emuGen progs E (.emu k cfg) m Q := by
  refine ⟨lenOK_emuGen, fun progs k cfg E Ec m Q hc => ?_⟩
  have := emu_wp progs k cfg E Ec m Q
  rw [Nat.mod_eq_of_lt hc] at this
  exact this
end Emu
end LinearSetReconciliation327.Main.Z
namespace LinearSetReconciliation327.Main.Z
theorem emuGen_ok : EmuOK emuGen := Emu.emuGen_ok_lt
end LinearSetReconciliation327.Main.Z
end


