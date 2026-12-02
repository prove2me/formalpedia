-- Prove2me | solution 1 for AesGcmAllKenc256.body_ghash_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:31.966553+00:00
-- url     : https://prove2.me/submissions/5eddd823-7dd7-4052-98d9-34106c974a3b

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002

section
-- module Solutions.AesGcmKencD256.AllFw_MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Int
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllFw_Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl
theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n
theorem trn_acc (a b : BitVec 128) (s t : Nat) (hs : s = 0 ∨ s = 64) (ht : t = 0 ∨ t = 64) :
    (0#128 ||| (((a >>> s) &&& ((1#128 <<< 64) - 1#128)) <<< 0)) |||
      (((b >>> t) &&& ((1#128 <<< 64) - 1#128)) <<< 64) = b.extractLsb' t 64 ++ a.extractLsb' s 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [show ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) by decide]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_zero]
  by_cases h : i < 64
  · simp [h, hi']
  · simp [h, hi', show i - 64 < 64 by omega, show i - 64 < 128 by omega]
theorem trn0_eq (n m : BitVec 128) : trn 0 n m = lo m ++ lo n := by
  have h := trn_acc n m 0 0 (.inl rfl) (.inl rfl)
  simpa [trn, getSimdLane, lo, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] using h
theorem trn1_eq (n m : BitVec 128) : trn 1 n m = hi m ++ hi n := by
  have h := trn_acc n m 64 64 (.inr rfl) (.inr rfl)
  simpa [trn, getSimdLane, hi, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] using h

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) : Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    have e : eff (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0) s =
        execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
          (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
      rw [AesGcmAllFw.mkS_self]; rfl
    rw [e, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_BodyRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Body`
(function offsets 0x498 to 0xa04) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.BodySeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256

theorem sym_ok : (run iBody init).isSome = true := by decide +kernel

theorem agree (s : State) : Agree s (runI iBody s) sym := by
  refine run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : run iBody init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v19 : sym.v 19#5 = (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))) (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64)))) := by decide +kernel
theorem out_v19 (s : State) : (runI iBody s).vregs.regs 19#5 =
    ((((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (ext8 (((((((pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) (((((((pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))))) ^^^ (pmull (((((((pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) := by
  rw [(agree s).v, sym_v19]; simp only [E.den, A.den, M.den, rnd]

end AesGcmAllKenc256.BodySeg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_BodyMath
/-! # The main loop body of the 256-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmAllKencMath.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

theorem accL_eq (s : State) : accL (pows s) = kL s := by
  simp only [kL, x0, pows, powOff, blk', blk, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
    List.map_nil, accL, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, BitVec.reduceOfNat,
    BitVec.xor_zero]
  simp only [swap64, pmull2_eq, ext8_lohi, lo_x, hi_x, lo_append, hi_append, app_x]
  ac_rfl

theorem accH_eq (s : State) : accH (pows s) = kH s := by
  simp only [kH, x0, pows, powOff, blk', blk, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
    List.map_nil, accH, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, BitVec.reduceOfNat,
    BitVec.xor_zero]
  simp only [swap64, pmull_eq, ext8_lohi, lo_x, hi_x, lo_append, hi_append, app_x]
  ac_rfl

theorem accM_eq (s : State) : accM (mids s) = kM s := by
  simp only [kM, x0, mids, blk', blk, accM, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false,
    BitVec.reduceOfNat, BitVec.xor_zero]
  simp only [swap64, pmull_eq, pmull2_eq, ext8_lohi, trn0_eq, trn1_eq, lo_x, hi_x, lo_append,
    hi_append, app_x]
  ac_rfl

open BodySeg in
theorem body_ghash_e256_oai (s : State) :
    (runI iBody s).vregs.regs 19#5 =
      red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) := by
  rw [out_v19, accL_eq, accH_eq, accM_eq]
  simp only [red8, redc, swap64, ← pmull_eq, ← ext8_lohi]
  simp only [kL, kH, kM, x0, tab, BitVec.reduceOfNat, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero]
  try ac_rfl

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.body_ghash_e256_oai := @AesGcmAllKenc256.body_ghash_e256_oai
