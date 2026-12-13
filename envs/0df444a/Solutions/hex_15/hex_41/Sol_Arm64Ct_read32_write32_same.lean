-- Prove2me | solution 1 for Arm64Ct.read32_write32_same
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:47:49.333306+00:00
-- url     : https://prove2.me/submissions/0320f1d6-4b49-4a1b-ae0b-173cdb527226

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

theorem bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read32_write32_same (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  unfold Mem.read32 Mem.write32
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes32 v

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem read32_write32_same_dev : type_of% @Arm64Ct.PartD.read32_write32_same := @Arm64Ct.PartD.read32_write32_same

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  apply Arm64Ct.DevD.read32_write32_same_dev <;> assumption

end
