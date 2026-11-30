-- Prove2me | solution 2 for Hamiltonicity.CycArr.ne_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T21:52:02.096513+00:00
-- url     : https://prove2.me/submissions/829c49c2-7707-4c79-a121-2c7f2a5dd412

module
public import Definitions.hex_ea.hex_13.Def_MengerHamilton_LongerCycle
public import Definitions.hex_7a.hex_34.Def_MengerHamilton_ChvatalErdosAux
public import Theorems.hex_a9.hex_fa.Thm_Hamiltonicity_CycArr_eq_iff
public import Theorems.hex_ff.hex_5c.Thm_Hamiltonicity_CycArr_pos
public import Theorems.hex_4c.hex_08.Thm_Hamiltonicity_CycArr_succ_mod_of_eq
public import Theorems.hex_16.hex_cd.Thm_Hamiltonicity_CycArr_succ_mod_of_lt


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open Hamiltonicity
variable {V : Type*}
namespace Hamiltonicity
namespace CycArr
theorem _root_.solution {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (hC : CycArr G m f) (i : ℕ) :
    f i ≠ f (i + 1) := by
  intro h
  rw [hC.eq_iff] at h
  have hm := hC.three_le
  have hlt : i % m < m := Nat.mod_lt _ hC.pos
  by_cases hc : i % m + 1 < m
  · rw [CycArr.succ_mod_of_lt hc] at h
    omega
  · rw [CycArr.succ_mod_of_eq (by omega)] at h
    omega
end CycArr
end Hamiltonicity
