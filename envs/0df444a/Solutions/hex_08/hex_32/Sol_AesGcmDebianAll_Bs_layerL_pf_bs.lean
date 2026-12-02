-- Prove2me | solution 1 for AesGcmDebianAll.Bs.layerL_pf_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:36:07.32502+00:00
-- url     : https://prove2.me/submissions/1cfaa4c4-6655-4fd5-8f65-5f473ae3edfd

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000
import Theorems.hex_16.hex_ca.Thm_AesGcmDebianAll_Bs_all2_get_bs
import Theorems.hex_a9.hex_92.Thm_AesGcmDebianAll_Bs_checkL_ok_bs
import Theorems.hex_d6.hex_e6.Thm_AesGcmDebianAll_Bs_ev_env_bs
import Theorems.hex_13.hex_4e.Thm_AesGcmDebianAll_Bs_ev_var_bs
import Theorems.hex_5e.hex_65.Thm_AesGcmDebianAll_Bs_ev_xor_bs
import Theorems.hex_0d.hex_67.Thm_AesGcmDebianAll_Bs_getD_leBytes_bs
import Theorems.hex_39.hex_8c.Thm_AesGcmDebianAll_Bs_getD_xorBytes_bs
import Theorems.hex_83.hex_ec.Thm_AesGcmDebianAll_Bs_length_leBytes_bs
import Theorems.hex_12.hex_48.Thm_AesGcmDebianAll_Bs_length_xorBytes_bs
import Theorems.hex_5a.hex_57.Thm_AesGcmDebianAll_Bs_list_ext16_bs
import Theorems.hex_c6.hex_c0.Thm_AesGcmDebianAll_Bs_noneR_ok_bs
import Theorems.hex_77.hex_75.Thm_AesGcmDebianAll_Bs_sound_get_bs
import Theorems.hex_b2.hex_6f.Thm_AesGcmDebianAll_Bs_sound_init_bs
import Theorems.hex_4e.hex_a1.Thm_AesGcmDebianAll_Bs_symRun_sound_bs
import Theorems.hex_63.hex_71.Thm_AesGcmDebianAll_Bs_varR_ok_bs

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathL
/-! # `layerL_pf`: un-bit-slice and the last round key -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem sboxRegs_lt' (j : Nat) (hj : j < 8) : sboxRegs.getD j 0 < 8 := by
  interval_cases j <;> decide

theorem layerL_pf_bs_oai (V : VF) (T : Nat → List (BitVec 8)) (hT : ∀ r, r < 8 → (T r).length = 16)
    (kl : BitVec 128) (h : Rep id sboxRegs V T) :
    ∀ r, r < 8 → bytesOf (runOps (fun _ => kl) segL V (outReg r)) = xorBytes (T r) (bytesOf kl) := by
  let env : Nat → BitVec 128 := fun _ => kl
  have hS : Sound V env initL V := by
    apply sound_init_bs
    intro n i f hn hf
    by_cases h1 : n < 8
    · simp only [h1, if_true] at hf
      exact varR_ok_bs V env n i f hn hf
    · simp only [h1, if_false] at hf
      exact (noneR_ok_bs i f hf).elim
  have hS' := symRun_sound_bs V env segL initL V hS
  have hc := all2_get_bs 8 128 (fun r i => gt (symRun segL initL) (outReg r) i = some (EL r i)) checkL_ok_bs
  intro r hr
  apply list_ext16_bs _ _ (length_leBytes_bs _)
    (by rw [length_xorBytes_bs, hT r hr, length_leBytes_bs]; rfl)
  intro q hq
  rw [getD_leBytes_bs _ _ hq, getD_xorBytes_bs _ _ _ (by rw [hT r hr]; exact hq)
    (by rw [length_leBytes_bs]; exact hq), getD_leBytes_bs _ _ hq]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and]
  rw [sound_get_bs V env _ _ hS' _ _ _ (hc r hr (8 * q + j) (by omega))]
  have e1 : (8 * q + j) / 8 = q := by omega
  have e2 : (8 * q + j) % 8 = j := by omega
  simp only [EL, e1, e2, ev_xor_bs]
  have hl := sboxRegs_lt' j hj
  rw [ev_var_bs V env _ _ (by omega) (by omega), ev_env_bs V env 0 _ (by omega) (by omega),
    h j hj q hq r hr]
  rfl

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.layerL_pf_bs_oai := @AesGcmDebianAll.Bs.layerL_pf_bs_oai
