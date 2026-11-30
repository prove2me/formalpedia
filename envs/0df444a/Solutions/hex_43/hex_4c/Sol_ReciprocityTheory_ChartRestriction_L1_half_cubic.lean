-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.half_cubic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:19:12.68135+00:00
-- url     : https://prove2.me/submissions/477168a4-1048-4643-a08d-560c6213b98e

import Mathlib
import Definitions.hex_c7.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnLat
import Definitions.hex_58.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
import Definitions.hex_dc.hex_48.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnTwo
import Definitions.hex_27.hex_9b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KapUnit
import Definitions.hex_65.hex_7e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormNatCastClOfNotDvd
import Definitions.hex_ac.hex_12.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgLevel
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_f3.hex_4c.Thm_Formalism_L2_Th1_F_pDerivZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (g2 g3 : ℂ_[l])
    (hM : LatModel l L ι g2 g3) :
    4 * ι (L.weierstrassP (L.ω₁ / 2)) ^ 3 - g2 * ι (L.weierstrassP (L.ω₁ / 2)) - g3 = 0 := by
  have hd : L.derivWeierstrassP (L.ω₁ / 2) = 0 :=
    (F.pDerivZero L _ L.ω₁_div_two_notMem_lattice).2
      (by rw [mul_div_cancel₀ _ (two_ne_zero)]; exact L.ω₁_mem_lattice)
  have h := L.derivWeierstrassP_sq _ L.ω₁_div_two_notMem_lattice
  rw [hd] at h
  have h' := congrArg ι h
  simp only [map_pow, map_mul, map_sub, map_zero, map_ofNat] at h'
  rw [hM.eq2, hM.eq3, ← h']
  norm_num
end ReciprocityTheory.ChartRestriction.L1
