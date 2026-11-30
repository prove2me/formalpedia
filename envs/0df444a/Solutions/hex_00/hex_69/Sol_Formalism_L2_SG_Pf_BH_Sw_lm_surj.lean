-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Sw.lm_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:15.709944+00:00
-- url     : https://prove2.me/submissions/d51398e7-0b1f-483c-b800-1942a7e5f0fd

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
import Theorems.hex_3e.hex_bd.Thm_Formalism_L2_SG_Pf_BH_Sw_longestWeylElementGL_conj_apply_rev
import Theorems.hex_45.hex_de.Thm_Formalism_L2_SG_Pf_BH_Sw_adjH_posP
import Theorems.hex_aa.hex_15.Thm_Formalism_L2_SG_Pf_BH_Sw_adjH_negP
import Theorems.hex_da.hex_2b.Thm_Formalism_L2_SG_Pf_BH_Sw_adjH_midP
import Theorems.hex_2e.hex_fd.Thm_Formalism_L2_SG_Pf_BH_Sw_adjH_w0conj
import Theorems.hex_40.hex_cc.Thm_Formalism_L2_SG_Pf_BH_Sw_posP_neg
import Theorems.hex_14.hex_62.Thm_Formalism_L2_SG_Pf_BH_Sw_negP_neg
import Theorems.hex_45.hex_60.Thm_Formalism_L2_SG_Pf_BH_Sw_middlePart_neg
import Theorems.hex_ee.hex_34.Thm_Formalism_L2_SG_Pf_BH_Sw_long_weyl_conj_conj
import Theorems.hex_79.hex_fd.Thm_Formalism_L2_SG_Pf_BH_Sw_decomp
import Theorems.hex_ea.hex_42.Thm_Formalism_MainNotions_BridgeCSB_adjH_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.Sw
theorem _root_.solution {Y : Mat k r} (hY : Y ∈ uH k r) : ∃ v ∈ Vs k r, Lm k r v = Y := by
  have hadj : adjH Y = -Y := eq_neg_of_add_eq_zero_left hY
  refine ⟨(w0B k r * negP Y * w0B k r, xOf Y, middlePart Y, -posP Y), ?_, ?_⟩
  · have m1 : w0B k r * negP Y * w0B k r ∈ lieNS k r := by
      show w0B k r * negP Y * w0B k r ∈ lieN k r
      refine ⟨?_, ?_⟩
      · intro i j hij
        rw [longestWeylElementGL_conj_apply_rev]
        unfold negP
        rw [if_neg]
        rw [dg_tau, dg_tau]
        have := dg_le (k := k) (r := r) i; have := dg_le (k := k) (r := r) j
        omega
      · rw [adjH_w0conj, adjH_negP, hadj, negP_neg, Matrix.mul_neg, Matrix.neg_mul, neg_add_cancel]
    have m3 : middlePart Y ∈ uWb k r := by
      refine ⟨?_, ?_⟩
      · show adjH (middlePart Y) + middlePart Y = 0
        rw [adjH_midP, hadj, middlePart_neg, neg_add_cancel]
      · intro i j h
        unfold middlePart; rw [if_neg h]
    have m4 : -posP Y ∈ lieNS k r := by
      show -posP Y ∈ lieN k r
      refine ⟨?_, ?_⟩
      · intro i j hij
        rw [Matrix.neg_apply]
        unfold posP
        rw [if_neg (by omega), neg_zero]
      · rw [adjH_neg, adjH_posP, hadj, posP_neg, neg_neg, add_neg_cancel]
    exact Submodule.mem_prod.2 ⟨m1, Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.mem_prod.2 ⟨m3, m4⟩⟩⟩
  · show w0B k r * (w0B k r * negP Y * w0B k r) * w0B k r + tD k r (xOf Y) + middlePart Y - -posP Y = Y
    rw [long_weyl_conj_conj, sub_neg_eq_add]
    exact decomp hadj
end Formalism.L2.SG.Pf.BH.Sw
