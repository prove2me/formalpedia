-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.massConst_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:31:51.98986+00:00
-- url     : https://prove2.me/submissions/bfd32f89-f3b1-4583-8092-0600fa84cd76

import Definitions.hex_fd.hex_d6.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassConstSucc
import Definitions.hex_be.hex_7a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsMassConstOne
import Definitions.hex_43.hex_33.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsFixF
import Definitions.hex_7e.hex_f0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LiStatOf
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_97.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_exists_massConst_one
import Theorems.hex_3d.hex_51.Thm_Formalism_HermitianLattices_Ext_L3_massConst_succ
import Theorems.hex_91.hex_12.Thm_Formalism_HermitianLattices_Ext_L3_massRatio_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3
namespace Formalism.HermitianLattices.Ext.L3
theorem _root_.solution (hH : HermRepUnram) (hLI : LIStat) {K F : Type} [Field K] [NumberField K]
    [StarRing K] [Field F] [NumberField F] [Algebra F K] (hK : Formalism.HermitianLatticesTheory.IsCMUnram K)
    (hF : IsFixF K F) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ m : ℕ, 1 ≤ m →
      MassConst K F m (c₁ * ∏ j ∈ Finset.Icc 2 m, Formalism.HermitianLatticesTheory.massRatioRightSide K j) := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_massConst_one (K := K) (F := F) hK hF
  refine ⟨c₁, hc₁, fun m hm => ?_⟩
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have he : Finset.Icc 2 (0 + 1) = ∅ := Finset.Icc_eq_empty (by norm_num)
      rw [he, Finset.prod_empty, mul_one]
      exact h1
    · have hc := ih hpos
      have hP : 0 < ∏ j ∈ Finset.Icc 2 m, Formalism.HermitianLatticesTheory.massRatioRightSide K j :=
        Finset.prod_pos fun j hj => massRatio_pos hK j (Finset.mem_Icc.mp hj).1
      have hstep := massConst_succ hH hLI hK hF (m := m + 1) (by omega) (mul_pos hc₁ hP)
        (by simpa using hc)
      rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc]
      exact hstep
end Formalism.HermitianLattices.Ext.L3
