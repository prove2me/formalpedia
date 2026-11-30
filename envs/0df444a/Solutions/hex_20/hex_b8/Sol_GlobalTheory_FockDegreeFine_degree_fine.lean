-- Prove2me | solution 1 for GlobalTheory.FockDegreeFine.degree_fine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:20:27.295597+00:00
-- url     : https://prove2.me/submissions/37c52079-d8c8-4192-855b-0863a0fd0196

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_a6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuAbsPlaceFine
import Theorems.hex_a3.hex_15.Thm_GlobalTheory_FockDegreeFine_sum_topConst
import Theorems.hex_b0.hex_61.Thm_GlobalTheory_FockDegreeFine_sum_offWt
import Theorems.hex_12.hex_37.Thm_GlobalTheory_FockDegreeFine_nuAbs_place_fine
import Theorems.hex_7b.hex_e4.Thm_GlobalTheory_FockDegreeFine_arith
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_c5.hex_fb.Thm_GlobalTheory_FockDegreeGap_letters_place
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_FockDegreeGap_ranks_le
import Theorems.hex_40.hex_80.Thm_GlobalTheory_FockDegreeGap_sum_topWt
import Theorems.hex_e1.hex_9d.Thm_GlobalTheory_HCEntries_one_le_k
import Theorems.hex_c3.hex_c4.Thm_GlobalTheory_HCEntries_wj_bounds
import Theorems.hex_39.hex_94.Thm_P2M_GlobalTheory_HCEntries_b__pos_37a30989fb9b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G NumberField GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
open GlobalTheory GlobalTheory.FockDegreeFine
open Classical GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.FockDegreeFine
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D), SizesAt L → ParameterChoice' D L → KapDef D → 2 ≤ L.sc.x → ∀ (u : D.what₂.Word), ∀ j ∈ SizeData₂.lifts D, |degPi D u j - (fockDeg D j : ℝ) - (topSum L + sizeOffTops D j)| ≤ 20 * degErr L := by
  intro D L h P hK hx u j hj
  obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hc : 0 ≤ L.sc.b' / L.sc.x :=
    div_nonneg (GlobalTheory.HCEntries.b'_pos L).le (by linarith [L.sc.one_lt_alt])
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by have := D.R.two_le_m; omega : 1 ≤ D.R.m)
  have har := arith D.R.k D.R.m D.R.t (D.R.N D.R.m) L.Sc L.etaSz hm (GlobalTheory.HCEntries.one_le_k D) (ranks_le D).1
    L.t_win.1 L.Sc_pos.le L.etaSz_pos.le
  unfold degPi fockDeg topSum degErr Nm
  rw [← sum_topWt, ← sum_offWt, Int.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun τ => 20 * ((D.R.k : ℝ) * L.Sc + (D.R.N D.R.m : ℝ) ^ 2 +
    (D.R.m : ℝ) * (D.R.t : ℝ) * L.etaSz) + topConst D (L.sc.b' / L.sc.x) τ) fun τ _ => ?_).trans ?_
  · obtain ⟨w0, -⟩ := GlobalTheory.HCEntries.wj_bounds h hx (i + 1) j1 j2 τ
    have a := abs_le.1 (nuAbs_place_fine P u i j2 τ)
    have b := abs_le.1 (letters_place L hK i j2 τ w0)
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · rw [Finset.sum_add_distrib, sum_topConst, Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul,
      mul_div_assoc]
    have : 0 ≤ (D.host.TT.card : ℝ) * (L.sc.b' / L.sc.x) := mul_nonneg (Nat.cast_nonneg _) hc
    linarith
end GlobalTheory.FockDegreeFine
