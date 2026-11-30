-- Prove2me | solution 1 for GlobalTheory.FockDegreeFine.end_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:11.233655+00:00
-- url     : https://prove2.me/submissions/eaf5491b-9133-45a4-9ad5-c5b3a1f27f25

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_a6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuAbsPlaceFine
import Theorems.hex_c8.hex_05.Thm_GlobalTheory_FockDegreeFine_topConst_top
import Theorems.hex_2a.hex_c4.Thm_GlobalTheory_FockDegreeFine_topConst_nonneg
import Theorems.hex_99.hex_9b.Thm_GlobalTheory_FockDegreeFine_mem_topsOf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f3.hex_27.Thm_GlobalTheory_FockDegreeGap_head_row
import Theorems.hex_fa.hex_d3.Thm_GlobalTheory_FockDegreeGap_topWt_off
import Theorems.hex_bc.hex_97.Thm_GlobalTheory_FockDegreeGap_topWt_top
import Theorems.hex_9e.hex_a4.Thm_GlobalTheory_HCEntries_exists_top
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
theorem _root_.solution (P : ParameterChoice' D L) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) :
    |nuRow D u (i + 1) τ 0 + nuRow D u (i + 1) τ (D.R.k - 1) - wj D (i + 1) τ -
        (topWt L τ + offWt D (i + 1) τ)| ≤
      4 * L.Sc + 2 * D.R.N D.R.m + 1 + L.etaSz + topConst D (L.sc.b' / L.sc.x) τ := by
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hk0 : 0 < D.R.k := by omega
  have hS := L.Sc_pos
  have he := L.etaSz_pos
  have hNm : (0 : ℝ) ≤ D.R.N D.R.m := Nat.cast_nonneg _
  have hc : 0 ≤ L.sc.b' / L.sc.x :=
    div_nonneg (GlobalTheory.HCEntries.b'_pos L).le (by linarith [L.sc.one_lt_alt])
  obtain ⟨a1, a2⟩ := head_row u i hi τ 0 hk0
  obtain ⟨b1, b2⟩ := head_row u i hi τ (D.R.k - 1) (by omega)
  rw [D.hcW_first u τ hk0] at a1 a2
  rw [D.hcW_last u τ hk0] at b1 b2
  rw [abs_le]
  unfold offWt
  by_cases ha : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
  · obtain ⟨t, ht⟩ := GlobalTheory.HCEntries.exists_top ha
    rw [topWt_top L ht, topConst_top _ ht, if_neg (not_not.2 ((mem_topsOf τ).2 ha))]
    rw [(L.top_u τ t hk0 ht).1] at a1 a2
    rw [(L.top_u τ t hk0 ht).2] at b1 b2
    obtain ⟨c1, c2⟩ := L.win_top (i + 1) (by omega) hi τ t ht
    constructor <;> linarith
  · rw [topWt_off L ha, if_pos (fun h => ha ((mem_topsOf τ).1 h))]
    rw [P.uk_extreme τ (by omega) ha] at b1 b2
    have h0 := topConst_nonneg hc τ
    have h1 := P.cloud_place_bound τ (by omega) ha
    have h2 := L.cloud_v τ ⟨0, by omega⟩
    have h3 : (((D.hc τ).v ⟨0, by omega⟩ : ℚ) : ℝ) < (((D.hc τ).u ⟨0, hk0⟩ : ℚ) : ℝ) := by
      exact_mod_cast (D.hc τ).u_gt_v ⟨0, by omega⟩
    have h4 := L.cloud_v τ ⟨D.R.k - 2, by omega⟩
    push_cast at h1 b1 b2
    constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
end GlobalTheory.FockDegreeFine
