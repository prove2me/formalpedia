-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_deg_term_e40572e85616
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:00.453052+00:00
-- url     : https://prove2.me/submissions/1e9c4007-6759-4a6d-bcbd-2423a71102dd

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_0f.hex_46.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_inv_e5e6e5290801
import Theorems.hex_7e.hex_f4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Kt_KZ_627464fba74c
import Theorems.hex_86.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_den_pos_b0eb28d396e9
import Theorems.hex_1c.hex_10.Thm_Formalism_MainNotions_BridgeLemma_aT_nonneg
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_a2.hex_0c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_inv_c44b14a999b6
import Theorems.hex_4e.hex_89.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Zr_spec_642ea893f120
import Theorems.hex_95.hex_d0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_inv_659766e61588
import Theorems.hex_45.hex_30.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sizeZ_inv_b0823b6f8e88
import Theorems.hex_4a.hex_35.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_term_MINdec_91defb48a5ef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (t : D.s.Term u u')
    (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) :
    aT X t / Real.sqrt (dimPi (hc := D.hcW) u) ≤ rows_alD D large₂ u u' c Ca C2 Ch q (termReducedGramMatrix Y h.hH h.hHH t) := by
  obtain ⟨hEq, hGood⟩ := rows_Zr_spec Y h.hH h.hHH t hG hrel
  have h1 := rows_term_MINdec Y h.hH h.hDEC h.ha h.hb h.hp h.hpp h.hV h.hT h.hCh t hG hrel q h.hq
  rw [rows_Kt_KZ Y (d_rdE_pos h.hH.1), ← rows_KZ_inv hEq, ← rows_nZ_inv hEq, ← rows_HHZ_inv hEq,
    ← rows_sizeZ_inv hEq] at h1
  have h2 : aT X t ^ 2 / dimPi (hc := D.hcW) u ≤ rows_lam D large₂ c Ca C2 Ch q (termReducedGramMatrix Y h.hH h.hHH t) /
      (wordPairGramNorm D u u' (termReducedGramMatrix Y h.hH h.hHH t) * rows_KZ D u u' (termReducedGramMatrix Y h.hH h.hHH t) ^ (2 * D.R.k) *
        (Tr D u)⁻¹ ^ (D.R.k * D.R.f)) := by
    rw [le_div_iff₀ (rows_den_pos Y h hGood)]
    calc aT X t ^ 2 / dimPi (hc := D.hcW) u * (wordPairGramNorm D u u' (termReducedGramMatrix Y h.hH h.hHH t) *
          rows_KZ D u u' (termReducedGramMatrix Y h.hH h.hHH t) ^ (2 * D.R.k) * (Tr D u)⁻¹ ^ (D.R.k * D.R.f))
        = wordPairGramNorm D u u' (termReducedGramMatrix Y h.hH h.hHH t) * aT X t ^ 2 * rows_KZ D u u' (termReducedGramMatrix Y h.hH h.hHH t) ^ (2 * D.R.k) *
            (Tr D u)⁻¹ ^ (D.R.k * D.R.f) / dimPi (hc := D.hcW) u := by ring
      _ ≤ _ := h1
  have h3 : aT X t / Real.sqrt (dimPi (hc := D.hcW) u) = Real.sqrt (aT X t ^ 2 / dimPi (hc := D.hcW) u) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (aT_nonneg X t)]
  rw [h3]
  exact Real.sqrt_le_sqrt h2
end Formalism.MainNotions.BridgeLemma₂
