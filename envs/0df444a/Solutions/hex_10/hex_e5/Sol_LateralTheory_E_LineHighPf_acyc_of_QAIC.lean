-- Prove2me | solution 1 for LateralTheory.E.LineHighPf.acyc_of_QAIC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:55:34.634229+00:00
-- url     : https://prove2.me/submissions/684a06af-a356-42be-8c33-dde507d74a5b

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Theorems.hex_b0.hex_d3.Thm_LateralTheory_E_LineHighPf_acyc_of_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LineHighPf
open LateralTheory.E.t_E2Cut
namespace LateralTheory.E.LineHighPf
theorem _root_.solution (H : Hyp) (hQ : QuotAcyc) {q : ℕ} {W : Scheme.{0}} (h : QAIC q W) : Acyc q (sch.obj W) := by
  obtain ⟨B, _, _, I, hB, hq, ⟨e⟩⟩ := h
  exact acyc_of_iso e (hQ H q B I hB hq)
end LateralTheory.E.LineHighPf
