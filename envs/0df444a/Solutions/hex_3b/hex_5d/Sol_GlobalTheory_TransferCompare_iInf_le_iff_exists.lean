-- Prove2me | solution 1 for GlobalTheory.TransferCompare.iInf_le_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:22.689215+00:00
-- url     : https://prove2.me/submissions/a765e796-ed06-4423-9e24-36dac59c6bad

import Mathlib
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_d1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OrderValuation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Theorems.hex_be.hex_3f.Thm_Formalism_L2_PjFree_isVal_valSet
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_ordVal_smul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TransferCompare
open Formalism.L2.Pj NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.PjFree (valSet algCls cusp Unf regular₂ trivSet isVal_valSet DomWt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot36 (algVal allVal ordVal Comb LeastLe Transfer TransferAt TransferInt TransferComb TransferLeast
  ordVal_smul)
namespace GlobalTheory.TransferCompare
theorem _root_.solution {m : ℕ} (f : Fin m → EReal) {x : EReal} (hx : x ≠ ⊤) :
    (⨅ k, f k) ≤ x ↔ ∃ k, f k ≤ x := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · rw [iInf_of_empty] at h
      exact absurd (top_le_iff.1 h) hx
    · obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := f)
      exact ⟨k, hk.le.trans h⟩
  · rintro ⟨k, hk⟩
    exact (iInf_le f k).trans hk
end GlobalTheory.TransferCompare
