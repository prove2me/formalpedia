-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.mulp_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:27:31.450036+00:00
-- url     : https://prove2.me/submissions/b8be56dc-a7a9-47c6-b6d6-d102cd25ceb0

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_d0.hex_05.Thm_PositivityTheory_HtPt_Cb_d_act_p
import Theorems.hex_b2.hex_5e.Thm_PositivityTheory_HtPt_Cb_ccev
import Theorems.hex_b5.hex_2b.Thm_PositivityTheory_HtPt_Cb_coeff_ev_pow_one
import Theorems.hex_9b.hex_a9.Thm_PositivityTheory_HtPt_Cb_series_in_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), ∃ V : Pt R 1 d, (∀ i, constantCoeff (V i) = 0) ∧ B.A.act (p : O) = comp1 V (ptPow R d p 0) ∧ lin V 1 = hw B p := by
  intro R _ p _ _ d O _ _ B
  have key : ∀ c, ∃ g : PS R 1 d, B.A.act (p : O) c = ev ![ptPow R d p 0] g := fun c =>
    (series_in_p R p d).1 _ (fun j => d_act_p p B.A c j)
  choose V hV using key
  have hq : ZZ (n := 1) ![ptPow R d p 0] := ZZ_cons (Z_ptPow p 0) ZZ_nil
  refine ⟨V, ?_, ?_, ?_⟩
  · intro c
    rw [← ccev hq (V c), ← hV c]
    exact B.A.const _ c
  · funext c
    exact hV c
  · ext c i
    show coeff _ (V c) = coeff _ (B.A.act (p : O) c)
    rw [hV c, coeff_ev_pow_one]
end PositivityTheory.HtPt.Cb
