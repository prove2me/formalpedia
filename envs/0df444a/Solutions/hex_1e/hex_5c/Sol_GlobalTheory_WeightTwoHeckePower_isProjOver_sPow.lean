-- Prove2me | solution 1 for GlobalTheory.WeightTwoHeckePower.isProjOver_sPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T08:49:11.532289+00:00
-- url     : https://prove2.me/submissions/7fbc4f2f-640a-4e56-8b4b-4c3ddcaaa296

import Mathlib
import Definitions.hex_a8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckePowOne
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoordValuationBoundLocal
import Definitions.hex_03.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowerOfAbelianSchemeProjective
import Definitions.hex_0b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsProjOverSPow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_HomogCob_hX
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_01.hex_15.Thm_GlobalTheory_KS_isProjOver_pow
import Theorems.hex_5e.hex_c5.Thm_GlobalTheory_Mum_Canon_isLB
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_3e.hex_c4.Thm_GlobalTheory_UPel_HT_GenProj_isProjOver_genModel
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.WeightTwoHeckePower
open GlobalTheory GlobalTheory.WeightTwoHeckePower
namespace GlobalTheory.WeightTwoHeckePower
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.CompactB → ∀ (gb : GBase D.toG ℂ) (N : ℕ), 3 ≤ N →
    N.Coprime p → ∀ (X : GenModel gb N) (r : ℕ), IsProjOver (sPow X r) := by
  intro p _ D hC gb N hN hNp X r
  have hX : IsProjOver X.s := GlobalTheory.UPel.HT.GenProj.isProjOver_genModel p D hC gb N hN hNp X
  exact GlobalTheory.KS.isProjOver_pow ℂ X.X X.s hX X.univ.A X.univ.ab _
    (LB.isLB_pull X.univ.isLB _) X.univ.ample r
end GlobalTheory.WeightTwoHeckePower
