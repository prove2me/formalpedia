-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_local.exists_goodDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:50:45.62884+00:00
-- url     : https://prove2.me/submissions/9f6eba46-c9bd-4eda-ad2a-3aeb7c5bb10f

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
import Theorems.hex_63.hex_a5.Thm_PositivityTheory_Xgp_c_bm_exists_local_HoldsOff_mono
import Theorems.hex_68.hex_2b.Thm_PositivityTheory_Xgp_c_bm_exists_local_holdsOff_of_forall
import Theorems.hex_03.hex_ae.Thm_PositivityTheory_Xgp_c_bm_exists_local_HoldsOff_and
import Theorems.hex_6d.hex_9e.Thm_PositivityTheory_Xgp_c_bm_exists_local_holdsOff_forall
import Theorems.hex_ec.hex_b3.Thm_PositivityTheory_Xgp_c_bm_exists_local_holdsOff_regAt
import Theorems.hex_7a.hex_8d.Thm_PositivityTheory_Xgp_c_bm_exists_local_exists_frameDomain
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_59.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_inBlockChart_centre_iff
import Theorems.hex_83.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_inBlockChart_iff_X_notMem
import Theorems.hex_15.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_ptIdeal_centre
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Q₀ : Ideal (MRing J)}
namespace PositivityTheory.Xgp.c_bm_exists_local
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
    {y : (Σ k, ι k) → Φ} {Ψ : Type} [Finite Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
    (F : FrameData ι Ψ N M.Ω M.blk) {Z : Scheme.{0}} {ξ : Spec (CommRingCat.of M.Ω) ⟶ Z}
    (tie : CoordTie ℤ ξ fun c' : (k : NonPluckerBlocks M.blk) → baseIdx ι M.blk k => ∏ k, M.x ⟨k, c' k⟩)
    {z : Spec (CommRingCat.of ℂ) ⟶ Z} {w : (Σ k, baseIdx ι M.blk k) → ℂ} (hz : genPt ξ ⤳ centre z)
    (hw : CoordsAt ξ M.x z w) (hF : M.GoodAt F (mCoordIdeal w)) :
    ∃ f : M.Ω, InFrameDomain M.x F.c f w ∧
      ∀ p : Cpt ξ, InChart ξ (segreCoord M.x) F.c p → unitAt ξ p f → M.GoodAt F (ptIdeal ξ M.x p) := by
  have hP : (mCoordIdeal w).IsPrime := RingHom.ker_isPrime _
  have hc : ∀ k, w ⟨k, F.c k⟩ ≠ 0 := by
    refine (inBlockChart_centre_iff hw hz F.c).1 ((inBlockChart_iff_X_notMem tie _ F.c).2 ?_)
    rw [ptIdeal_centre hw hz]
    exact hF.1
  have h1 : HoldsOff (mCoordIdeal w) fun Q => ∀ q I, RegAt M.x Q (F.u q I) ∧ RegAt M.x Q (F.u' I q) :=
    holdsOff_forall hP fun q => holdsOff_forall hP fun I =>
      HoldsOff.and hP (holdsOff_regAt (hF.2.1 q I).1) (holdsOff_regAt (hF.2.1 q I).2)
  have h2 : HoldsOff (mCoordIdeal w) fun Q => ∀ p, M.blk p = none →
      F.υ p ≠ 0 ∧ RegAt M.x Q (F.υ p) ∧ RegAt M.x Q (F.υ p)⁻¹ := by
    refine holdsOff_forall hP fun p => ?_
    by_cases hp : M.blk p = none
    · obtain ⟨a, b, c⟩ := hF.2.2 p hp
      exact (HoldsOff.and hP (holdsOff_regAt b) (holdsOff_regAt c)).mono fun Q h _ => ⟨a, h⟩
    · exact holdsOff_of_forall hP fun Q h => absurd h hp
  obtain ⟨f, hf, hg⟩ := exists_frameDomain tie hz hw hc (HoldsOff.and hP h1 h2)
  exact ⟨f, hf, fun p a b => ⟨(inBlockChart_iff_X_notMem tie p F.c).1 (hg p a b).1, (hg p a b).2⟩⟩
end PositivityTheory.Xgp.c_bm_exists_local
