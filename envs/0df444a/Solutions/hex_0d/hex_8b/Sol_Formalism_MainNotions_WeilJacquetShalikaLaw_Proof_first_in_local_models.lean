-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.first_in_local_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:06:49.35511+00:00
-- url     : https://prove2.me/submissions/5604b1a3-5869-4a0c-a0b3-6c862cc3b352

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_69.hex_29.Thm_Formalism_MainNotions_G_LatticeSystems_kp_p_ne_zero
import Theorems.hex_48.hex_f6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_VV_sub
import Theorems.hex_7f.hex_e0.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_gain_le
import Theorems.hex_f0.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_vGe_iff
import Theorems.hex_c2.hex_61.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_vGe_mono
import Theorems.hex_94.hex_f8.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_vGe_smul
import Theorems.hex_b9.hex_af.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_yProd_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
variable {D : D7} {L : SizeData₂ D} {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (W : TwLoc D Y) (hU : unitBoundAtTwistedPlaces D L X Y K Dx W lev Xe ce sp) : TupleLatticeValuation D L X Y K Dx W lev Xe ce sp := by
  classical
  intro hE μ hUs hT hTied u w hg hμ
  have hU1 := hU hE μ hUs hT hTied u w hg hμ
  set Y' := W.Yt μ with hY'
  set p := D.what₂.places.resChar w with hp
  set G := D.gat u w hg with hG
  have hsub := TopChoiceBounds.bg_VV_sub X K (aL L) (bL L) p
  have hne : (reps X p).Nonempty := by
    unfold reps
    exact (Finset.univ_nonempty (α := HH D)).image _
  obtain ⟨t1, _⟩ := hne
  have hfr : IsFractionRing G.O G.Kf := (G.P.setting (Y'.vOf u w hg t1)).frac_O
  have hp0 : (p : G.O) ≠ 0 := by
    intro h0
    exact LatticeSystems.kp_p_ne_zero G (Y'.vOf u w hg t1) (by rw [h0, map_zero])
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible G.O
  have kz : (Y'.Ch u w hg).chainK D.R.m (0 : G.Fn) = 0 := map_zero ((Y'.Ch u w hg).chainK D.R.m)
  have ka : ∀ A B : G.Fn, (Y'.Ch u w hg).chainK D.R.m (A + B) =
      (Y'.Ch u w hg).chainK D.R.m A + (Y'.Ch u w hg).chainK D.R.m B :=
    fun A B => map_add ((Y'.Ch u w hg).chainK D.R.m) A B
  have ks : ∀ (c : G.O) (A : G.Fn), (Y'.Ch u w hg).chainK D.R.m (c • A) = c • (Y'.Ch u w hg).chainK D.R.m A :=
    fun c A => LinearMap.map_smul_of_tower ((Y'.Ch u w hg).chainK D.R.m) c A
  intro F hF
  have hF1 := hF.1.1
  clear hF
  unfold LatInst.vKge
  rw [TopChoiceBounds.bg_vGe_iff G hϖ]
  induction hF1 using Submodule.span_induction with
  | mem F' h' =>
    obtain ⟨VV', hV', F0, hF0, rfl⟩ := h'
    rw [← TopChoiceBounds.bg_vGe_iff G hϖ, TopChoiceBounds.bg_yProd_smul, ks]
    have h1 := hU1 _ VV' hsub hV' F0 hF0
    have h2 := TopChoiceBounds.bg_vGe_smul G hp0 _ _ _
      (∑ t0 ∈ VV X K (aL L) (bL L) p \ VV', ⌈Sv X K (aL L) (bL L) p t0⌉.toNat) h1
    refine TopChoiceBounds.bg_vGe_mono G _ _ ?_ h2
    have := TopChoiceBounds.bg_gain_le X K (aL L) (bL L) p VV' hV'
    linarith
  | zero => rw [kz]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [ka]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [ks]; exact Submodule.smul_mem _ c ha
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
