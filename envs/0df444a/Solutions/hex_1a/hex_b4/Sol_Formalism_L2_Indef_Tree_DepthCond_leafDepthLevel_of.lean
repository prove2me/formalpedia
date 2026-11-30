-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthCond.leafDepthLevel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:02:37.84625+00:00
-- url     : https://prove2.me/submissions/e4ba4754-223f-4950-8b96-63fd3818baeb

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_05.hex_44.Thm_Formalism_EigenvalueLevelCeiling_plc_conjPl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Module NumberField IsDedekindDomain
namespace Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions
section Record
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
private lemma two_mem_small_nd (Nd : NumDatum) : 2 ∈ Nd.H.small := by
  show 2 ∈ Nd.H.QS.primeFactors
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    dvd_trans (dvd_pow_self 2 (by omega)) Nd.H.tower_dvd, Nd.H.QS_pos.ne'⟩
private lemma level_at (O : OnObj S P c) (TO : ℕ) (e₁ e₂ : HeightOneSpectrum (𝓞 K) → ℕ)
    (ν : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (cR : RoundCore) (cL : LevelCore) (tT : TieT O TO) (hT : 1 ≤ TO)
    (v : HeightOneSpectrum (𝓞 K)) (j : Bs.J) (he1 : 1 ≤ e₁ v) (he2 : 1 ≤ e₂ v) (hram : ramw v = (e₁ v : ℤ) * (e₂ v : ℤ))
    (hE : (O.E v j : ℤ) ≤ (e₁ v : ℤ) * ⌈(e₂ v : ℝ) * O.T * (ν v j + 1)⌉)
    (h2 : (2 : ℝ) ≤ e₂ v) (hTν : O.T * ν v j < 1 / 2)
    (hσ : ∃ s : ℝ, 0 ≤ s ∧ (vw v (O.σ v j) : ℝ) / (ramw v : ℝ) = O.nn v j + s) :
    O.e0 v j ≤ 2 * O.T - O.nn v j := by
  obtain ⟨s, hs0, hs⟩ := hσ
  have hT1 : (1 : ℝ) ≤ O.T := by rw [tT]; exact_mod_cast hT
  have hr : ((ramw v : ℤ) : ℝ) = (e₁ v : ℝ) * (e₂ v : ℝ) := by rw [hram]; push_cast; ring
  have hround := cR (e₁ v) (e₂ v) (O.T * (ν v j + 1)) (O.E v j) he1 he2 (by rw [← mul_assoc]; exact hE)
  have hlev := cL (e₂ v) O.T (ν v j) s (O.nn v j) ((O.E v j : ℝ) / ((e₁ v : ℝ) * (e₂ v : ℝ)))
    h2 hT1 hTν hs0 hround
  have he0 : O.e0 v j = (O.E v j : ℝ) / ((e₁ v : ℝ) * (e₂ v : ℝ)) - (O.nn v j + s) := by
    rw [← hs, ← hr]
    simp only [OnObj.e0, sub_div]
  rw [he0]
  exact hlev
end Record
end Formalism.L2.Indef.Tree.DepthCond
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
namespace Formalism.L2.Indef.Tree.DepthCond
theorem _root_.solution (N : IndefNum Bs) (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ) (TO : ℕ)
    (e₁ e₂ : HeightOneSpectrum (𝓞 K) → ℕ) (ν : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (DL Dk : Bs.J → ℝ)
    (cR : RoundCore) (cN : NuLevelCore) (cL : LevelCore) (cF : FjPCore)
    (hPg : LeafPage O) (tT : TieT O TO) (hT : 1 ≤ TO) (tE : TieE O e₁ e₂ ν) (tF : ContentEqualsDatumContent N Nd ι) (tP : TiePrimes O Nd)
    (iν : NuLevel O ν DL) (iD : DegScale O DL Dk) (iP : DegLevelPage O Dk) (iR : RamLevel O e₂) (iS : SigmaLevel O)
    (iN : NnLevel O Nd ι) :
    LeafDepthLevel N O := by
  obtain ⟨hC, hk, hm, hf, hT0, hSc, heta, hbp, hvd, hNc, hg1p, hg2p, hq1p, hddp, hg12, hqd, hqg1, hqg2,
    hdg1, hdg2, hg1s, hg2s, hq1s, hdds, hx⟩ := hPg
  obtain ⟨tg1, tg2, tq, td, tsm⟩ := tP
  have h2s : 2 ∈ O.sm := by rw [tsm]; exact two_mem_small_nd Nd
  intro w hw hpl j
  have hpr : (plc w).Prime := by rcases hpl with h | h <;> rw [h] <;> assumption
  have hne : plc w ≠ 2 := fun h2 => by
    rcases hpl with h | h
    · exact hg1s (by rw [← h, h2]; exact h2s)
    · exact hg2s (by rw [← h, h2]; exact h2s)
  have hp3 : (3 : ℝ) ≤ (plc w : ℝ) := by
    have := hpr.two_le
    have h3 : 3 ≤ plc w := by omega
    exact_mod_cast h3
  have hbad : plc w ∈ O.Bad := by
    unfold OnObj.Bad
    rcases hpl with h | h <;> simp [h]
  have key : ∀ v, plc v = plc w → (2 : ℝ) ≤ e₂ v →
      (∃ s : ℝ, 0 ≤ s ∧ (vw v (O.σ v j) : ℝ) / (ramw v : ℝ) = O.nn v j + s) →
      ν v j ≤ DL j / ((plc w : ℝ) - 1) →
      (1 ≤ e₁ v ∧ 1 ≤ e₂ v ∧ ramw v = (e₁ v : ℤ) * (e₂ v : ℤ) ∧ ∀ j, (O.E v j : ℤ) ≤
        (e₁ v : ℤ) * ⌈(e₂ v : ℝ) * O.T * (ν v j + if plc v ∈ O.Bad then 1 else 0)⌉) →
      O.e0 v j ≤ 2 * O.T - O.nn v j := by
    intro v hv he2 hσ hν hq
    obtain ⟨he1, he2', hram, hE⟩ := hq
    have hE' := hE j
    rw [if_pos (by rw [hv]; exact hbad)] at hE'
    have hTν : O.T * ν v j < 1 / 2 := by
      have hDk := iP j
      rcases hpl with h | h
      · exact cN (plc w) O.T (ν v j) (DL j) (Dk j) hp3 hT0 hν (iD j) (by rw [h]; exact hDk.1)
      · exact cN (plc w) O.T (ν v j) (DL j) (Dk j) hp3 hT0 hν (iD j) (by rw [h]; exact hDk.2)
    exact level_at O TO e₁ e₂ ν cR cL tT hT v j he1 he2' hram hE' he2 hTν hσ
  have hr := iR w hw hpl
  have hν := iν w hw hpl j
  have hs := iS w hw hpl j
  have htE := tE w hw
  refine ⟨key w rfl (by linarith [hr.1]) hs.1 hν.1 htE.1,
    key (conjPl w) (plc_conjPl w) (by linarith [hr.2]) hs.2 hν.2 htE.2, ?_⟩
  rw [iN w hw hpl j, tF w j]
  have hFj : Nd.Fj (ι j) w = Nd.FTypeG (ι j) := by
    show Nd.FjP (ι j) (plc w) = _
    refine (cF Nd (ι j) (plc w)).1 ?_
    rcases hpl with h | h
    · left; rw [h, tg1]
    · right; rw [h, tg2]
  rw [hFj]
  simp only [NumDatum.FTypeG]
  ring
end Formalism.L2.Indef.Tree.DepthCond
