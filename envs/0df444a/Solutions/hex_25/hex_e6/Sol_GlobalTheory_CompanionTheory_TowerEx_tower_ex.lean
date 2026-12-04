-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEx.tower_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:09.922583+00:00
-- url     : https://prove2.me/submissions/e8531a84-067a-4494-ac69-54afdca681f5

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_e0.hex_f0.Thm_GlobalTheory_CompanionTheory_TowerEx_core
import Theorems.hex_72.hex_b9.Thm_GlobalTheory_CompanionTheory_TowerEx_exists_kappa
import Theorems.hex_65.hex_8b.Thm_GlobalTheory_CompanionTheory_TowerEx_aToU1_s_eq_mk_oC_of_theta0_sub_mem
import Theorems.hex_1d.hex_bb.Thm_GlobalTheory_CompanionTheory_TowerEx_exists_theta_eq
import Theorems.hex_92.hex_ab.Thm_GlobalTheory_CompanionTheory_TowerEx_pf_ob
import Theorems.hex_19.hex_c2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_eq
import Theorems.hex_0f.hex_68.Thm_CrystallineSemistableComparison_RL_base_ex
import Theorems.hex_b9.hex_81.Thm_CrystallineSemistableComparison_RL_u_mod
import Theorems.hex_c0.hex_c1.Thm_GlobalTheory_CompanionTheory_AdicCompl_exists_isCompl
import Theorems.hex_45.hex_d3.Thm_GlobalTheory_CompanionTheory_ComplReg_isCompl_nonZeroDivisor
import Theorems.hex_fb.hex_79.Thm_GlobalTheory_CompanionTheory_EtaleLift_etLift_of_isAdicComplete
import Theorems.hex_4c.hex_ca.Thm_GlobalTheory_CompanionTheory_EtaleLift_nonempty_lift
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_PerfectRing_pf_of_isCompl
import Theorems.hex_01.hex_f4.Thm_GlobalTheory_CompanionTheory_RootAdjoin_nonempty_rootExt
import Theorems.hex_19.hex_4d.Thm_GlobalTheory_CompanionTheory_RootPerf_root_perf
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerEx
theorem _root_.solution {O : Type} [CommRing O] {F : Fn O} (κ : O →+* OC l) {d : ℕ} (s : F.Small d) :
    Nonempty (Tower κ s) := by
  have hl : l.Prime := Fact.out
  obtain ⟨κf, hκf⟩ := exists_kappa κ
  obtain ⟨L⟩ := GlobalTheory.CompanionTheory.EtaleLift.nonempty_lift s.a (fun k => (s.T k : s.R)) (Ideal.span {pFlat l}) κf s.et
  obtain ⟨X⟩ := GlobalTheory.CompanionTheory.RootAdjoin.nonempty_rootExt l hl L.D L.t
  have hP := GlobalTheory.CompanionTheory.RootPerf.root_perf l hl L.i L.t L.et pf_ob X
  obtain ⟨S, _, g, hc⟩ := GlobalTheory.CompanionTheory.AdicCompl.exists_isCompl X.E (algebraMap L.D X.E (L.i (pFlat l)))
  have hS : CrystallineSemistableComparison.D.Pf l S := GlobalTheory.CompanionTheory.PerfectRing.pf_of_isCompl l X.E S _ g hc hP.1
  have hnz := GlobalTheory.CompanionTheory.ComplReg.isCompl_nonZeroDivisor X.E S _ g hc (hP.2 _ RL.base_ex.2)
  let A : PAlg l :=
    { A := S, s := (g.comp (algebraMap L.D X.E)).comp L.i, perf := ⟨hS.bij⟩, compl := hc.compl, tf := hnz }
  have hJ : EtLift (Ideal.span {(l : A.U) ^ 1}) :=
    GlobalTheory.CompanionTheory.EtaleLift.etLift_of_isAdicComplete _ (by rw [pow_one]; exact A.completeU)
  obtain ⟨c, gT, h1, h2, h3, h4⟩ := core hl.ne_zero s.et L X hc hJ (S := A.A) A.aToU1 (RL.u_mod A).2 A.sharp A.sharpMap_eq
    (A.oC.comp κ) (fun o x hx => by
      have h := (hκf o (WittVector.teichmuller l x)).1 (by rwa [WittVector.teichmuller_coeff_zero])
      exact aToU1_s_eq_mk_oC_of_theta0_sub_mem A x (κ o) h)
  refine ⟨⟨A, gT, h2, c, h1, h3, ?_⟩⟩
  intro B _ o g' ρ ho hcp h0 hs
  have := h4 B o g' ρ ho (fun o' x hx => by
    have h := (hκf o' (WittVector.teichmuller l x)).1 (by rwa [WittVector.teichmuller_coeff_zero])
    obtain ⟨w', e1, e2⟩ := exists_theta_eq _ _ h
    have e3 := hcp o' w' e1
    rw [e2, WittVector.teichmuller_coeff_zero] at e3
    exact e3) h0 hs
  simp only [pow_one] at this
  exact this
end GlobalTheory.CompanionTheory.TowerEx
