-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_proof_677063f20d22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:07:59.882134+00:00
-- url     : https://prove2.me/submissions/fa7ed938-96db-467c-bd10-1a695bfa7db8

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_51.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassReplace
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_92.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceKappa
import Definitions.hex_d4.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplace
import Theorems.hex_0e.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_ell_anti_bb981a66f439
import Theorems.hex_38.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_formNonneg_mono_66d7340dfa49
import Theorems.hex_22.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_formNonneg_kaehler_6804f644c203
import Theorems.hex_37.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_mInt_nonneg_of_compl_9dfb231b2e3d
import Theorems.hex_d2.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_levi_smul__c06808b12bdb
import Theorems.hex_c4.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_mixedForms_eq_cons_46a2653acdaf
import Theorems.hex_1b.hex_91.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_divInt_linear_85e8a8ea6447
import Theorems.hex_6a.hex_15.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_greenEp_eq_off_ebf258da4e26
import Theorems.hex_ae.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_greenEp_nonneg_f51ebca4ff54
import Theorems.hex_49.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_interior_zeroSet_8cc36eb220aa
import Theorems.hex_d7.hex_df.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_isPotential_kappaEp_69cf31bf25b9
import Theorems.hex_60.hex_73.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_kappaEp_formNonneg_d957b16ff8ce
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_smooth_logNormSqAdd_305424940d4e
import Theorems.hex_3f.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_zeroSet_analytic_e0a7e0041fdb
import Theorems.hex_55.hex_42.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_abs_le_global_f507302d4074
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_6f.hex_18.Thm_ReciprocityTheory_AnForm_M_byPartsSymm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_45.hex_f3.Thm_ReciprocityTheory_AnForm_M_poincareLelong
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable logNormSec)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GreenMassReplace
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace GreenMassReplace
theorem _root_.solution : GreenMassReplace.Statement := by
  intro D W _ _ _ S
  obtain ⟨Cκ, hCκ0, hκ⟩ := kappaEp_formNonneg S.Om S.L_pot S.s_sec
  refine ⟨Cκ, hCκ0, fun a ha t₀ ht₀ hℓ₀ => ?_⟩
  have hform₀ := S.form ⟨a, ha⟩ t₀ ht₀ hℓ₀
  set ut : W → ℝ := fun x => S.u ⟨a, ha⟩ t₀ x + S.C * errE S.C t₀ with hutdef
  have hut : S.A.Smooth ut := fun j => (hform₀.2 j).add contDiffOn_const
  have hutpot : IsPotential S.A (LocPot.ofFun ut) := ReciprocityTheory.AnForm.M.isPotential_ofFun _ _ hut
  obtain ⟨K, hK0, hK⟩ := levi_abs_le_global S.A isCompact_univ (LocPot.ofFun ut) S.Om.pot hutpot
    S.Om.isPot S.Om.pos
  refine ⟨K, hK0, fun ε t hε _ ht htt => ?_⟩
  have hℓ : S.ell₀ ≤ ell t := hℓ₀.trans (ell_anti ht htt)

  have hTpot : ∀ j, IsPotential S.A (S.T t j) := fun j =>
    ReciprocityTheory.AnForm.M.isPotentialAdd S.A _ _ (S.form j t ht hℓ).1.th_pot
      (ReciprocityTheory.AnForm.M.isPotential_ofFun _ _ (S.form j t ht hℓ).2)
  have hTnn : ∀ j, FormNonneg S.A S.Yo (S.T t j) := fun j => (S.form j t ht hℓ).1.nonneg
  set Φ' := S.rest a t with hΦ'
  have hΦpot : ∀ i, IsPotential S.A (Φ' i) := by
    intro i
    simp only [hΦ', UIData.rest, restForms]
    split_ifs
    · exact hTpot _
    · exact S.Om.isPot
  have hΦnn : ∀ i, FormNonneg S.A S.Yo (Φ' i) := by
    intro i
    simp only [hΦ', UIData.rest, restForms]
    split_ifs
    · exact hTnn _
    · exact formNonneg_kaehler S.Om S.Yo
  have hcons : ∀ P, IsPotential S.A P →
      ∀ i, IsPotential S.A ((Fin.cons P Φ' : Fin (D + 1) → LocPot W) i) := by
    intro P hP i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hP
    · simpa using hΦpot j
  have hconsnn : ∀ P, FormNonneg S.A S.Yo P →
      ∀ i, FormNonneg S.A S.Yo ((Fin.cons P Φ' : Fin (D + 1) → LocPot W) i) := by
    intro P hP i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hP
    · simpa using hΦnn j
  have hκpot := isPotential_kappaEp S.L_pot S.s_sec hε
  have hOmK : ∀ c : ℝ, IsPotential S.A (S.Om.pot.rsmul c) := fun c =>
    ReciprocityTheory.AnForm.M.isPotentialRsmul S.A c _ S.Om.isPot

  set u := S.u ⟨a, ha⟩ t with hudef
  have hu : S.A.Smooth u := (S.form ⟨a, ha⟩ t ht hℓ).2
  have hut_c : Continuous ut := ReciprocityTheory.AnForm.M.PLAux.smooth_continuous hut
  have hu_c : Continuous u := ReciprocityTheory.AnForm.M.PLAux.smooth_continuous hu
  set g := S.gap a ha t₀ t with hgdef
  have hg_eq : g = fun x => ut x - u x := rfl
  have hg_c : Continuous g := by rw [hg_eq]; exact hut_c.sub hu_c
  have hgnn : ∀ x, 0 ≤ g x := fun x => by
    have := S.mono ⟨a, ha⟩ t t₀ ht htt hℓ₀ x
    rw [hg_eq]
    simp only [hutdef, hudef]
    linarith
  have hu_eq : (fun x => -1 * g x + ut x) = u := by
    funext x
    rw [hg_eq]
    ring
  set F := logNormSqAdd S.L S.s ε with hFdef
  have hF : S.A.Smooth F := smooth_logNormSqAdd S.L_pot S.s_sec hε
  have hF_c : Continuous F := ReciprocityTheory.AnForm.M.PLAux.smooth_continuous hF
  have hint : ∀ P, IsPotential S.A P → ∀ f : W → ℝ, Continuous f →
      MIntegrable S.A (Fin.cons P Φ') f := fun P hP f hf =>
    ReciprocityTheory.AnForm.M.mIntegrableCont S.A _ (hcons P hP) f hf

  have sA : mInt S.A (Fin.cons (kappaEp S.L S.s ε) Φ') u =
      mInt S.A (Fin.cons (kappaEp S.L S.s ε) Φ') ut -
        mInt S.A (Fin.cons (kappaEp S.L S.s ε) Φ') g := by
    have h := ReciprocityTheory.AnForm.M.mIntLinear S.A _ (hcons _ hκpot) (-1) g ut
      (hint _ hκpot g hg_c) (hint _ hκpot ut hut_c)
    rw [hu_eq] at h
    linarith

  have sB : 0 ≤ mInt S.A (Fin.cons (kappaEp S.L S.s ε) Φ') g +
      Cκ * mInt S.A (Fin.cons S.Om.pot Φ') g := by
    have hPpot : IsPotential S.A (kappaEp S.L S.s ε + S.Om.pot.rsmul Cκ) :=
      ReciprocityTheory.AnForm.M.isPotentialAdd S.A _ _ hκpot (hOmK Cκ)
    have h0 := mInt_nonneg_of_compl S.A S.Yo S.bd_analytic S.bd_interior _ (hcons _ hPpot)
      (hconsnn _ (formNonneg_mono (hκ ε hε))) g hgnn
    rw [ReciprocityTheory.AnForm.M.mIntAdd S.A _ _ Φ' hκpot (hOmK Cκ) hΦpot g (hint _ hκpot g hg_c)
      (hint _ (hOmK Cκ) g hg_c),
      ReciprocityTheory.AnForm.M.mIntRsmul S.A Cκ S.Om.pot Φ' S.Om.isPot hΦpot g] at h0
    exact h0

  have sC : S.divInt Φ' u = S.divInt Φ' ut - S.divInt Φ' g := by
    have h := divInt_linear S Φ' hΦpot (-1) hg_c hut_c
    rw [hu_eq] at h
    linarith

  set H : W → ℝ := fun x => -2 * logNormSec S.L S.s x + F x with hHdef
  have hlns : ∀ P, IsPotential S.A P → MIntegrable S.A (Fin.cons P Φ') (logNormSec S.L S.s) :=
    fun P hP => ReciprocityTheory.AnForm.M.logNormIntegrable S.A S.L S.s S.mult S.comp S.L_pot S.s_sec
      S.s_snc _ (hcons P hP)
  have sD : mInt S.A (Fin.cons (kappaEp S.L S.s ε) Φ') ut - 2 * S.divInt Φ' ut =
      mInt S.A (Fin.cons (LocPot.ofFun ut) Φ') H := by
    have hL2 := ReciprocityTheory.AnForm.M.isPotentialRsmul S.A 2 S.L S.L_pot
    have hFpot : IsPotential S.A (LocPot.ofFun F) := ReciprocityTheory.AnForm.M.isPotential_ofFun _ _ hF
    have hadd := ReciprocityTheory.AnForm.M.mIntAdd S.A (S.L.rsmul 2) (LocPot.ofFun F) Φ' hL2 hFpot hΦpot ut
      (hint _ hL2 ut hut_c) (hint _ hFpot ut hut_c)
    have hrs := ReciprocityTheory.AnForm.M.mIntRsmul S.A 2 S.L Φ' S.L_pot hΦpot ut
    have hbp := ReciprocityTheory.AnForm.M.byPartsSymm S.A ut F hut hF Φ' hΦpot
    have hpl := ReciprocityTheory.AnForm.M.poincareLelong S.A S.L S.s S.mult S.comp S.B S.L_pot S.s_sec
      S.s_snc S.B_holo ut hut Φ' hΦpot
    have hlin := ReciprocityTheory.AnForm.M.mIntLinear S.A _ (hcons _ hutpot) (-2) (logNormSec S.L S.s) F
      (hlns _ hutpot) (hint _ hutpot F hF_c)
    have hk : kappaEp S.L S.s ε = S.L.rsmul 2 + LocPot.ofFun F := rfl
    have hdiv : S.divInt Φ' ut = ∑ k, (S.mult k : ℝ) * mInt (S.B k)
        (fun i => (Φ' i).pullback Subtype.val continuous_subtype_val) (ut ∘ Subtype.val) := rfl
    rw [hk, hadd, hrs, hbp, hdiv]
    rw [show (fun x => -2 * logNormSec S.L S.s x + F x) = H from rfl] at hlin
    rw [hlin]
    linarith

  have hZ := zeroSet_analytic (A := S.A) S.s_sec
  have hZi := interior_zeroSet S.s_sec S.s_snc
  have hGH : ∀ x ∉ zeroSet S.s, S.green ε x = H x := fun x hx =>
    greenEp_eq_off S.L S.s hε hx
  have hHint : ∀ P, IsPotential S.A P → MIntegrable S.A (Fin.cons P Φ') H := by
    intro P hP j K' hK' hKc
    have h1 := hlns P hP j K' hK' hKc
    have h2 := hint P hP F hF_c j K' hK' hKc
    exact IntegrableOn.congr_fun ((h1.const_mul (-2)).add h2)
      (fun y _ => by simp only [hHdef, Pi.add_apply]; ring) hKc.measurableSet
  have hPnn : FormNonneg S.A Set.univ ((LocPot.ofFun ut).rsmul (-1) + S.Om.pot.rsmul K) := by
    intro x k y hy w
    have hyt : y ∈ (S.A.chart k).target := hy.1
    have hyΩ : (S.A.chart k).symm y ∈ S.Om.pot.U x := hy.2.2.2
    have hu2 : ContDiffAt ℝ 2 ((LocPot.ofFun ut).φ x ∘ (S.A.chart k).symm) y :=
      ReciprocityTheory.AnForm.M.pot_contDiffAt_two hutpot x k hyt trivial
    have hΨ2 : ContDiffAt ℝ 2 (S.Om.pot.φ x ∘ (S.A.chart k).symm) y :=
      ReciprocityTheory.AnForm.M.pot_contDiffAt_two S.Om.isPot x k hyt hyΩ
    have hsum : ((LocPot.ofFun ut).rsmul (-1) + S.Om.pot.rsmul K).φ x ∘ (S.A.chart k).symm =
        fun z => (fun z' => -1 * ((LocPot.ofFun ut).φ x ∘ (S.A.chart k).symm) z') z +
          K * (S.Om.pot.φ x ∘ (S.A.chart k).symm) z := rfl
    rw [hsum, levi_add_smul K (contDiffAt_const.mul hu2) hΨ2 w, levi_smul' (-1) hu2 w]
    have hb := abs_le.mp (hK x k y ⟨hyt, trivial, hyΩ⟩ w)
    linarith [hb.2]
  have sE : 0 ≤ -mInt S.A (Fin.cons (LocPot.ofFun ut) Φ') H +
      K * mInt S.A (Fin.cons S.Om.pot Φ') H := by
    have hm1 := ReciprocityTheory.AnForm.M.isPotentialRsmul S.A (-1) _ hutpot
    have hPpot : IsPotential S.A ((LocPot.ofFun ut).rsmul (-1) + S.Om.pot.rsmul K) :=
      ReciprocityTheory.AnForm.M.isPotentialAdd S.A _ _ hm1 (hOmK K)
    have h0 := mInt_nonneg_of_compl S.A S.Yo S.bd_analytic S.bd_interior _ (hcons _ hPpot)
      (hconsnn _ (formNonneg_mono hPnn)) (S.green ε)
      (fun x => GreenMassReplace.greenEp_nonneg S.L S.s hε x)
    rw [ReciprocityTheory.AnForm.M.mIntCongrNull S.A _ (zeroSet S.s) hZ hZi (S.green ε) H hGH,
      ReciprocityTheory.AnForm.M.mIntAdd S.A _ _ Φ' hm1 (hOmK K) hΦpot H (hHint _ hm1) (hHint _ (hOmK K)),
      ReciprocityTheory.AnForm.M.mIntRsmul S.A (-1) _ Φ' hutpot hΦpot H,
      ReciprocityTheory.AnForm.M.mIntRsmul S.A K S.Om.pot Φ' S.Om.isPot hΦpot H] at h0
    linarith

  have hperm : ∀ f : W → ℝ, mInt S.A (mixedForms S.Om.pot (S.T t) a) f =
      mInt S.A (Fin.cons S.Om.pot Φ') f := fun f => by
    rw [mixedForms_eq_cons S.Om.pot (S.T t) a ha, ReciprocityTheory.AnForm.M.mIntSymm]
    rfl
  have hJ : S.J a ε t = mInt S.A (Fin.cons S.Om.pot Φ') H := by
    rw [← ReciprocityTheory.AnForm.M.mIntCongrNull S.A _ (zeroSet S.s) hZ hZi (S.green ε) H hGH]
    exact hperm _
  have hW : S.errW a ha t₀ t = mInt S.A (Fin.cons S.Om.pot Φ') g := hperm _
  have hP : S.plTerm a ha ε t = mInt S.A (Fin.cons (kappaEp S.L S.s ε) Φ') u -
      2 * S.divInt Φ' u := rfl
  have hD : S.errDiv a ha t₀ t = S.divInt Φ' g := rfl
  rw [hP, hJ, hW, hD, sA, sC]
  nlinarith [sA, sB, sC, sD, sE]
end GreenMassReplace
end GroundTheory.Heights₂.Heights.AnalyticLimit
