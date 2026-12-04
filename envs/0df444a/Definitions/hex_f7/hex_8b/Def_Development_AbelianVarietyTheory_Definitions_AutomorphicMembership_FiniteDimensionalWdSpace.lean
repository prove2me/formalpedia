-- Prove2me | Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:57:45.626275+00:00
-- url     : https://prove2.me/theorems/f78bea08-c7b8-54cd-a09c-3fa34582199a
-- title:
--   Finite Dimensional Wd Space
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Wd Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteDimensionalWdSpace.lean

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_Pst_IsPst_finiteDimensional
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_03.hex_1c.Thm_GlobalTheory_Pst_finiteDimensional_letter
import Theorems.hex_1e.hex_05.Thm_GlobalTheory_Pst_isNilpotent_monD
import Theorems.hex_a1.hex_58.Thm_GlobalTheory_Pst_isSmooth_weilD
import Theorems.hex_21.hex_be.Thm_GlobalTheory_Pst_isUnit_tB
import Theorems.hex_af.hex_f0.Thm_GlobalTheory_Pst_letterMk_smul
import Theorems.hex_65.hex_e3.Thm_GlobalTheory_Pst_monD_mulD
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d7.hex_a0.Thm_GlobalTheory_Pst_span_letterMk
import Theorems.hex_8c.hex_7d.Thm_GlobalTheory_Pst_weilD_monD
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_Pst_weilD_mulD
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_a1.hex_73.Thm_GlobalTheory_WeilDeligne_exists_frobenius_semisimplification
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
namespace GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
@[reducible] def algC (LL : FinExt l) : Algebra ↥LL.1 ℂ :=
  (ι.toRingHom.comp (algebraMap ↥LL.1 (Om l))).toAlgebra
def urC : ↥(MaximalUnramifiedExtension l) →+* ℂ := ι.toRingHom.comp (algebraMap ↥(MaximalUnramifiedExtension l) (Om l))
section Space
variable {K LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V)
abbrev WDSpace : Type :=
  @Letter ↥LL.1 ↥(MaximalUnramifiedExtension l) ↥(Dpst P ρ) _ _ _ _ (mulD P ρ) ℂ _ (algC ι LL) (urC ι)
def wdMk (x : ↥(Dpst P ρ)) : WDSpace P ι ρ :=
  @letterMk ↥LL.1 ↥(MaximalUnramifiedExtension l) ↥(Dpst P ρ) _ _ _ _ (mulD P ρ) ℂ _ (algC ι LL) (urC ι) x
def wdMap (T : End ↥LL.1 ↥(Dpst P ρ)) (hT : ∀ c, T * mulD P ρ c = mulD P ρ c * T) :
    End ℂ (WDSpace P ι ρ) :=
  @letterMap ↥LL.1 ↥(MaximalUnramifiedExtension l) ↥(Dpst P ρ) _ _ _ _ (mulD P ρ) ℂ _ (algC ι LL) (urC ι) T hT
@[simp] theorem wdMap_mk (T : End ↥LL.1 ↥(Dpst P ρ)) (hT : ∀ c, T * mulD P ρ c = mulD P ρ c * T)
    (x : ↥(Dpst P ρ)) : wdMap P ι ρ T hT (wdMk P ι ρ x) = wdMk P ι ρ (T x) := rfl
@[simp] theorem wdMk_zero : wdMk P ι ρ 0 = 0 := letI := algC ι LL; letterMk_zero _ _ _
theorem wdMk_smul (a : ↥LL.1) (x : ↥(Dpst P ρ)) :
    wdMk P ι ρ (a • x) = ι (a : Om l) • wdMk P ι ρ x :=
  letI := algC ι LL; letterMk_smul _ _ _ a x
theorem span_wdMk : Submodule.span ℂ (Set.range (wdMk P ι ρ)) = ⊤ :=
  letI := algC ι LL; span_letterMk _ _ _
theorem wd_ext {f g : End ℂ (WDSpace P ι ρ)} (h : ∀ x, f (wdMk P ι ρ x) = g (wdMk P ι ρ x)) : f = g :=
  LinearMap.ext_on_range (span_wdMk P ι ρ) h
def wdN : End ℂ (WDSpace P ι ρ) := wdMap P ι ρ (monD P ρ) (monD_mulD P ρ)
@[simp] theorem wdN_mk (x : ↥(Dpst P ρ)) : wdN P ι ρ (wdMk P ι ρ x) = wdMk P ι ρ (monD P ρ x) := rfl
instance finiteDimensional_wdSpace [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)] :
    FiniteDimensional ℂ (WDSpace P ι ρ) :=
  letI := algC ι LL
  finiteDimensional_letter _ _ _
    (fun i => (toUr P ρ).symm (finBasis ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) i)) fun x =>
      ⟨_, ((finBasis ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)).sum_repr (toUr P ρ x)).symm⟩
theorem isNilpotent_wdN [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)] : IsNilpotent (wdN P ι ρ) := by
  obtain ⟨n, hn⟩ := isNilpotent_monD (P := P) (ρ := ρ)
  have hp : ∀ (k : ℕ) x, (wdN P ι ρ ^ k) (wdMk P ι ρ x) = wdMk P ι ρ ((monD P ρ ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, wdN_mk, ih]
  exact ⟨n, wd_ext P ι ρ fun x => by rw [hp, hn]; simp⟩
variable {P ρ} in

theorem IsPst.finite [FiniteDimensional ↥LL.1 V] (hV : IsPst P ρ) :
    FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) :=
  haveI := LL.2
  haveI : FiniteDimensional ℚ_[l] V := Module.Finite.trans ↥LL.1 V
  hV.finiteDimensional
end Space
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
section Param
variable [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw)
  {LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V)
def trivWD (a : ℕ) : WD h := WD.mk (WDRep.diag h fun _ : Fin a => 1)
@[simp] theorem lpDim_trivWD (a : ℕ) : (trivWD h a).lpDim = a := by simp [trivWD]
section Fin
variable [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)]
def wdRho : Representation ℂ ↥(Weil h) (WDSpace P ι ρ) where
  toFun σ := wdMap P ι ρ (weilD Bw h P ρ σ) (weilD_mulD Bw h P ρ hj σ)
  map_one' := wd_ext P ι ρ fun x => by simp
  map_mul' σ τ := wd_ext P ι ρ fun x => by simp
@[simp] theorem wdRho_mk (σ : ↥(Weil h)) (x : ↥(Dpst P ρ)) :
    wdRho P ι Bw h hj ρ σ (wdMk P ι ρ x) = wdMk P ι ρ (weilD Bw h P ρ σ x) := rfl
theorem isSmooth_wdRho : IsSmooth (wdRho P ι Bw h hj ρ) :=
  (isSmooth_weilD Bw h P ρ hj).of_le fun σ hσ => wd_ext P ι ρ fun x => by simp [hσ]
theorem wdRho_wdN (σ : ↥(Weil h)) : wdRho P ι Bw h hj ρ σ * wdN P ι ρ =
    ((normV w : ℕ) : ℂ) ^ deg σ • (wdN P ι ρ * wdRho P ι Bw h hj ρ σ) :=
  wd_ext P ι ρ fun x => by
    have h1 := LinearMap.congr_fun (weilD_monD Bw h P ρ hj σ) x
    rw [End.mul_apply, LinearMap.smul_apply, End.mul_apply] at h1
    have e : ι (((((normV w : ℕ) : ↥LL.1) ^ deg σ : ↥LL.1)) : Om l) = ((normV w : ℕ) : ℂ) ^ deg σ :=
      (map_zpow₀ (ι.toRingHom.comp (algebraMap ↥LL.1 (Om l))) ((normV w : ℕ) : ↥LL.1) (deg σ)).trans
        (by rw [map_natCast])
    have h2 := congrArg (wdMk P ι ρ) h1
    rw [wdMk_smul, e] at h2
    exact h2
def wdRep : WDRep h (WDSpace P ι ρ) :=
  (exists_frobenius_semisimplification E Ω A w h _ (wdRho P ι Bw h hj ρ) (wdN P ι ρ)
    (isSmooth_wdRho P ι Bw h hj ρ) (isNilpotent_wdN P ι ρ) (wdRho_wdN P ι Bw h hj ρ)).choose
theorem wdRep_spec : ∃ u : (End ℂ (WDSpace P ι ρ))ˣ, (wdRep P ι Bw h hj ρ).N = wdN P ι ρ ∧
    IsNilpotent ((u : End ℂ (WDSpace P ι ρ)) - 1) ∧ Commute (u : End ℂ (WDSpace P ι ρ)) (wdN P ι ρ) ∧
    (∀ σ, Commute (u : End ℂ (WDSpace P ι ρ)) (wdRho P ι Bw h hj ρ σ)) ∧
    ∀ σ, wdRho P ι Bw h hj ρ σ = (wdRep P ι Bw h hj ρ).ρ σ *
      ((u ^ deg σ : (End ℂ (WDSpace P ι ρ))ˣ) : End ℂ (WDSpace P ι ρ)) :=
  (exists_frobenius_semisimplification E Ω A w h _ (wdRho P ι Bw h hj ρ) (wdN P ι ρ)
    (isSmooth_wdRho P ι Bw h hj ρ) (isNilpotent_wdN P ι ρ) (wdRho_wdN P ι Bw h hj ρ)).choose_spec
@[simp] theorem wdRep_N : (wdRep P ι Bw h hj ρ).N = wdN P ι ρ :=
  (wdRep_spec P ι Bw h hj ρ).choose_spec.1
end Fin
variable [FiniteDimensional ↥LL.1 V]
open Classical in

def wdPst : WD h :=
  if hV : IsPst P ρ then haveI := hV.finite; WD.mk (wdRep P ι Bw h hj ρ) else trivWD h (finrank ↥LL.1 V)
variable {P ρ}
end Param
section Model
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {a : ℕ}
  (r : ↥Gw →* GL (Fin a) (Om l))
def IsModel (LL' : FinExt l) (r' : ↥Gw →* GL (Fin a) ↥LL'.1) : Prop :=
  Bw.LL.1 ≤ LL'.1 ∧ Formalism.MainNotions.N.mapRep (algebraMap ↥LL'.1 (Om l)) r' = r
def IsCrysAt : Prop := ∃ LL' r', IsModel Bw r LL' r' ∧ Bw.IsCrysE P LL' r'
def IsPotCrysAt : Prop := ∃ LL' r', IsModel Bw r LL' r' ∧ Bw.IsPotCrysE P LL' r'
def IsdRAt : Prop := ∃ LL' r', IsModel Bw r LL' r' ∧ Bw.IsdRE P LL' r'
def IsPstAt : Prop := ∃ LL' r', IsModel Bw r LL' r' ∧ IsPst P (Bw.repE LL' r')
def IsInduced (τ : E →+* Om l) {LL' : FinExt l} (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1) : Prop :=
  ∀ x : E, τ x = ((τ' ⟨Bw.j (algebraMap E Ω x), Bw.j_E x⟩ : ↥LL'.1) : Om l)
def IsJumpsAt (τ : E →+* Om l) (J : Multiset ℤ) : Prop :=
  ∃ LL' r', IsModel Bw r LL' r' ∧ Bw.IsdRE P LL' r' ∧ ∃ τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1,
    IsInduced Bw τ τ' ∧ ∀ n : ℤ, (J.count n : ℤ) = Bw.multE P LL' r' τ' n
end Model
section At
variable [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {a : ℕ}
  (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l))
open Classical in

def wdAt : WD h :=
  if hr : IsPstAt P Bw r then wdPst P ι Bw h hj (Bw.repE hr.choose hr.choose_spec.choose) else trivWD h a
variable {P r}
end At
section Global
variable (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
  (br : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (pl w)) O)
  {a : ℕ} (r : G E Ω →* GL (Fin a) (Om l))
abbrev resDec (w : HeightOneSpectrum (𝓞 E)) : ↥(Dec (F := E) (pl w)) →* GL (Fin a) (Om l) :=
  r.comp (Dec (F := E) (pl w)).subtype
def IsCrysW (w : HeightOneSpectrum (𝓞 E)) : Prop := ∃ hw, IsCrysAt P (br w hw) (resDec pl r w)
def IsPotCrysW (w : HeightOneSpectrum (𝓞 E)) : Prop := ∃ hw, IsPotCrysAt P (br w hw) (resDec pl r w)
def IsdRW (w : HeightOneSpectrum (𝓞 E)) : Prop := ∃ hw, IsdRAt P (br w hw) (resDec pl r w)
def IsJumpsW (τ : E →+* Om l) (J : Multiset ℤ) : Prop :=
  ∃ w hw, IsJumpsAt P (br w hw) (resDec pl r w) τ J
open Classical in

def jumpsW (τ : E →+* Om l) : Multiset ℤ :=
  if hJ : ∃ J, IsJumpsW P pl br r τ J then hJ.choose else 0
def wdL [IsAlgClosure E Ω] (hpl : ∀ w, IsPlaceOver (pl w) w) (hbr : ∀ w hw, Induces (br w hw))
    (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ placesOver E l) : WD (hpl w) :=
  wdAt P ι (br w hw) (hpl w) (hbr w hw) (resDec pl r w)
end Global
section Examples
variable (K : FinExt l)
def tInv : P.R.B := ((isUnit_tB P).unit⁻¹ : P.R.Bˣ)
def tateRep : Representation ℚ_[l] ↥(GK K) (ℚ_[l] × ℚ_[l]) where
  toFun g := LinearMap.prod ((P.χQ (g : GQ l) : ℚ_[l]) • LinearMap.fst ℚ_[l] ℚ_[l] ℚ_[l] +
    (kummer P (g : GQ l) : ℚ_[l]) • LinearMap.snd ℚ_[l] ℚ_[l] ℚ_[l]) (LinearMap.snd ℚ_[l] ℚ_[l] ℚ_[l])
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [kummer_mul, add_comm]
def tateX : (ℚ_[l] × ℚ_[l]) ⊗[ℚ_[l]] Bst P := (1, 0) ⊗ₜ C (tInv P)
def tateY : (ℚ_[l] × ℚ_[l]) ⊗[ℚ_[l]] Bst P := (0, 1) ⊗ₜ 1 - (1, 0) ⊗ₜ (C (tInv P) * X)
example (ρ : Representation ℚ_[l] ↥(GK K) (Fin 0 → ℚ_[l])) : IsPst P ρ := by
  have : Subsingleton (DpstUr P ρ) := inferInstanceAs (Subsingleton ↥(Dpst P ρ))
  rw [IsPst, rank_subsingleton', rank_subsingleton']
end Examples
end GlobalTheory.Pst


