-- Prove2me | Definitions.hex_9e.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FlagSectionAction
-- name    : Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FlagSectionAction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T19:53:20.804442+00:00
-- url     : https://prove2.me/theorems/9e37506e-1e68-4c29-80f3-384679a1aa44
-- title:
--   Flag Section Action
-- statement:
--   Definitions and structural lemmas for Flag Section Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/FlagSectionAction.lean

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_04.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefMemFlagSec
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_29.hex_8b.Thm_Formalism_L2_Pj_FJ_orbDom_of_latZ
import Theorems.hex_84.hex_90.Thm_Formalism_L2_Pj_FJ_rdOrbInt_of_latZ
import Theorems.hex_0b.hex_07.Thm_Formalism_L2_Pj_FJ_xcFD_lat
import Theorems.hex_05.hex_5f.Thm_Formalism_L2_Pj_IsNormOn_of_goodOf
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_cc.hex_f9.Thm_Formalism_L2_Pj_isNormOn_l2C
import Theorems.hex_3c.hex_7a.Thm_Formalism_L2_Pj_isNormOn_supC
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet
import Theorems.hex_50.hex_40.Thm_Formalism_L2_Pj_l2C_le_supC
import Theorems.hex_92.hex_76.Thm_Formalism_L2_Pj_lieFac_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_db.hex_96.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FlagSectionAction_coef_mem_flagSec
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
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


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.FlagSectionAction
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta Formalism.L2.Pj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {D : D7} (T : Core D)
def forms (j : ℕ) (w : WeightFamilies.Wt D j) : Submodule T.Q.c.F (T.R j) :=
  cusp (T.Q.Xo j) T.Q.c (T.U j) (wtA w) w.n
def values (j : ℕ) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) : Set (T.R j → EReal) :=
  valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c) la
theorem isVal_values (j : ℕ) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) : ∀ v ∈ values T j la, IsVal la v :=
  isVal_valSet la
open Classical in

def good (σ : T.Q.c.F →+* ℂ) : T.Q.c.F →+* ℂ :=
  if GoodEmb T.Q.c σ then σ else (starRingEnd ℂ).comp σ
theorem goodEmb_good (σ : T.Q.c.F →+* ℂ) : GoodEmb T.Q.c (good T σ) := goodEmb_goodOf T.Q.c σ
def supGood (j : ℕ) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) (f : T.R j) : ℝ :=
  lieFac (T.Q.Dw j) (xiR D) (wtA w) *
    (supE (T.U j σ).X (laU (T.U j σ) (wtA w) w.n) (rdU (T.U j σ) f)).toReal
def petGood (j : ℕ) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) (f : T.R j) : ℝ :=
  (eLpNorm (onQ (T.V j σ) (T.phiAd j σ (wtA w) f)) 2 (muQ1 (T.V j σ))).toReal
def supNorm (j : ℕ) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) (f : T.R j) : ℝ := supGood T j w (good T σ) f
def petNorm (j : ℕ) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) (f : T.R j) : ℝ := petGood T j w (good T σ) f
def Cusps (j : ℕ) : Type := Σ k : (T.U j T.σ₀).Comp, FJ.CuspFD ((T.U j T.σ₀).X k) (WeightFamilies.rho D j)
def charLat (j : ℕ) (cu : Cusps T j) : Submodule (𝓞 D.host.E) (Fin (WeightFamilies.rho D j) → D.host.E) :=
  FJ.XcFD 1 cu.2
theorem charLat_isLattice (j : ℕ) (cu : Cusps T j) : Submodule.IsLattice D.host.E (charLat T j cu) :=
  FJ.xcFD_lat 1 (fun h => one_ne_zero (α := D.host.E)
    ((FractionalIdeal.mem_zero_iff _).1 (h ▸ FractionalIdeal.one_mem_one _))) cu.2
abbrev domSec (j : ℕ) (cu : Cusps T j) (w : WeightFamilies.Wt D j) : Type :=
  flagSec T.σ₀ ((T.U j T.σ₀).X cu.1) (laU (T.U j T.σ₀) (wtA w) w.n cu.1)
variable {T}
theorem isFlagSec_rd (h : LawsM T) {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) (f : forms T j w) (k) :
    IsFlagSec ((T.U j T.σ₀).X k) (laU (T.U j T.σ₀) (wtA w) w.n k) (rdU (T.U j T.σ₀) f.1 k) :=
  have h1 := (h.unf j hj T.σ₀ T.good_σ₀).2.2.2.2.1 (wtA w) w.n (dom_wtA w) f.1 (cusp_le_sec _ _ _ _ _ f.2) k
  ⟨h1.1, h1.2.1⟩
theorem orbInt (h : LawsCore T) {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) :
    FJ.RdOrbInt T.σ₀ (T.X₀ j) (WeightFamilies.rho D j) ((rdU (T.U j T.σ₀)).comp (forms T j w).subtype) :=
  FJ.rdOrbInt_of_latZ _ _ _ (fun f k => (isFlagSec_rd h.toLawsM hj w f k).1.continuousOn) (h.latZ j hj)
def coefIn (h : LawsCore T) {j : ℕ} (hj : InR D j) (cu : Cusps T j)
    (χ : Matrix (Fin (WeightFamilies.rho D j)) (Fin (WeightFamilies.rho D j)) D.host.E) (w : WeightFamilies.Wt D j) :
    forms T j w →ₗ[T.Q.c.F] domSec T j cu w :=
  (FJ.sgF T.σ₀ (T.X₀ j) ((rdU (T.U j T.σ₀)).comp (forms T j w).subtype) (orbInt h hj w) cu χ).codRestrict _
    fun f => coef_mem_flagSec T.σ₀ _ _ cu.2 (FJ.orbDom_of_latZ _ (h.latZ j hj) cu) _ ⟨_, orbInt h hj w f cu⟩
      (isFlagSec_rd h.toLawsM hj w f cu.1)
open Classical in

def coef (h : LawsCore T) (j : ℕ) (cu : Cusps T j) (χ : WeightFamilies.ExpoSet D (charLat T j cu)) (w : WeightFamilies.Wt D j) :
    forms T j w →ₗ[T.Q.c.F] domSec T j cu w :=
  if hj : InR D j then coefIn h hj cu χ.1 w else 0
theorem petGood_eq {j : ℕ} (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ)
    (hm : JMemL2 (T.V j σ) σ (rdC (T.U j) σ (wtA w) w.n) (T.dict j σ) (T.mu j σ)) {f : T.R j} (hf : f ∈ forms T j w) :
    petGood T j w σ f = l2C (T.U j) σ (T.V j σ) (T.dict j σ) (T.mu j σ) (xiR D) (wtA w) w.n hm f := by
  have hf' : f ∈ cusp (T.Q.Xo j) T.Q.c (T.U j) (wtA w) w.n := hf
  rw [l2C, dif_pos hf', petGood, Core.phiAd, map_smul, eLpNorm_const_smul, ENNReal.toReal_mul]
  congr 1
  · simp [abs_of_pos (lieFac_pos _ _ _)]
  · exact (Lp.norm_toLp _ (hm ⟨f, hf'⟩)).symm
theorem isNormOn_supNorm (h : LawsM T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) :
    IsNormOn (forms T j w) σ (supNorm T j w σ) :=
  (isNormOn_supC (xiR D) (h.supDef j hj) (dom_wtA w) (goodEmb_good T σ)).of_goodOf
theorem isNormOn_petNorm (h : LawsM T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) :
    IsNormOn (forms T j w) σ (petNorm T j w σ) := by
  have hσ := goodEmb_good T σ
  have h0 := (isNormOn_l2C (xiR D) (h.l2Def j hj _ hσ) (dom_wtA w)).of_goodOf
  have e : ∀ f ∈ forms T j w, petNorm T j w σ f = _ :=
    fun f hf => petGood_eq w _ (h.cuspidalL2Subspace j hj _ hσ _ _ (dom_wtA w)) hf
  refine ⟨fun f hf => ?_, fun f hf h1 => ?_, fun a f hf => ?_, fun f hf g hg => ?_⟩
  · rw [e f hf]; exact h0.nonneg f hf
  · rw [e f hf] at h1; exact h0.defin f hf h1
  · rw [e f hf, e _ (Submodule.smul_mem _ a hf)]; exact h0.smul a f hf
  · rw [e f hf, e g hg, e _ (Submodule.add_mem _ hf hg)]; exact h0.add f hf g hg
theorem petNorm_le_supNorm (h : LawsM T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ) :
    ∀ f ∈ forms T j w, petNorm T j w σ f ≤ supNorm T j w σ f := by
  intro f hf
  have hσ := goodEmb_good T σ
  obtain ⟨th, hr, -, hd⟩ := h.dictU j hj _ hσ
  rw [petNorm, petGood_eq w _ (h.cuspidalL2Subspace j hj _ hσ _ _ (dom_wtA w)) hf]
  exact l2C_le_supC (xiR D) hσ _ hd.2.2.2.1 (h.muUnit j hj _ hσ) f hf
def record (h : LawsCore T) : WeightFamilies.Prov D :=
  mkB T.Q.eO (forms T) (fun j hj w => h.cuspFD j hj _ _ (dom_wtA w)) (values T) (isVal_values T)
    (supNorm T) (petNorm T) (isNormOn_supNorm h.toLawsM) (isNormOn_petNorm h.toLawsM) (petNorm_le_supNorm h.toLawsM)
    (Cusps T) (charLat T) (charLat_isLattice T) (fun j cu _ w => domSec T j cu w) (coef h)
variable (T)
def CuspsMaximal (j : ℕ) : Prop :=
  ∀ k : (T.U j T.σ₀).Comp, IsEmpty (FJ.CuspFD ((T.U j T.σ₀).X k) (WeightFamilies.rho D j + 1))
def ReadingInjective (j : ℕ) : Prop :=
  ∀ (w : WeightFamilies.Wt D j) (σ : T.Q.c.F →+* ℂ), GoodEmb T.Q.c σ → ∀ (n : ℕ) (b : Fin n → forms T j w),
    LinearIndependent T.Q.c.F b → LinearIndependent ℂ fun i => rdU (T.U j σ) (b i).1
def ExponentsMatch (j : ℕ) : Prop :=
  ∀ (cu : Cusps T j) (χ : Matrix (Fin (WeightFamilies.rho D j)) (Fin (WeightFamilies.rho D j)) D.host.E), WeightFamilies.IsHerm D χ →
    ((∀ β ∈ FJ.zGam ((T.U j T.σ₀).X cu.1) cu.2, ∃ n : ℤ, FJ.prE ((T.U j T.σ₀).X cu.1) χ β = n) ↔
      WeightFamilies.IntOn D (charLat T j cu) χ ((D.host.g 0 * D.host.g 1 : ℕ) : D.host.E))
end GlobalTheory.IndefiniteRowSideFullHecke.FlagSectionAction


