-- Prove2me | Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:03:50.509253+00:00
-- url     : https://prove2.me/theorems/dfd4f259-82f7-569e-90a8-b48ef077ec45
-- title:
--   Integral Transport
-- statement:
--   Definitions and structural lemmas for Integral Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IntegralTransport.lean

import Mathlib
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_basConj_fix
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom basConj basConj_fix omTens pairAut realFac htStd IsFinK)
open scoped TensorProduct
namespace GlobalTheory.LocWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem gram_det_ne (V : HSp D) : V.gram.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hv
  have : V.frame.equivFun.symm v = 0 := by
    apply V.nondeg.2
    intro x
    have hx : x = ∑ i, V.frame.repr x i • V.frame i := (V.frame.sum_repr x).symm
    rw [hx, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ∑ j, V.gram i j * v j = 0 := congr_fun h0 i
    have h2 : V.hT (V.frame i) (V.frame.equivFun.symm v) = ∑ j, V.gram i j * v j := by
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, h2, h1, smul_zero]
  exact V.frame.equivFun.symm.map_eq_zero_iff.1 this
variable {V : HSp D}
theorem conjDat_unit (c : ConjDat V) : IsUnit c.P.det := by
  have h := congrArg Matrix.det c.rel
  rw [Matrix.det_mul] at h
  have h2 : (V.gram.map (cE D)).det ≠ 0 := by
    have := (cE D).map_det V.gram
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero _).2 (gram_det_ne V)
  refine IsUnit.mk0 _ fun h0 => h2 ?_
  rw [← h, h0, mul_zero]
def invIsom (s : ConjIsom V) : ConjIsom V where
  P := (Matrix.GeneralLinearGroup.map (cE D) s.P)⁻¹
  iso := by
    set R : GL (Fin V.rank) D.host.E := Matrix.GeneralLinearGroup.map (cE D) s.P with hR
    have hab : s.P.val.map (cE D) * (R⁻¹).val = 1 := R.mul_inv
    have h := congrArg (fun M => M.map (cE D)) s.iso
    simp only [Matrix.map_mul] at h
    have e1 : (V.gram.map (cE D)).map (cE D) = V.gram := by funext i j; exact cE_cE _
    have e2 : (Formalism.UG.cT (cE D) s.P.val).map (cE D) = Formalism.UG.cT (cE D) (s.P.val.map (cE D)) := rfl
    rw [e1, e2] at h
    generalize (R⁻¹).val = B at *
    generalize s.P.val.map (cE D) = A at *
    calc Formalism.UG.cT (cE D) B * V.gram * B
        = Formalism.UG.cT (cE D) B * (Formalism.UG.cT (cE D) A * V.gram.map (cE D) * A) * B := by rw [h]
      _ = Formalism.UG.cT (cE D) (A * B) * V.gram.map (cE D) * (A * B) := by
          rw [Formalism.UG.cT_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hab, Formalism.UG.cT_one, Matrix.one_mul, Matrix.mul_one]
abbrev cG (D : D7) (n : ℕ) : GL (Fin n) (AE D) →* GL (Fin n) (AE D) := Matrix.GeneralLinearGroup.map (cA D)
theorem cG_cG {n : ℕ} (g : GL (Fin n) (AE D)) : cG D n (cG D n g) = g := by
  ext i j; exact cA_cA _
theorem invIsom_PA (s : ConjIsom V) : (invIsom s).PA = (cG D _ s.PA)⁻¹ := by
  have : Matrix.GeneralLinearGroup.map (incA D) (Matrix.GeneralLinearGroup.map (cE D) s.P) = cG D _ s.PA := by
    ext i j; exact (cA_inc _).symm
  rw [← this, ← map_inv]; rfl
theorem matHom_aut (s : ConjIsom V) (g : GA D V) :
    matHom V (s.aut g) = s.PA * cG D _ (matHom V g) * s.PA⁻¹ := rfl
def autEquiv (s : ConjIsom V) : GA D V ≃* GA D V :=
  { s.aut with
    invFun := (invIsom s).aut
    left_inv := fun g => by
      apply Subtype.ext
      change matHom V ((invIsom s).aut (s.aut g)) = matHom V g
      rw [matHom_aut, matHom_aut, invIsom_PA, map_mul, map_mul, map_inv, cG_cG]
      group
    right_inv := fun g => by
      apply Subtype.ext
      change matHom V (s.aut ((invIsom s).aut g)) = matHom V g
      rw [matHom_aut, matHom_aut, invIsom_PA, map_mul, map_mul, map_inv, map_inv, map_inv, cG_cG, cG_cG]
      group }
def toDat (s : ConjIsom V) : ConjDat V where
  P := s.P.val
  rel := s.iso
  aut := autEquiv s
  aut_mt := fun g => by
    have : matHom V (s.aut g) * s.PA = s.PA * cG D _ (matHom V g) := by
      rw [matHom_aut, inv_mul_cancel_right]
    exact congrArg Units.val this
def ofDat (c : ConjDat V) : ConjIsom V where
  P := Matrix.nonsingInvUnit c.P (conjDat_unit c)
  iso := c.rel
theorem ofDat_aut (c : ConjDat V) (g : GA D V) : (ofDat c).aut g = c.aut g := by
  apply Subtype.ext
  change matHom V ((ofDat c).aut g) = matHom V (c.aut g)
  rw [matHom_aut, mul_inv_eq_iff_eq_mul]
  exact Units.ext (c.aut_mt g).symm
theorem isom_ext {s t : ConjIsom V} (h : s.P.val = t.P.val) : s = t := by
  cases s; cases t
  congr
  exact Units.ext h
def conjEquiv (V : HSp D) : ConjDat V ≃ ConjIsom V where
  toFun := ofDat
  invFun := toDat
  left_inv := fun c => by
    have h : (toDat (ofDat c)).aut = c.aut := MulEquiv.ext (ofDat_aut c)
    cases c
    unfold toDat at h ⊢
    congr
  right_inv := fun s => isom_ext rfl
variable {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T}
variable (K : KfinTied Wl) (L : Formalism.MainNotions.KudlaSiegelWeil.LocW D X) (eG : ∀ V, L.G V ≃* GA D V)
  (eF : L.ChrF →* ((AF D.host.F)ˣ →* Circle))
abbrev IsVolMeasV (V : HSp D) (μ : Measure (GA D V)) : Prop :=
  IsVolMeasG D V (fun ρ => (V.sig (tauE D ρ)).1) (fun ρ => (V.sig (tauE D ρ)).2) μ
def First : Prop :=
  ∃ h : Formalism.L2.Theta.LocWTied D X T Wl L, h.eG = eG ∧ h.eChrF = eF ∧ LocalWhittakerKFiniteCompatibility h K ∧ CjOfBas h K
def Second : Prop :=
  ∃ t : GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.LocWTied K L, t.eG = eG ∧ t.eF = eF
structure Common : Prop where
  sR : L.sR = true
  meas : ∀ V, Measurable (eG V)
  gF : ∀ V g, g ∈ L.GF V ↔ eG V g ∈ GQ V
  gK : AllSome (IsInfFam (D := D)) fun θ => ∀ V : HSp D, V.SigOK → ∀ g, g ∈ L.Gk V ↔ IsFinK θ V (K.cpt V) (eG V g)
  mu : ∃ c : HSp D → ℝ, (∀ V, 0 < c V) ∧ ∀ V : HSp D, V.SigOK → ∀ μ 𝓕, IsVolPair D V μ 𝓕 →
    Measure.map (eG V) (L.μG V) = ENNReal.ofReal (c V) • μ
  om : ∀ (V W : HSp D) (hV : V.SigOK) (hW : W.SigOK) χ χ', V.rank ≠ W.rank →
    ResEta D (T.eChr χ) V.rank → ResEta D (T.eChr χ') W.rank → ∀ g h,
      L.om V W χ χ' (g, h) = omTens Wl (basConj K V hV) (basConj K W hW) χ χ' (eG V g, eG W h)
  thF : ∀ V W : HSp D, V.rank ≠ W.rank → ∀ Φ, L.thF V W Φ = Wl.evS V W Φ 0
  inj : Function.Injective eF
  mem : ∀ χ, Formalism.L2.Theta.IsHeckeCharF D (eF χ)
  res : ∀ χ a, eF (L.res χ) a = T.eChr χ (idF D a)
  eta : IsEta D (eF L.eta)
  cc : ∀ χ x, T.eChr (L.cc χ) x = T.eChr χ (conjId D x)
structure FirstOnly : Prop where
  thF : ∀ V W : HSp D, V.rank = W.rank → ∀ Φ, L.thF V W Φ = Wl.evS V W Φ 0
  om : ∃ cj : ∀ V : HSp D, ConjIsom V, (∀ V hV, cj V = basConj K V hV) ∧
    ∀ (V W : HSp D) χ χ', V.rank ≠ W.rank →
      ¬ (V.SigOK ∧ W.SigOK ∧ ResEta D (T.eChr χ) V.rank ∧ ResEta D (T.eChr χ') W.rank) → ∀ g h,
      L.om V W χ χ' (g, h) = omTens Wl (cj V) (cj W) χ χ' (eG V g, eG W h)
structure SecondOnly : Prop where
  measInv : ∀ V, Measurable (eG V).symm
  volEx : ∀ V : HSp D, V.SigOK → AllSome (IsVolMeasV V) fun μ => ∃ 𝓕, IsFundamentalDomain (GQ V) 𝓕 μ
  prod : ∃ rc : ℕ → ℕ → NNReal, (∀ p q, 0 < rc p q) ∧ ∀ V : HSp D, V.SigOK → ∀ μ 𝓕, IsVolPair D V μ 𝓕 →
    Measure.map (eG V) (L.μG V) = realFac rc V • μ
  onto : ∀ χ, Formalism.L2.Theta.IsHeckeCharF D χ → ∃ x, eF x = χ
  ht : AllSome (IsInfFam (D := D)) fun θ => ∀ V : HSp D, ∃ (C : ℝ) (N : ℕ), ∀ g,
    L.ht V g ≤ C * htStd θ V (eG V g) ^ N ∧ htStd θ V (eG V g) ≤ C * L.ht V g ^ N
def flatHeight : Formalism.MainNotions.KudlaSiegelWeil.LocW D X :=
  { L with ht := fun _ _ => 1, ht_ge := fun _ _ => le_rfl, ht_mul := fun _ _ _ => by norm_num }
def scaleMeasure (c : HSp D → NNReal) : Formalism.MainNotions.KudlaSiegelWeil.LocW D X :=
  { L with μG := fun V => c V • L.μG V,
           Fd_fund := fun V => (L.Fd_fund V).mono Measure.smul_absolutelyContinuous }
end GlobalTheory.LocWCompare
end


