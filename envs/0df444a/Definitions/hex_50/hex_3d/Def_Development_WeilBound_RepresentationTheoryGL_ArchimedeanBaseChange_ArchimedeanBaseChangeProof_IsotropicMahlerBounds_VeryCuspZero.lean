-- Prove2me | Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:39:01.088182+00:00
-- url     : https://prove2.me/theorems/503d6910-bf13-5ec5-b31f-c72e16e4c30b
-- title:
--   Very Cusp Zero
-- statement:
--   Definitions and structural lemmas for Very Cusp Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IsotropicMahlerBounds/VeryCuspZero.lean

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
namespace PositivityTheory.Rg.BcB
def thetaR {A : Type} [CommRing A] (σ : A →+* A) (n : ℕ) : Monoid.End (GL (Fin n) A) where
  toFun g := ⟨(((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A).map σ)ᵀ, ((g : Matrix (Fin n) (Fin n) A).map σ)ᵀ,
    by rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero σ) (map_one σ),
      Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero σ) (map_one σ),
      Matrix.transpose_one]⟩
  map_one' := Units.ext (by simp [Matrix.map_one _ (map_zero σ) (map_one σ)])
  map_mul' := fun a b => Units.ext (by
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, Matrix.transpose_mul])
def perp {K : Type} [Field K] (σ : K →+* K) {n : ℕ} (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {y | ∀ x ∈ W, ∑ i, σ (x i) * y i = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun ha hb x hx => by simp [mul_add, Finset.sum_add_distrib, ha x hx, hb x hx]
  smul_mem' := fun c y hy x hx => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hy x hx, mul_zero]
def img {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (W : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  W.map (Matrix.toLin' g.val)
def perpD {K : Type} [Field K] (σ : K →+* K) {n : ℕ} (d : GL (Fin n) K) (W : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) := img d (perp σ W)
def nilrad {K : Type} [Field K] {n : ℕ} (W₁ W₂ : Submodule K (Fin n → K)) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | (∀ y, X *ᵥ y ∈ W₂) ∧ (∀ y ∈ W₂, X *ᵥ y ∈ W₁) ∧ ∀ y ∈ W₁, X *ᵥ y = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb => ⟨fun y => by rw [Matrix.add_mulVec]; exact W₂.add_mem (ha.1 y) (hb.1 y),
    fun y hy => by rw [Matrix.add_mulVec]; exact W₁.add_mem (ha.2.1 y hy) (hb.2.1 y hy),
    fun y hy => by rw [Matrix.add_mulVec, ha.2.2 y hy, hb.2.2 y hy, add_zero]⟩
  smul_mem' := fun c X h => ⟨fun y => by rw [Matrix.smul_mulVec]; exact W₂.smul_mem c (h.1 y),
    fun y hy => by rw [Matrix.smul_mulVec]; exact W₁.smul_mem c (h.2.1 y hy),
    fun y hy => by rw [Matrix.smul_mulVec, h.2.2 y hy, smul_zero]⟩
section Degree
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
def cV (v : InfinitePlace E) : Ad E →+* ℂ := (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) v).comp (pInf E)
def cW (w : HeightOneSpectrum (𝓞 E)) : Ad E →+* w.adicCompletion E := (pLoc E w).comp (pFin E)
def embInf (n : ℕ) (v : InfinitePlace E) : GL (Fin n) ℂ →* GA E n := by
  classical
  exact (infGL E n).comp <|
    (Units.map (Matrix.piRingEquiv (n := Fin n) (β := fun _ : InfinitePlace E => ℂ)).symm.toMonoidHom).comp <|
      (MulEquiv.piUnits (M := fun _ : InfinitePlace E => Matrix (Fin n) (Fin n) ℂ)).symm.toMonoidHom.comp
        (MonoidHom.mulSingle (fun _ : InfinitePlace E => GL (Fin n) ℂ) v)
def lognInf (v : InfinitePlace E) (A : Matrix (Fin n) (Fin k) (Ad E)) : ℝ :=
  Real.log (((A.map (cV v))ᴴ * A.map (cV v)).det).re
def lognFin (w : HeightOneSpectrum (𝓞 E)) (A : Matrix (Fin n) (Fin k) (Ad E)) : ℝ :=
  Real.log (⨆ s : Fin k → Fin n, ‖((A.map (cW w)).submatrix s id).det‖)
def frame (x : GA E n) (M : Matrix (Fin n) (Fin k) E) : Matrix (Fin n) (Fin k) (Ad E) :=
  (x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))
def degM (x : GA E n) (M : Matrix (Fin n) (Fin k) E) : ℝ :=
  -(∑ v, lognInf v (frame x M) + ∑ᶠ w, lognFin w (frame x M))
def basisMat (W : Submodule E (Fin n → E)) : Matrix (Fin n) (Fin (Module.finrank E W)) E :=
  Matrix.of fun i j => (Module.finBasis E W j : Fin n → E) i
def deg (x : GA E n) (W : Submodule E (Fin n → E)) : ℝ := degM x (basisMat W)
def prof (n : ℕ) (τ : ℝ) (k : ℕ) : ℝ := τ * k * (2 * n + 1 - k)
def cutSet (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (τ : ℝ) : Set (GA E n) :=
  {x | (∀ W : Submodule E (Fin n → E), deg x W ≤ prof n τ (Module.finrank E W)) ∧ -τ ≤ deg x ⊤}
def chiT (τ : ℝ) (x : GA E n) : ℂ := (cutSet E n τ).indicator 1 x
def logSizeM (A : Matrix (Fin n) (Fin n) (Ad E)) : ℝ :=
  ∑ v, Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (A p.1 p.2)‖ ^ 2) +
    ∑ᶠ w, Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖)
def logSize (g : GA E n) : ℝ := logSizeM g.val + logSizeM (g⁻¹ : GA E n).val
def SizeLE (φ : GA E n → ℂ) (r : ℝ) : Prop := ∀ g, φ g ≠ 0 → logSize g ≤ r
structure IsTest (φ : GA E n → ℂ) : Prop where
  cont : Continuous φ
  supp : HasCompactSupport φ
  level : ∃ U : Subgroup (GL (Fin n) (Af E)), IsOpen (U : Set (GL (Fin n) (Af E))) ∧
    ∀ u ∈ U, ∀ g, φ (finGL E n u * g) = φ g ∧ φ (g * finGL E n u) = φ g
end Degree
section CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
def conjE (E : Type) [Field E] [NumberField E] [IsCMField E] : E →+* E := (IsCMField.complexConj E).toRingEquiv.toRingHom
abbrev thetaA (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Monoid.End (GA E n) := thetaR (conjAd E) n
abbrev thetaE (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Monoid.End (GL (Fin n) E) := thetaR (conjE E) n
def nrm (d : GL (Fin n) E) : GL (Fin n) E := d * thetaE E n d
def IsRegD (d : GL (Fin n) E) : Prop := (nrm d).val.charpoly.Separable
def IsRegEll (d : GL (Fin n) E) : Prop :=
  IsRegD d ∧ ∀ (τ : E →+* ℂ) (z : ℂ), ((nrm d).val.charpoly.map τ).IsRoot z → ‖z‖ = 1
def RegSupp (φ : GA E n → ℂ) : Prop :=
  ∀ (d : GL (Fin n) E) (x : GA E n), φ (twConj (thetaA E n) x (ratGL E n d)) ≠ 0 → IsRegD d
def kerTw (φ : GA E n → ℂ) (x y : GA E n) : ℂ := ∑ᶠ d : GL (Fin n) E, φ (x⁻¹ * ratGL E n d * thetaA E n y)
def kerTw2 (φ : GA E a × GA E b → ℂ) (x y : GA E a × GA E b) : ℂ :=
  ∑ᶠ d : GL (Fin a) E × GL (Fin b) E,
    φ (x.1⁻¹ * ratGL E a d.1 * thetaA E a y.1, x.2⁻¹ * ratGL E b d.2 * thetaA E b y.2)
def cutTr [MeasurableSpace (GA E n)] (μ : Measure (GA E n)) (F : Set (GA E n)) (τ : ℝ) (φ : GA E n → ℂ) : ℂ :=
  ∫ x in F, chiT τ x * kerTw φ x x ∂μ
def cutTr2 [MeasurableSpace (GA E a)] [MeasurableSpace (GA E b)] (μ₁ : Measure (GA E a)) (μ₂ : Measure (GA E b))
    (F₁ : Set (GA E a)) (F₂ : Set (GA E b)) (τ : ℝ) (φ : GA E a × GA E b → ℂ) : ℂ :=
  ∫ x in F₁ ×ˢ F₂, chiT τ x.1 * chiT τ x.2 * kerTw2 φ x x ∂(μ₁.prod μ₂)
def ratCent (d : GL (Fin n) E) : Subgroup (GA E n) := (twCent (thetaE E n) d).map (ratGL E n)
def orbTerm [MeasurableSpace (GA E n)] (μ : Measure (GA E n)) (φ : GA E n → ℂ) (d : GL (Fin n) E) : ℂ :=
  quotIntegral μ (ratCent d) Measure.count fun x => φ (twConj (thetaA E n) x (ratGL E n d))
def TwClass (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Type := Quot (TwConjugate (thetaE E n))
def ellSum [MeasurableSpace (GA E n)] (μ : Measure (GA E n)) (φ : GA E n → ℂ) : ℂ :=
  ∑ᶠ (c : TwClass E n) (_ : IsRegEll (Quot.out c)), orbTerm μ φ (Quot.out c)
def toInf [MeasurableSpace (GL (Fin n) ℂ)] (μ : Measure (GL (Fin n) ℂ)) (d : GL (Fin n) ℂ)
    (μd : Measure (twCent (thetaR (starRingEnd ℂ) n) d)) (f : GL (Fin n) ℂ → ℂ) : ℂ :=
  twOrbIntegralC (thetaR (starRingEnd ℂ) n) μ d μd f
def VeryCusp (f : GL (Fin n) ℂ → ℂ) : Prop :=
  (∀ k d, thetaR (starRingEnd ℂ) n k = k → f (twConj (thetaR (starRingEnd ℂ) n) k d) = f d) ∧
    ∀ (d : GL (Fin n) ℂ) (W₁ W₂ : Submodule ℂ (Fin n → ℂ)), W₁ ≠ ⊥ → W₁ ≤ W₂ →
      perpD (starRingEnd ℂ) d W₁ = W₂ → perpD (starRingEnd ℂ) d W₂ = W₁ →
      ∀ u : nilrad W₁ W₂ → GL (Fin n) ℂ, (∀ X, (u X).val = 1 + X.1) →
      ∀ [MeasurableSpace (nilrad W₁ W₂)] [BorelSpace (nilrad W₁ W₂)] (ν : Measure (nilrad W₁ W₂)) [ν.IsAddHaarMeasure],
        ∫ X, f (u X * d) ∂ν = 0
def VCAt (v : InfinitePlace E) (φ : GA E n → ℂ) : Prop :=
  ∀ g : GA E n, GeneralLinearGroup.map (cV v) g = 1 → VeryCusp fun d => φ (embInf n v d * g)
end CM
end PositivityTheory.Rg.BcB
end


