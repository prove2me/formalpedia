-- Prove2me | Definitions.hex_1c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtension
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:40:06.781762+00:00
-- url     : https://prove2.me/theorems/1cbe9bb9-d5db-5f84-8584-652cd4034b78
-- title:
--   Gelfand Operator Extension
-- statement:
--   Definitions and structural lemmas for Gelfand Operator Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandOperatorExtension.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecialStatement
import Definitions.hex_a7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroupStatement
import Definitions.hex_63.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegreeStatement
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansionStatement
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_0c.hex_4f.Thm_Formalism_REAL_complex_parts_mem_lie_algebra_holds
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_e2.hex_dc.Thm_Formalism_REAL_indefinite_unitary_mul_mem
import Theorems.hex_54.hex_c6.Thm_Formalism_REAL_rdSmooth_of
import Theorems.hex_18.hex_04.Thm_Formalism_REAL_right_derivative_extends
import Theorems.hex_00.hex_5a.Thm_Formalism_REAL_right_derivative_linear
import Theorems.hex_33.hex_46.Thm_GlobalTheory_SmoothCentral_inUJ_smul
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.GelfCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem smoothOnG_add {ε : Fin n → Bool} {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h₁ : SmoothOnG ε G₁) (h₂ : SmoothOnG ε G₂) : SmoothOnG ε (G₁ + G₂) := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hfF⟩ := h₁ g₀ hg₀
  obtain ⟨U', F', hU', hgU', hF', hfF'⟩ := h₂ g₀ hg₀
  refine ⟨U ∩ U', F + F', hU.inter hU', ⟨hgU, hgU'⟩,
    (hF.mono Set.inter_subset_left).add (hF'.mono Set.inter_subset_right), ?_⟩
  intro g hg hgJ
  simp [hfF g hg.1 hgJ, hfF' g hg.2 hgJ]
theorem smoothOnG_smul {ε : Fin n → Bool} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (c : ℂ)
    (h : SmoothOnG ε G) : SmoothOnG ε (c • G) := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hfF⟩ := h g₀ hg₀
  refine ⟨U, fun x => c * F x, hU, hgU, contDiffOn_const.mul hF, ?_⟩
  intro g hg hgJ
  simp [hfF g hg hgJ]
theorem smoothOnG_zero (ε : Fin n → Bool) : SmoothOnG ε (0 : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  intro g₀ _
  exact ⟨Set.univ, 0, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
theorem inUJ_smul {ε : Fin n → Bool} {z : ℂ} (hz : ‖z‖ = 1) {x : Matrix (Fin n) (Fin n) ℂ}
    (hx : inUJ ε x) : inUJ ε (z • x) := by
  unfold inUJ at *
  have h1 : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]; norm_num
  have h2 : z * star z = 1 := by rw [mul_comm]; exact h1
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, h1, h2, one_smul]
def Cent (ε : Fin n → Bool) (m : ℤ) (G : Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ x, inUJ ε x → G (z • x) = z ^ m * G x
theorem rd_cent {ε : Fin n → Bool} {m : ℤ} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : Cent ε m G)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) : Cent ε m (Rd X G) := by
  intro z hz x hx
  unfold Rd
  have e : (fun t : ℝ => G (z • x * NormedSpace.exp ((t : ℂ) • X))) =
      fun t : ℝ => z ^ m * G (x * NormedSpace.exp ((t : ℂ) • X)) := by
    funext t
    rw [Matrix.smul_mul]
    exact h z hz _ (indefinite_unitary_mul_mem ε hx (exp_indefinite_unitary_holds n ε X hX t))
  rw [e]
  exact deriv_const_mul_field _
theorem ec_cent {ε : Fin n → Bool} {m : ℤ} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : Cent ε m G)
    (Z : Matrix (Fin n) (Fin n) ℂ) : Cent ε m (Ec ε Z G) := by
  obtain ⟨h1, h2, -, -⟩ := complex_parts_mem_lie_algebra_holds n ε Z
  intro z hz x hx
  unfold Ec
  rw [rd_cent h h1 z hz x hx, rd_cent h h2 z hz x hx]
  ring
theorem ec_smooth {ε : Fin n → Bool} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : SmoothOnG ε G)
    (Z : Matrix (Fin n) (Fin n) ℂ) : SmoothOnG ε (Ec ε Z G) := by
  obtain ⟨h1, h2, -, -⟩ := complex_parts_mem_lie_algebra_holds n ε Z
  have s1 := rdSmooth_of right_derivative_extends n ε G _ h h1
  have s2 := rdSmooth_of right_derivative_extends n ε G _ h h2
  have e : Ec ε Z G = Rd (cpart1 ε Z) G + Complex.I • Rd (cpart2 ε Z) G := by
    funext g; simp [Ec]
  rw [e]
  exact smoothOnG_add s1 (smoothOnG_smul Complex.I s2)
theorem rd_add {ε : Fin n → Bool} {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h₁ : SmoothOnG ε G₁) (h₂ : SmoothOnG ε G₂) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    {x : Matrix (Fin n) (Fin n) ℂ} (hx : inUJ ε x) : Rd X (G₁ + G₂) x = Rd X G₁ x + Rd X G₂ x := by
  have := (right_derivative_linear n ε G₁ G₂ X X 1 1 x h₁ h₂ hX hX hx).2.2
  have e : (G₁ + G₂) = fun h => G₁ h + (1 : ℂ) * G₂ h := by funext h; simp
  rw [e, this, one_mul]
theorem rd_smul {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (c : ℂ) (X x : Matrix (Fin n) (Fin n) ℂ) :
    Rd X (c • G) x = c * Rd X G x := by
  show deriv (fun t : ℝ => c * G (x * NormedSpace.exp ((t : ℂ) • X))) 0 =
    c * deriv (fun t : ℝ => G (x * NormedSpace.exp ((t : ℂ) • X))) 0
  exact deriv_const_mul_field c
theorem ec_add {ε : Fin n → Bool} {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h₁ : SmoothOnG ε G₁) (h₂ : SmoothOnG ε G₂) (Z : Matrix (Fin n) (Fin n) ℂ)
    {x : Matrix (Fin n) (Fin n) ℂ} (hx : inUJ ε x) : Ec ε Z (G₁ + G₂) x = Ec ε Z G₁ x + Ec ε Z G₂ x := by
  obtain ⟨c1, c2, -, -⟩ := complex_parts_mem_lie_algebra_holds n ε Z
  unfold Ec
  rw [rd_add h₁ h₂ c1 hx, rd_add h₁ h₂ c2 hx]
  ring
theorem ec_smul {ε : Fin n → Bool} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (c : ℂ)
    (Z x : Matrix (Fin n) (Fin n) ℂ) : Ec ε Z (c • G) x = c * Ec ε Z G x := by
  unfold Ec
  rw [rd_smul, rd_smul]
  ring
def V (ε : Fin n → Bool) (m : ℤ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ) where
  carrier := {G | SmoothOnG ε G ∧ Cent ε m G}
  add_mem' := by
    rintro G₁ G₂ ⟨s1, c1⟩ ⟨s2, c2⟩
    refine ⟨smoothOnG_add s1 s2, fun z hz x hx => ?_⟩
    simp only [Pi.add_apply, c1 z hz x hx, c2 z hz x hx]
    ring
  zero_mem' := ⟨smoothOnG_zero ε, fun z hz x hx => by simp⟩
  smul_mem' := by
    rintro c G ⟨s, cG⟩
    refine ⟨smoothOnG_smul c s, fun z hz x hx => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, cG z hz x hx]
    ring
open Classical in

def trunc (ε : Fin n → Bool) (G : Matrix (Fin n) (Fin n) ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ → ℂ :=
  fun x => if inUJ ε x then G x else 0
theorem trunc_of {ε : Fin n → Bool} (G : Matrix (Fin n) (Fin n) ℂ → ℂ) {x : Matrix (Fin n) (Fin n) ℂ}
    (hx : inUJ ε x) : trunc ε G x = G x := by
  simp [trunc, hx]
theorem trunc_not {ε : Fin n → Bool} (G : Matrix (Fin n) (Fin n) ℂ → ℂ) {x : Matrix (Fin n) (Fin n) ℂ}
    (hx : ¬ inUJ ε x) : trunc ε G x = 0 := by
  simp [trunc, hx]
theorem trunc_mem {ε : Fin n → Bool} {m : ℤ} {G : Matrix (Fin n) (Fin n) ℂ → ℂ} (hs : SmoothOnG ε G)
    (hc : Cent ε m G) : trunc ε G ∈ V ε m := by
  refine ⟨fun g₀ hg₀ => ?_, fun z hz x hx => ?_⟩
  · obtain ⟨U, F, hU, hgU, hF, hfF⟩ := hs g₀ hg₀
    exact ⟨U, F, hU, hgU, hF, fun g hg hgJ => by rw [trunc_of G hgJ, hfF g hg hgJ]⟩
  · rw [trunc_of G hx, trunc_of G (inUJ_smul hz hx), hc z hz x hx]
def T (ε : Fin n → Bool) (m : ℤ) (a b : Fin n) : Module.End ℂ (V ε m) where
  toFun G := ⟨trunc ε (Ec ε (E0 a b) G.1), trunc_mem (ec_smooth G.2.1 _) (ec_cent G.2.2 _)⟩
  map_add' G₁ G₂ := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_add, Pi.add_apply]
    by_cases hx : inUJ ε x
    · rw [trunc_of _ hx, trunc_of _ hx, trunc_of _ hx]
      exact ec_add G₁.2.1 G₂.2.1 _ hx
    · rw [trunc_not _ hx, trunc_not _ hx, trunc_not _ hx, add_zero]
  map_smul' c G := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases hx : inUJ ε x
    · rw [trunc_of _ hx, trunc_of _ hx]
      exact ec_smul c _ x
    · rw [trunc_not _ hx, trunc_not _ hx, mul_zero]
def Sop (ε : Fin n → Bool) (m : ℤ) (p : Fin n × Fin n) : Module.End ℂ (V ε m) :=
  T ε m p.1 p.2 + if p.1 = p.2 then algebraMap ℂ (Module.End ℂ (V ε m)) ((m : ℂ) / n) else 0
end GlobalTheory.GelfCentral


