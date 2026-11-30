-- Prove2me | Definitions.hex_27.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePairOfSquareIntegrable
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrablePairOfSquareIntegrable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:42:39.521813+00:00
-- url     : https://prove2.me/theorems/27c2ee4b-f9ab-5fd2-b048-064eda5fa7f6
-- title:
--   Integrable Pair Of Square Integrable
-- statement:
--   Definitions and structural lemmas for Integrable Pair Of Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrablePairOfSquareIntegrable.lean

import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Theorems.hex_f0.hex_5b.Thm_Formalism_FourierDecayAlt_P5_DomR_eq
import Theorems.hex_39.hex_a4.Thm_Formalism_FourierDecayAlt_P5_HerA_cslice_continuous
import Theorems.hex_c7.hex_6e.Thm_Formalism_FourierDecayAlt_P5_HerA_hsInner_zero_left
import Theorems.hex_1f.hex_2c.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_add_left
import Theorems.hex_7d.hex_e7.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_add_right
import Theorems.hex_d0.hex_26.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_left
import Theorems.hex_71.hex_d7.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_right
import Theorems.hex_b1.hex_9b.Thm_Formalism_FourierDecayAlt_P5_measurable_of_continuousOn_zero
import Theorems.hex_48.hex_c0.Thm_Formalism_FourierDecayAlt_P5_radSp_continuousOn
import Theorems.hex_fb.hex_55.Thm_Formalism_FourierDecayAlt_P5_radSp_zero_off
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_1b.hex_b2.Thm_Formalism_FourierDecayAlt_P_B5_hs_add_left
import Theorems.hex_15.hex_b3.Thm_Formalism_FourierDecayAlt_P_B5_hs_add_right
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_B5_hs_smul_right
import Theorems.hex_65.hex_45.Thm_Formalism_FourierDecayAlt_P_B6_hsInner_continuous
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_b7.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx5_Glev_closed
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section L2
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
theorem norm_hs_le (A C : Wq →L[ℂ] Wp) : ‖B.hsInner A C‖ ≤ ‖B.hsInner A A‖ + ‖B.hsInner C C‖ := by
  unfold B.hsInner
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (B.hsVec C) (B.hsVec A)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [norm_pow, RCLike.norm_ofReal, Complex.norm_real, abs_norm, norm_norm]
  nlinarith [norm_nonneg (B.hsVec A), norm_nonneg (B.hsVec C), sq_nonneg (‖B.hsVec A‖ - ‖B.hsVec C‖)]
end L2
section Cls
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
theorem slice_pair_measurable (c : Fin r → ℂ) (Φ Ψ : RadSp k r z z' π π') :
    Measurable (fun x : Mt k r => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) := by
  obtain ⟨s, hs⟩ : ∃ s : Set (Mt k r), s = (fun x : Mt k r => (c, Matrix.of x)) ⁻¹' DomR k r z z' := ⟨_, rfl⟩
  have hsm : MeasurableSet s := by
    rw [hs, DomR_eq, Set.preimage_inter]
    exact ((P.Qx5.isOpen_OpR k r z z').preimage (cslice_continuous c)).measurableSet.inter
      (((P.Qx5.Glev_closed (Fin.last r)).preimage continuous_snd).preimage (cslice_continuous c)).measurableSet
  have hA : ∀ Ξ : RadSp k r z z' π π', ContinuousOn (fun x : Mt k r => (Ξ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) s :=
    fun Ξ => (radSp_continuousOn Ξ).comp ((cslice_continuous c).continuousOn : ContinuousOn _ s)
      (fun x hx => by rw [hs] at hx; exact hx)
  refine measurable_of_continuousOn_zero hsm
    ((P.B6.hsInner_continuous (Wp := Wp) (Wq := Wq)).comp_continuousOn ((hA Φ).prodMk (hA Ψ))) ?_
  intro x hx
  have h0 : (Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x) = 0 :=
    radSp_zero_off Φ (x := (c, Matrix.of x)) (by rw [hs] at hx; exact hx)
  show B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) _ = 0
  rw [h0, hsInner_zero_left]
def SliceSquareIntegrable (μ : Measure (Mt k r)) (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) : Prop :=
  Integrable (fun x : Mt k r => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
    ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ
theorem integrable_pair_of_square_integrable (μ : Measure (Mt k r)) {Φ Ψ : RadSp k r z z' π π'} {c : Fin r → ℂ} (hΦ : SliceSquareIntegrable μ Φ c)
    (hΨ : SliceSquareIntegrable μ Ψ c) :
    Integrable (fun x : Mt k r => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ := Integrable.mono' (hΦ.norm.add hΨ.norm) (slice_pair_measurable c Φ Ψ).aestronglyMeasurable
  (ae_of_all _ fun x => norm_hs_le _ _)
theorem slice_square_integrable_zero (μ : Measure (Mt k r)) (c : Fin r → ℂ) : SliceSquareIntegrable μ (0 : RadSp k r z z' π π') c := by
  have h0 : ∀ A : Wq →L[ℂ] Wp, B.hsInner 0 A = 0 := by
    intro A
    have h : B.hsVec (0 : Wq →L[ℂ] Wp) = 0 := by
      unfold B.hsVec; ext i; simp
    unfold B.hsInner
    rw [h, inner_zero_right]
  unfold SliceSquareIntegrable
  simpa [h0] using (integrable_zero (Mt k r) ℂ μ)
theorem slice_square_integrable_add (μ : Measure (Mt k r)) {Φ Ψ : RadSp k r z z' π π'} {c : Fin r → ℂ} (hΦ : SliceSquareIntegrable μ Φ c)
    (hΨ : SliceSquareIntegrable μ Ψ c) : SliceSquareIntegrable μ (Φ + Ψ) c := by
  have hΦΨ := integrable_pair_of_square_integrable μ hΦ hΨ
  have hΨΦ := integrable_pair_of_square_integrable μ hΨ hΦ
  unfold SliceSquareIntegrable at *
  simp only [Submodule.coe_add, Pi.add_apply, hs_add_left, hs_add_right]
  exact (hΦ.add hΨΦ).add (hΦΨ.add hΨ)
theorem slice_square_integrable_smul (μ : Measure (Mt k r)) (a : ℂ) {Φ : RadSp k r z z' π π'} {c : Fin r → ℂ} (hΦ : SliceSquareIntegrable μ Φ c) :
    SliceSquareIntegrable μ (a • Φ) c := by
  unfold SliceSquareIntegrable at *
  have e : ∀ x : Mt k r, B.hsInner (((a • Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      (((a • Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) =
      a * (conj a * B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
        ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) := by
    intro x
    rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hs_smul_left, hs_smul_right]
  exact ((hΦ.const_mul (conj a)).const_mul a).congr (ae_of_all _ fun x => (e x).symm)
abbrev Lt := (Fin 2 × Fin 2 × ℂ) ⊕ Fin 6
def lop (X : ActualOps k r z z' π π') : Lt → Module.End ℂ (RadSp k r z z' π π') :=
  Sum.elim (fun p => X.t p.2.2 p.1 p.2.1) (fun j => X.fn j)
def wop (X : ActualOps k r z z' π π') (w : List Lt) : Module.End ℂ (RadSp k r z z' π π') :=
  (w.map (lop X)).prod
def TopCls (X : ActualOps k r z z' π π') (μ : Measure (Mt k r)) : Submodule ℂ (RadSp k r z z' π π') where
  carrier := {Φ | ∀ c ∈ OmX r, (∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Glev k r (Fin.last r), GGl k r z z' g < ε →
      (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0) ∧ ∀ w : List Lt, SliceSquareIntegrable μ (wop X w Φ) c}
  zero_mem' := fun c _ => ⟨⟨1, one_pos, fun _ _ _ => rfl⟩, fun w => by rw [map_zero]; exact slice_square_integrable_zero μ c⟩
  add_mem' := by
    intro Φ Ψ hΦ hΨ c hc
    obtain ⟨⟨ε1, h1, h10⟩, hΦw⟩ := hΦ c hc
    obtain ⟨⟨ε2, h2, h20⟩, hΨw⟩ := hΨ c hc
    refine ⟨⟨min ε1 ε2, lt_min h1 h2, fun g hg hG => ?_⟩, fun w => ?_⟩
    · show (Φ : Fn k r (Wq →L[ℂ] Wp)) c g + (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g = 0
      rw [h10 g hg (lt_of_lt_of_le hG (min_le_left _ _)), h20 g hg (lt_of_lt_of_le hG (min_le_right _ _)), add_zero]
    · rw [map_add]; exact slice_square_integrable_add μ (hΦw w) (hΨw w)
  smul_mem' := by
    intro a Φ hΦ c hc
    obtain ⟨⟨ε, h1, h10⟩, hΦw⟩ := hΦ c hc
    refine ⟨⟨ε, h1, fun g hg hG => ?_⟩, fun w => ?_⟩
    · show a • (Φ : Fn k r (Wq →L[ℂ] Wp)) c g = 0
      rw [h10 g hg hG, smul_zero]
    · rw [map_smul]; exact slice_square_integrable_smul μ a (hΦw w)
theorem square_integrable_slice_of_mem (X : ActualOps k r z z' π π') (μ : Measure (Mt k r)) {Φ : RadSp k r z z' π π'}
    (hΦ : Φ ∈ TopCls X μ) {c : Fin r → ℂ} (hc : c ∈ OmX r) : SliceSquareIntegrable μ Φ c := by
  have := (hΦ c hc).2 []
  simpa [wop] using this
theorem intOn_topCls (X : ActualOps k r z z' π π') (μ : Measure (Mt k r)) : IntOn μ (TopCls X μ) := fun c hc Φ hΦ Ψ hΨ => integrable_pair_of_square_integrable μ (square_integrable_slice_of_mem X μ hΦ hc) (square_integrable_slice_of_mem X μ hΨ hc)
end Cls
section Top
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
def UpperLeftBlockAdjoint (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r)) : Prop :=
  ∀ Y : ℂ, star Y = Y → ∀ c ∈ OmX P.r, ∀ Φ ∈ TopCls X μ, ∀ Ψ ∈ TopCls X μ,
    pairAt μ (X.t Y 0 0 Φ) Ψ c = pairAt μ Φ (X.t (star Y) 0 0 Ψ) c
end Top
end Formalism.FourierDecayAlt.P5.HerB


