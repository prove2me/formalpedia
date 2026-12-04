-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.pairAt_cut_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:40.541291+00:00
-- url     : https://prove2.me/submissions/4f70fbbc-1248-4a20-b528-67d3b11cb244

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Theorems.hex_39.hex_a4.Thm_Formalism_FourierDecayAlt_P5_HerA_cslice_continuous
import Theorems.hex_48.hex_89.Thm_Formalism_FourierDecayAlt_P5_HerB_chin_contDiff
import Theorems.hex_ae.hex_6c.Thm_Formalism_FourierDecayAlt_P5_HerB_chin_eventually_one
import Theorems.hex_e0.hex_f9.Thm_Formalism_FourierDecayAlt_P5_HerB_eventually_lt
import Theorems.hex_b8.hex_d1.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_chin_le
import Theorems.hex_af.hex_c2.Thm_Formalism_FourierDecayAlt_P5_HerB_pair_lim
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_5d.hex_19.Thm_Formalism_FourierDecayAlt_P_NFx4_mulZ_apply
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8b.hex_a7.Thm_Formalism_FourierDecayAlt_P_Qx8_zetaL_contDiff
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (μ : Measure (Mt k r)) (Φ Ψ : RadSp k r z z' π π') (c : Fin r → ℂ)
    (A A' Bo B' : Module.End ℂ (RadSp k r z z' π π')) (W : ℕ → Module.End ℂ (RadSp k r z z' π π'))
    (hW : ∀ n, NF.IsMulZ (W n) (chin n)) (d d' : ℕ → ℂ → ℂ) (M : ℝ)
    (hdc : ∀ n, Continuous (d n)) (hd'c : ∀ n, Continuous (d' n))
    (hd : ∀ n w, ‖d n w‖ ≤ M) (hd' : ∀ n w, ‖d' n w‖ ≤ M)
    (hdl : ∀ w, ∀ᶠ n in atTop, d n w = 0 ∧ d' n w = 0)
    (hA : ∀ n g, (A (W n Φ) : Fn k r (Wq →L[ℂ] Wp)) c g =
      chin n (zetaL k r z z' (Fin.last r) g) • (A Φ : Fn k r (Wq →L[ℂ] Wp)) c g +
        d n (zetaL k r z z' (Fin.last r) g) • (Bo Φ : Fn k r (Wq →L[ℂ] Wp)) c g)
    (hA' : ∀ n g, (A' (W n Ψ) : Fn k r (Wq →L[ℂ] Wp)) c g =
      chin n (zetaL k r z z' (Fin.last r) g) • (A' Ψ : Fn k r (Wq →L[ℂ] Wp)) c g +
        d' n (zetaL k r z z' (Fin.last r) g) • (B' Ψ : Fn k r (Wq →L[ℂ] Wp)) c g)
    (h1 : Integrable (fun x : Mt k r => B.hsInner ((A Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h2 : Integrable (fun x : Mt k r => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((A' Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h3 : Integrable (fun x : Mt k r => B.hsInner ((Bo Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h4 : Integrable (fun x : Mt k r => B.hsInner ((Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((B' Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (hcpt : ∀ n, pairAt μ (A (W n Φ)) (W n Ψ) c = pairAt μ (W n Φ) (A' (W n Ψ)) c) :
    pairAt μ (A Φ) Ψ c = pairAt μ Φ (A' Ψ) c := by
  have hζ : Continuous (fun x : Mt k r => zetaL k r z z' (Fin.last r) (Matrix.of x)) :=
    (Formalism.FourierDecayAlt.P.Qx5.zetaL_contDiff k r z z' (Fin.last r)).continuous.comp
      (continuous_snd.comp (cslice_continuous c))
  unfold pairAt
  refine pair_lim (μ := μ) (fun x => (Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
    (fun x => (Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x)) (fun x => (A Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
    (fun x => (Bo Φ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
    (fun x => (A' Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
    (fun x => (B' Ψ : Fn k r (Wq →L[ℂ] Wp)) c (Matrix.of x))
    (fun n x => chin n (zetaL k r z z' (Fin.last r) (Matrix.of x)))
    (fun n x => d n (zetaL k r z z' (Fin.last r) (Matrix.of x)))
    (fun n x => d' n (zetaL k r z z' (Fin.last r) (Matrix.of x))) M
    (fun n => ((chin_contDiff n).continuous.comp hζ).aestronglyMeasurable)
    (fun n => ((hdc n).comp hζ).aestronglyMeasurable) (fun n => ((hd'c n).comp hζ).aestronglyMeasurable)
    (fun n x => norm_chin_le n _) (fun n x => hd n _) (fun n x => hd' n _) (fun x => ?_) h1 h2 h3 h4 (fun n => ?_)
  · filter_upwards [eventually_lt (zetaL k r z z' (Fin.last r) (Matrix.of x)),
      hdl (zetaL k r z z' (Fin.last r) (Matrix.of x))] with n hn hn'
    exact ⟨(chin_eventually_one n _ hn).eq_of_nhds, hn'.1, hn'.2⟩
  · have h := hcpt n
    unfold pairAt at h
    simp only [hA, hA', Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW n)] at h
    exact h
end Formalism.FourierDecayAlt.P5.HerB
