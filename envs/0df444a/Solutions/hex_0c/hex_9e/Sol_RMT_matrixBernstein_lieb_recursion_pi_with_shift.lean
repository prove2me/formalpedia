-- Prove2me | solution 1 for RMT.matrixBernstein_lieb_recursion_pi_with_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:04:18.302208+00:00
-- url     : https://prove2.me/submissions/93bd130b-ac36-4395-9964-3ad2adffdad3

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_6b.hex_44.Thm_RMT_matrixBernsteinLogMgfSum_piFamily
import Theorems.hex_dc.hex_b0.Thm_RMT_matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
import Theorems.hex_51.hex_43.Thm_RMT_matrixBernstein_lieb_one_step_of_integrable_norm_bound
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (h_integrable :
      ∀ i, Integrable (fun A : Matrix (Fin n) (Fin n) ℝ => A) (μs i))
    (h_symmetric : ∀ i, ∀ᵐ A ∂μs i, A.IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ A ∂μs i, ‖A‖ ≤ K)
    (htrace_int :
      Integrable
        (fun p : Fin N → Matrix (Fin n) (Fin n) ℝ =>
          Matrix.trace
            (NormedSpace.exp (H + l • matrixBernsteinSum matrixBernsteinPiFamily p)))
        (Measure.pi μs)) :
    ∫ p : Fin N → Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace
          (NormedSpace.exp (H + l • matrixBernsteinSum matrixBernsteinPiFamily p))
        ∂Measure.pi μs ≤
      Matrix.trace
        (NormedSpace.exp
          (H + matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) := by
  induction N generalizing H with
  | zero =>
      simp [matrixBernsteinSum, matrixBernsteinLogMgfSum]
  | succ N ih =>
      let Mat : Type := Matrix (Fin n) (Fin n) ℝ
      let μtail : Fin N → Measure Mat := fun i => μs i.succ
      let tailLog : Mat :=
        matrixBernsteinLogMgfSum (Measure.pi μtail) matrixBernsteinPiFamily l
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Mat) (0 : Fin (N + 1))
      let ν : Measure (Mat × (Fin N → Mat)) := (μs 0).prod (Measure.pi μtail)
      let g : Mat × (Fin N → Mat) → ℝ :=
        fun z =>
          Matrix.trace
            (NormedSpace.exp
              (H + l • (z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2)))
      haveI : ∀ i, IsProbabilityMeasure (μtail i) := by
        intro i
        dsimp [μtail]
        infer_instance
      have hmp : MeasurePreserving e (Measure.pi μs) ν := by
        simpa [e, ν, μtail] using
          (measurePreserving_piFinSuccAbove (μ := μs) (0 : Fin (N + 1)))
      have hlog_split :
          matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l =
            CFC.log (∫ A : Mat, NormedSpace.exp (l • A) ∂μs 0) + tailLog := by
        dsimp [tailLog]
        rw [matrixBernsteinLogMgfSum_piFamily (μs := μs) (l := l),
          matrixBernsteinLogMgfSum_piFamily (μs := μtail) (l := l),
          Fin.sum_univ_succ]
      have htail_integrable :
          ∀ i, Integrable (fun A : Mat => A) (μtail i) := by
        intro i
        exact h_integrable i.succ
      have htail_symmetric : ∀ i, ∀ᵐ A ∂μtail i, A.IsHermitian := by
        intro i
        exact h_symmetric i.succ
      have htail_norm_bound : ∀ i, ∀ᵐ A ∂μtail i, ‖A‖ ≤ K := by
        intro i
        exact h_norm_bound i.succ
      have htailLog : tailLog.IsHermitian := by
        classical
        dsimp [tailLog, matrixBernsteinLogMgfSum]
        refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?base ?step
        · simp
        · intro i s his hs
          rw [Finset.sum_insert his]
          have hlog :
              (CFC.log
                (matrixBernsteinIndividualMgf (Measure.pi μtail)
                  matrixBernsteinPiFamily l i)).IsHermitian :=
            (show IsSelfAdjoint
                (CFC.log
                  (matrixBernsteinIndividualMgf (Measure.pi μtail)
                    matrixBernsteinPiFamily l i)) from
              IsSelfAdjoint.log).isHermitian
          exact hlog.add hs
      have hg_meas : AEStronglyMeasurable g ν := by
        letI : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat
        have hsum_tail :
            Continuous (fun q : Fin N → Mat => matrixBernsteinSum matrixBernsteinPiFamily q) := by
          unfold matrixBernsteinSum matrixBernsteinPiFamily
          fun_prop
        have hsum :
            Continuous (fun z : Mat × (Fin N → Mat) =>
              z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2) :=
          continuous_fst.add (hsum_tail.comp continuous_snd)
        have hinside :
            Continuous (fun z : Mat × (Fin N → Mat) =>
              H + l • (z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2)) :=
          continuous_const.add ((continuous_const_smul l).comp hsum)
        have hexp :
            Continuous (fun z : Mat × (Fin N → Mat) =>
              NormedSpace.exp
                (H + l • (z.1 + matrixBernsteinSum matrixBernsteinPiFamily z.2))) :=
          NormedSpace.exp_continuous.comp hinside
        have htrace : Continuous (fun A : Mat => Matrix.trace A) := by
          fun_prop
        exact (htrace.comp hexp).aestronglyMeasurable
      have hcomp_int : Integrable (g ∘ e) (Measure.pi μs) := by
        convert htrace_int using 1
        ext p
        simp [g, e, Mat, matrixBernsteinSum, Fin.sum_univ_succ, Fin.tail_def, smul_add]
      have hν_int : Integrable g ν :=
        (hmp.integrable_comp hg_meas).1 hcomp_int
      have hsection_int :
          ∀ᵐ A ∂μs 0, Integrable (fun q : Fin N → Mat => g (A, q)) (Measure.pi μtail) :=
        hν_int.prod_right_ae
      have hright_int :
          Integrable
            (fun A : Mat =>
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A))) (μs 0) := by
        let Xid : Fin 1 → Mat → Mat := fun _ A => A
        exact matrixBernstein_lieb_trace_integrable_of_integrable_norm_bound
          (μ := μs 0) (X := Xid) (K := K) (l := l)
          (H := H + tailLog) (i := 0)
          (by simpa [Xid] using h_integrable 0)
          (by simpa [Xid] using h_norm_bound 0)
      have hinner_le :
          (fun A : Mat => ∫ q : Fin N → Mat, g (A, q) ∂Measure.pi μtail) ≤ᵐ[μs 0]
            fun A : Mat => Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) := by
        filter_upwards [h_symmetric 0, hsection_int] with A hA hA_int
        have hshift : (H + l • A).IsHermitian := by
          have hl_self : IsSelfAdjoint l := by
            rw [isSelfAdjoint_iff]
            simp
          exact hH.add (hA.smul hl_self)
        have htail :=
          ih (H := H + l • A) (μs := μtail) hshift
            htail_integrable htail_symmetric htail_norm_bound
            (by
              refine hA_int.congr ?_
              filter_upwards with q
              simp [g, smul_add, add_assoc])
        simpa [g, tailLog, smul_add, add_assoc, add_comm, add_left_comm] using htail
      have hfirst :
          ∫ A : Mat, ∫ q : Fin N → Mat, g (A, q) ∂Measure.pi μtail ∂μs 0 ≤
            ∫ A : Mat,
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) ∂μs 0 :=
        integral_mono_ae hν_int.integral_prod_left hright_int hinner_le
      have hsecond :
          ∫ A : Mat,
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) ∂μs 0 ≤
            Matrix.trace
              (NormedSpace.exp
                (H + tailLog + CFC.log (∫ A : Mat, NormedSpace.exp (l • A) ∂μs 0))) := by
        let Xid : Fin 1 → Mat → Mat := fun _ A => A
        have hraw :=
          matrixBernstein_lieb_one_step_of_integrable_norm_bound
            (μ := μs 0) (X := Xid) (K := K) (l := l)
            (H := H + tailLog) (i := (0 : Fin 1))
            (hH.add htailLog)
            (by simpa [Xid] using h_integrable 0)
            (by simpa [Xid] using h_symmetric 0)
            (by simpa [Xid] using h_norm_bound 0)
        simpa [Xid, matrixBernsteinIndividualMgf, Mat] using hraw
      calc
        ∫ p : Fin (N + 1) → Mat,
            Matrix.trace
              (NormedSpace.exp
                (H + l • matrixBernsteinSum matrixBernsteinPiFamily p)) ∂Measure.pi μs =
            ∫ z : Mat × (Fin N → Mat), g z ∂ν := by
              calc
                ∫ p : Fin (N + 1) → Mat,
                    Matrix.trace
                      (NormedSpace.exp
                        (H + l • matrixBernsteinSum matrixBernsteinPiFamily p))
                    ∂Measure.pi μs =
                    ∫ p : Fin (N + 1) → Mat, g (e p) ∂Measure.pi μs := by
                      simp [g, e, Mat, matrixBernsteinSum, Fin.sum_univ_succ,
                        Fin.tail_def, smul_add]
                _ = ∫ z : Mat × (Fin N → Mat), g z ∂ν := hmp.integral_comp' g
        _ = ∫ A : Mat, ∫ q : Fin N → Mat, g (A, q) ∂Measure.pi μtail ∂μs 0 := by
              rw [integral_prod g hν_int]
        _ ≤ ∫ A : Mat,
              Matrix.trace (NormedSpace.exp (H + tailLog + l • A)) ∂μs 0 := hfirst
        _ ≤ Matrix.trace
              (NormedSpace.exp
                (H + tailLog + CFC.log (∫ A : Mat, NormedSpace.exp (l • A) ∂μs 0))) :=
              hsecond
        _ = Matrix.trace
              (NormedSpace.exp
                (H + matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l)) := by
              rw [hlog_split]
              congr 2
              ac_rfl
end RMT
