-- Prove2me | Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
-- name    : DeGiorgi_MoserIteration_CutoffPrep_Basics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:34:09.718794+00:00
-- url     : https://prove2.me/theorems/0df1bcaf-3b52-5196-8af3-bfde89d6f717
-- title:
--   Basics
-- statement:
--   Definitions and structural lemmas for Basics, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_98.hex_20.Thm_DeGiorgi_exists_smooth_W12_approx_on_unitBall
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_7b.hex_76.Thm_DeGiorgi_sobolev_chain_rule
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def moserPowerCutoff
    (η u : E → ℝ) (p : ℝ) : E → ℝ :=
  fun x => η x * |max (u x) 0| ^ (p / 2)
noncomputable def moserFderivVec
    (η : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ η x)
noncomputable def MemW1pWitness.comp_smooth_bounded
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    MemW1pWitness 2 (fun x => Φ (u x)) Ω := by
  classical
  let M : ℝ := Classical.choose hΦ'_bdd
  have hM : ∀ t, |deriv Φ t| ≤ M := Classical.choose_spec hΦ'_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hΦ_lip : LipschitzWith ⟨M, hM_nonneg⟩ Φ :=
    lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
      change ‖deriv Φ t‖ ≤ M
      exact (Real.norm_eq_abs _).symm ▸ hM t)
  have hΦ_abs_le : ∀ t, |Φ t| ≤ M * |t| := by
    intro t
    have ht := hΦ_lip.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, hΦ0, sub_zero, sub_zero] at ht
    exact ht
  have hcomp_memLp :
      MemLp (fun x => Φ (u x)) 2 (volume.restrict Ω) := by
    refine MemLp.of_le_mul (g := u) (c := M) hu.memLp ?_ ?_
    · exact hΦ.continuous.comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_nonneg] using hΦ_abs_le (u x)
  exact
    { memLp := hcomp_memLp
      weakGrad := fun x => WithLp.toLp 2 fun i => deriv Φ (u x) * hu.weakGrad x i
      weakGrad_component_memLp := by
        intro i
        refine MemLp.of_le_mul (g := fun x => hu.weakGrad x i) (c := M)
          (hu.weakGrad_component_memLp i) ?_ ?_
        · exact
            (((hΦ.continuous_deriv (by simp)).comp_aestronglyMeasurable
              hu.memLp.aestronglyMeasurable).mul
              (hu.weakGrad_component_memLp i).aestronglyMeasurable)
        · exact Filter.Eventually.of_forall fun x => by
            calc
              ‖deriv Φ (u x) * hu.weakGrad x i‖
                  = |deriv Φ (u x)| * ‖hu.weakGrad x i‖ := by
                      rw [norm_mul, Real.norm_eq_abs]
              _ ≤ M * ‖hu.weakGrad x i‖ := by
                    gcongr
                    exact hM (u x)
      isWeakGrad := by
        intro i
        simpa [HasWeakPartialDeriv, HasWeakPartialDeriv'] using
          (sobolev_chain_rule (d := d) hΩ
            (hwd := hu.isWeakGrad i) (hu := hu.memW1p)
            (hg_Lp := hu.weakGrad_component_memLp i)
            (Φ := Φ) hΦ hΦ0 hΦ'_bdd) }
theorem moser_shiftApprox_on_ball_of_unitBall
    {u : E → ℝ} {s θ : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Filter.Tendsto
        (fun n =>
          eLpNorm (fun x => ψ n x - (u x - θ)) 2
            (volume.restrict (Metric.ball (0 : E) s)))
        Filter.atTop (nhds 0) ∧
      (∀ i : Fin d,
        Filter.Tendsto
          (fun n =>
            eLpNorm
              (fun x =>
                (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) -
                  (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad x i)
              2 (volume.restrict (Metric.ball (0 : E) s)))
          Filter.atTop (nhds 0)) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let huShift : MemW1pWitness 2 (fun x => u x - θ) (Metric.ball (0 : E) 1) :=
    hu1.sub_const Metric.isOpen_ball θ
  rcases exists_smooth_W12_approx_on_unitBall (d := d) huShift with
    ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
  refine ⟨ψ, ?_, hψ_compact, ?_, ?_⟩
  · intro n
    exact (hψ_smooth n).of_le (by norm_num)
  · refine ENNReal.tendsto_nhds_zero.2 ?_
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hψ_fun ε hε] with m hm
    exact le_trans
      (eLpNorm_mono_measure (fun x => ψ m x - (u x - θ))
        (Measure.restrict_mono_set volume (Metric.ball_subset_ball hs1)))
      hm
  · intro i
    refine ENNReal.tendsto_nhds_zero.2 ?_
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (hψ_grad i) ε hε] with m hm
    have hmono :
        eLpNorm
          (fun x =>
            (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) -
              (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad x i)
          2 (volume.restrict (Metric.ball (0 : E) s)) ≤
          eLpNorm
            (fun x =>
              (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
            2 (volume.restrict (Metric.ball (0 : E) 1)) := by
      simpa [MemW1pWitness.restrict] using
        (eLpNorm_mono_measure
          (fun x =>
            (fderiv ℝ (ψ m) x) (EuclideanSpace.single i 1) - hu1.weakGrad x i)
          (Measure.restrict_mono_set volume (Metric.ball_subset_ball hs1)))
    exact le_trans hmono hm
omit [NeZero d] in
theorem positivePartSub_sub_positivePartSub_eq_min_posPart
    {u : E → ℝ} {N : ℝ} (hN : 0 ≤ N) :
    (fun x => positivePartSub u 0 x - positivePartSub u N x) =
      fun x => min (max (u x) 0) N := by
  funext x
  by_cases hx0 : u x ≤ 0
  · have hsub0 : positivePartSub u 0 x = 0 := by
      simp [positivePartSub, hx0]
    have hsubN : positivePartSub u N x = 0 := by
      have hxN : u x - N ≤ 0 := by linarith
      simp [positivePartSub, hxN]
    have hmin : min (max (u x) 0) N = 0 := by
      simp [hx0, hN]
    simp [hsub0, hsubN, hmin]
  · have hx0' : 0 < u x := lt_of_not_ge hx0
    by_cases hxN : u x ≤ N
    · have hsub0 : positivePartSub u 0 x = u x := by
        simp [positivePartSub, hx0'.le]
      have hsubN : positivePartSub u N x = 0 := by
        have hxN' : u x - N ≤ 0 := by linarith
        simp [positivePartSub, hxN']
      have hmin : min (max (u x) 0) N = u x := by
        rw [show max (u x) 0 = u x by simp [hx0'.le]]
        exact min_eq_left hxN
      linarith
    · have hxN' : N < u x := lt_of_not_ge hxN
      have hsub0 : positivePartSub u 0 x = u x := by
        simp [positivePartSub, hx0'.le]
      have hsubN : positivePartSub u N x = u x - N := by
        have hxN0 : 0 ≤ u x - N := by linarith
        simp [positivePartSub, hxN0]
      have hmin : min (max (u x) 0) N = N := by
        rw [show max (u x) 0 = u x by simp [hx0'.le]]
        exact min_eq_right hxN'.le
      linarith
noncomputable def moserClippedPosPartWitness
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    MemW1pWitness 2 (fun x => min (max (u x) 0) N) (Metric.ball (0 : E) s) := by
  let huS : MemW1pWitness 2 u (Metric.ball (0 : E) s) :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  have happrox0 :=
    moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := 0) hs hs1 hu1
  have happroxN :=
    moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := N) hs hs1 hu1
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) (Metric.ball (0 : E) s) :=
    positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := s)
      hs huS 0 happrox0
  let hwN : MemW1pWitness 2 (positivePartSub u N) (Metric.ball (0 : E) s) :=
    positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := s)
      hs huS N happroxN
  let hwClip :
      MemW1pWitness 2
        (fun x => positivePartSub u 0 x + ((-1 : ℝ) * positivePartSub u N x))
        (Metric.ball (0 : E) s) :=
    hw0.add (hwN.smul (-1))
  have hEq :
      (fun x => min (max (u x) 0) N) =
        (fun x => positivePartSub u 0 x + ((-1 : ℝ) * positivePartSub u N x)) := by
    simpa [sub_eq_add_neg] using
      (positivePartSub_sub_positivePartSub_eq_min_posPart (u := u) hN).symm
  refine
    { memLp := by
        rw [hEq]
        simpa using hwClip.memLp
      weakGrad := hwClip.weakGrad
      weakGrad_component_memLp := hwClip.weakGrad_component_memLp
      isWeakGrad := by
        rw [hEq]
        simpa using hwClip.isWeakGrad }
end DeGiorgi


