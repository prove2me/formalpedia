-- Prove2me | Definitions.hex_9c.hex_77.Def_EulerChunk3641_019fb
-- name    : EulerChunk3641_019fb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:08:48.470742+00:00
-- url     : https://prove2.me/theorems/9c773697-addc-525d-b880-355abb312faa
-- title:
--   EulerChunk3641_019fb
-- statement:
--   EulerChunk3641_019fb is the next chunk after EulerChunk3641_019fa in the Euler chunk development. Its sole first import is the published SERVER module Definitions.Def_EulerChunk3641_019fa (PUBLISHED run527 4th poll, job 68d1c723-393f-43f8-8af2-b8d735df12bf, theorem_id e46a8138-092e-55da-88d3-87379d04a414, server sha 243b6451472965735082cd6138bf8cb2994bf62966d24e52fe499cc15e3b949f recomputed from poll definitions field; server name EulerChunk3641_019fa == staged L1 exactly, no fresh-restage/repoint needed). Header-complete sole-L1 (115 stripped imports; final header L1 only). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/notation/local-notation absent). gate527 own-olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019fb (8.1s) WALL 9.39s <=120s peakRSS 7192292KiB pinned v4.33.1 shared-cache euler-chunk sandbox (wave2/euler-chunk/sandbox; sandbox byte-identical asserted; sandbox-clear 0s bounded cwd-scoped /proc exe-filtered, only own-module oleans deleted), FULL64 recomputed fresh == metadata handoffs/euler/019fb-successor/metadata.json (45ec57732748c75196daf9126f61e09362bc18a25d87448921d8521098398947).

import Definitions.hex_e4.hex_6a.Def_EulerChunk3641_019fa

section EulerChunkUnit

/-! The actual compact base datum has factorial bounds uniform in the
small transverse parameter. All constants use the fixed cutoff only. -/

noncomputable section

namespace EulerBaseDatum

open Set Filter ContinuousLinearMap MeasureTheory EulerSmoothLimit EulerVectorCalculus
  EulerSpatialCutoffs EulerGevrey EulerGevreyFunctions EulerLpTranslation EulerOperatorGevreyCalculus
  EulerMeanBoundary EulerMeanCutoffCurl EulerPacketPiola
open scoped ContDiff Topology

theorem coordinate_norm_le (i : Fin 3) : ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  change ‖x i‖ ≤ 1*‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x i

theorem coordinate_bound_on_ball (i : Fin 3) (x : Space) (hx : ‖x‖ ≤ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y : Space => y i) x‖ ≤ 2*majorant 256 0 n := by
  apply (linear_bound_on_ball (EuclideanSpace.proj i) 2 256 (by norm_num) (by norm_num) x hx n).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith [coordinate_norm_le i])
    (majorant_nonneg 256 (by norm_num) 0 n)

theorem linear_coordinate_bound_on_ball (L : Space →L[ℝ] Space) (i : Fin 3)
    (x : Space) (hx : ‖x‖ ≤ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => L y i) x‖ ≤ (2*‖L‖)*majorant 256 0 n := by
  have hL : ‖(EuclideanSpace.proj i).comp L‖ ≤ ‖L‖ := by
    apply (opNorm_comp_le _ _).trans
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (coordinate_norm_le i) (norm_nonneg L))
  apply (linear_bound_on_ball ((EuclideanSpace.proj i).comp L) 2 256
    (by norm_num) (by norm_num) x hx n).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (majorant_nonneg 256 (by norm_num) 0 n)

theorem linearPotential_bound (L : Space →L[ℝ] Space) (i : Fin 3)
    (x : Space) (hx : ‖x‖ ≤ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (linearPotential L i) x‖ ≤ (24*‖L‖)*majorant 256 0 n := by
  let f : Space → ℝ := fun y => y (i+1)*L y (i+2)
  let g : Space → ℝ := fun y => y (i+2)*L y (i+1)
  have hs (a b : Fin 3) : ContDiff ℝ ∞ (fun y : Space => y a*L y b) :=
    (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.mul
      ((EuclideanSpace.proj b : Space →L[ℝ] ℝ).contDiff.comp L.contDiff)
  have hp (a b : Fin 3) :
      ‖iteratedFDeriv ℝ n (fun y : Space => y a*L y b) x‖ ≤ (12*‖L‖)*majorant 256 0 n := by
    have h := product_bound_at (fun y : Space => y a) (fun y => L y b)
      (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff
      ((EuclideanSpace.proj b : Space →L[ℝ] ℝ).contDiff.comp L.contDiff)
      256 2 (2*‖L‖) (by norm_num) (by norm_num) (by positivity) x
      (coordinate_bound_on_ball a x hx) (linear_coordinate_bound_on_ball L b x hx) n
    convert h using 1
    ring
  have hfg : ‖iteratedFDeriv ℝ n (f-g) x‖ ≤ (24*‖L‖)*majorant 256 0 n := by
    rw [iteratedFDeriv_sub_apply ((hs (i+1) (i+2)).contDiffAt.of_le ENat.LEInfty.out)
      ((hs (i+2) (i+1)).contDiffAt.of_le ENat.LEInfty.out)]
    exact (norm_sub_le _ _).trans ((add_le_add (hp (i+1) (i+2)) (hp (i+2) (i+1))).trans_eq (by ring))
  change ‖iteratedFDeriv ℝ n ((-1/3 : ℝ) • (f-g)) x‖ ≤ _
  have hfgsm : ContDiff ℝ ∞ (f-g) := (hs (i+1) (i+2)).sub (hs (i+2) (i+1))
  rw [iteratedFDeriv_const_smul_apply (a := (-1/3 : ℝ)) (f := f-g)
    (hfgsm.contDiffAt.of_le ENat.LEInfty.out),norm_smul]
  exact (mul_le_mul_of_nonneg_right (by norm_num : ‖(-1/3 : ℝ)‖ ≤ 1)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hfg)

def cutoffAmplitude : ℝ := (9*(1+3/EulerGevreyCutoff.bumpMass)^2)^3

theorem cutoffAmplitude_nonneg : 0 ≤ cutoffAmplitude := by unfold cutoffAmplitude; positivity

def potentialAmplitude (L : Space →L[ℝ] Space) : ℝ := 3*cutoffAmplitude*(24*‖L‖)

theorem potentialAmplitude_nonneg (L : Space →L[ℝ] Space) : 0 ≤ potentialAmplitude L := by
  unfold potentialAmplitude
  exact mul_nonneg (mul_nonneg (by norm_num) cutoffAmplitude_nonneg) (by positivity)

theorem potential_bound (L : Space →L[ℝ] Space) (i : Fin 3) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (potential L i) x‖ ≤ potentialAmplitude L*majorant 256 0 n := by
  exact compact_product_bound outerCutoff (linearPotential L i) outerCutoff_contDiff
    (contDiff_linearPotential L i) (Metric.closedBall 0 2) outerCutoff_support
    256 cutoffAmplitude (24*‖L‖) (by norm_num) cutoffAmplitude_nonneg (by positivity)
    outerCutoff_gevrey (fun y hy => linearPotential_bound L i y
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy)) n x

def vectorPotential (L : Space →L[ℝ] Space) (x : Space) : Space :=
  ∑ i : Fin 3, potential L i x • EuclideanSpace.single i 1

@[simp] theorem vectorPotential_apply (L : Space →L[ℝ] Space) (x : Space) (i : Fin 3) :
    vectorPotential L x i=potential L i x := by
  fin_cases i <;> simp [vectorPotential,Fin.sum_univ_three]

theorem vectorPotential_smooth (L : Space →L[ℝ] Space) : ContDiff ℝ ∞ (vectorPotential L) :=
  ContDiff.sum (fun i _ => (potential_smooth L i).smul contDiff_const)

def coordinateEmbedding (i : Fin 3) : ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)

theorem coordinateEmbedding_norm (i : Fin 3) : ‖coordinateEmbedding i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  change ‖x • (EuclideanSpace.single i 1 : Space)‖ ≤ 1*‖x‖
  simp [norm_smul]

theorem vectorPotential_bound (L : Space →L[ℝ] Space) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (vectorPotential L) x‖ ≤ (3*potentialAmplitude L)*majorant 256 0 n := by
  unfold vectorPotential
  have hs (i : Fin 3) : ContDiff ℝ ∞ (fun y => potential L i y • (EuclideanSpace.single i 1 : Space)) :=
    (potential_smooth L i).smul contDiff_const
  rw [iteratedFDeriv_fun_sum_apply
    (f := fun i y => potential L i y • (EuclideanSpace.single i 1 : Space))
    (u := Finset.univ) (fun i _ => (hs i).contDiffAt.of_le ENat.LEInfty.out)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 3, potentialAmplitude L*majorant 256 0 n := by
      apply Finset.sum_le_sum
      intro i _
      exact contraction_bound (coordinateEmbedding i) (coordinateEmbedding_norm i)
        (potential L i) (potential_smooth L i) 256 (potentialAmplitude L)
        (by norm_num) (potentialAmplitude_nonneg L) 0 (potential_bound L i) n x
    _ = _ := by simp; ring

theorem velocity_eq_curlOperator (L : Space →L[ℝ] Space) :
    velocity L = fun x => curlOperator (fderiv ℝ (vectorPotential L) x) := by
  funext x
  rw [curlOperator_apply,← vectorCurl_eq_matrix _ x
    ((vectorPotential_smooth L).differentiable (by simp) x)]
  have he : (fun i x => vectorPotential L x i)=potential L := by
    funext i y
    exact vectorPotential_apply L y i
  exact congrArg (fun f => curl f x) he.symm

def velocityAmplitude (L : Space →L[ℝ] Space) : ℝ :=
  ‖curlOperator‖*(3*potentialAmplitude L*256)

theorem velocityAmplitude_nonneg (L : Space →L[ℝ] Space) : 0 ≤ velocityAmplitude L := by
  unfold velocityAmplitude
  apply mul_nonneg
  · exact norm_nonneg curlOperator
  · exact mul_nonneg (mul_nonneg (by norm_num) (potentialAmplitude_nonneg L)) (by norm_num)

theorem velocity_sup_bound (L : Space →L[ℝ] Space) : HasSupBound (velocity L) (velocityAmplitude L) 1024 := by
  have hp : HasSupBound (vectorPotential L) (3*potentialAmplitude L) 256 := by
    intro n x
    simpa only [majorant,Nat.add_zero,mul_assoc] using vectorPotential_bound L n x
  have hd := hp.derivative (mul_nonneg (by norm_num) (potentialAmplitude_nonneg L))
    (by norm_num : (0 : ℝ) ≤ 256)
  rw [velocity_eq_curlOperator]
  intro n x
  have h := linear_bound curlOperator (fderiv ℝ (vectorPotential L))
    ((vectorPotential_smooth L).fderiv_right (m := ∞) (by simp))
    1024 (3*potentialAmplitude L*256) 0 (fun j y => by
      simpa only [majorant,Nat.add_zero,mul_assoc,show 4*(256 : ℝ)=1024 by norm_num] using hd j y) n x
  simpa only [velocityAmplitude,majorant,Nat.add_zero,mul_assoc] using h

def volumeFactor : ℝ := (volume (Metric.closedBall (0 : Space) 2)).toReal^(1/2 : ℝ)

theorem volumeFactor_nonneg : 0 ≤ volumeFactor := Real.rpow_nonneg (ENNReal.toReal_nonneg) _

theorem field_jet_bound (L : Space →L[ℝ] Space) :
    (field L).HasJetBound (velocityAmplitude L*volumeFactor) 1024 :=
  SmoothL2Field.hasJetBound_of_support_sup (field L) (Metric.closedBall 0 2)
    (isCompact_closedBall (0 : Space) 2).measure_lt_top.ne (velocity_support L)
    (velocityAmplitude L) 1024 (velocityAmplitude_nonneg L) (by norm_num) (velocity_sup_bound L)

end EulerBaseDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-! Keeping the physical label scale in the coefficient bounds gives one
factor ell for each normalized spatial derivative. This factor is needed
in the neighboring-label estimates of the induction. -/

noncomputable section

namespace EulerOperatorGevreyCalculus

open EulerGevrey
open scoped ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem scalar_precomp_bound (f : E → V) (hf : ContDiff ℝ ∞ f)
    (C R ell : ℝ) (hell : 0 ≤ ell)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*majorant R 0 n) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => f (ell • y)) x‖ ≤ C*majorant (ell*R) 0 n := by
  rw [iteratedFDeriv_comp_const_smul ell (hf.of_le ENat.LEInfty.out),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hell n)]
  calc
    _ ≤ ell^n*(C*majorant R 0 n) := mul_le_mul_of_nonneg_left (hb n (ell • x)) (pow_nonneg hell n)
    _ = _ := by simp only [majorant,Nat.add_zero,mul_pow]; ring

end EulerOperatorGevreyCalculus

namespace EulerParentPacketFrames.LabelData

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerLpTranslation
  EulerPacketParentLabelBounds EulerPacketCofactor EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff BoundedContinuousFunction

variable {G : Parent} (L : LabelData G)

def scaledRadius : ℝ := G.ell*coefficientRadius L.K

theorem scaledRadius_nonneg : 0 ≤ L.scaledRadius :=
  mul_nonneg G.ell_pos.le (coefficientRadius_nonneg L.K)

theorem scaled_gradient_bound (A : SmoothL2Field Space) (hA : HasLabelBound L.K A)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ A.field (G.ell • y)) x‖ ≤
      gradientAmplitude L.K*majorant L.scaledRadius 0 n := by
  apply scalar_precomp_bound (fderiv ℝ A.field) (A.smooth.fderiv_right (m := ∞) (by simp))
    (gradientAmplitude L.K) (coefficientRadius L.K) G.ell G.ell_pos.le
  intro j y
  have h := source_gradient_bound A.toLp A.translation_contDiff A.field A.smooth A.toLp_ae
    L.K (zero_le_one.trans L.K_one) hA (ContinuousLinearMap.id ℝ Space) norm_id_le j y
  simpa only [ContinuousLinearMap.id_apply] using h

theorem frame_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (G.frame.field t : Space → EndSpace) x‖ ≤
      frameAmplitude L.K*majorant L.scaledRadius 0 n := by
  have he : (G.frame.field t : Space → EndSpace)=
      fun y => ContinuousLinearMap.id ℝ Space+fderiv ℝ (L.displacement t).field (G.ell • y) :=
    funext (L.frame_match t)
  rw [he]
  apply scalar_precomp_bound (fun y => ContinuousLinearMap.id ℝ Space+fderiv ℝ (L.displacement t).field y)
    (contDiff_const.add ((L.displacement t).smooth.fderiv_right (m := ∞) (by simp)))
    (frameAmplitude L.K) (coefficientRadius L.K) G.ell G.ell_pos.le
  intro j y
  have h := source_deformation_bound (L.displacement t).toLp (L.displacement t).translation_contDiff
    (L.displacement t).field (L.displacement t).smooth (L.displacement t).toLp_ae
    L.K (zero_le_one.trans L.K_one) (L.displacement_bound t)
    (ContinuousLinearMap.id ℝ Space) norm_id_le j y
  simpa only [ContinuousLinearMap.id_apply] using h

theorem first_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (G.first.field t : Space → EndSpace) x‖ ≤
      gradientAmplitude L.K*majorant L.scaledRadius 0 n := by
  have he : (G.first.field t : Space → EndSpace)=
      fun y => fderiv ℝ (L.velocity t).field (G.ell • y) := funext (L.first_match t)
  rw [he]
  exact L.scaled_gradient_bound (L.velocity t) (L.velocity_bound t) n x

theorem second_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (G.second.field t : Space → EndSpace) x‖ ≤
      gradientAmplitude L.K*majorant L.scaledRadius 0 n := by
  have he : (G.second.field t : Space → EndSpace)=
      fun y => fderiv ℝ (L.acceleration t).field (G.ell • y) := funext (L.second_match t)
  rw [he]
  exact L.scaled_gradient_bound (L.acceleration t) (L.acceleration_bound t) n x

theorem inverse_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (G.inverse.field t : Space → EndSpace) x‖ ≤
      (9*(frameAmplitude L.K)^2)*majorant L.scaledRadius 0 n :=
  coefficientInverse_bound G.frame.toSmoothCoefficientPath G.inverse.field G.frame_det G.inverse_left
    L.scaledRadius (frameAmplitude L.K) L.scaledRadius_nonneg (frameAmplitude_nonneg L.K)
    L.frame_scaled_bound n t x

theorem strain_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (G.strain.field t : Space → EndSpace) x‖ ≤
      (27*(frameAmplitude L.K)^2*gradientAmplitude L.K)*majorant L.scaledRadius 0 n :=
  coefficientStrain_bound G.frame.toSmoothCoefficientPath G.first.toSmoothCoefficientPath
    G.strain.toSmoothCoefficientPath G.frame_det G.strain_equation L.scaledRadius
    (frameAmplitude L.K) (gradientAmplitude L.K) L.scaledRadius_nonneg
    (frameAmplitude_nonneg L.K) (gradientAmplitude_nonneg L.K)
    L.frame_scaled_bound L.first_scaled_bound n t x

theorem curvature_scaled_bound (n : ℕ) (t : Icc (0 : ℝ) G.T) (x : Space) :
    ‖iteratedFDeriv ℝ n (G.curvature.field t : Space → EndSpace) x‖ ≤
      (27*(frameAmplitude L.K)^2*gradientAmplitude L.K)*majorant L.scaledRadius 0 n :=
  coefficientCurvature_bound G.frame.toSmoothCoefficientPath G.second.toSmoothCoefficientPath
    G.curvature.toSmoothCoefficientPath G.frame_det G.second_equation L.scaledRadius
    (frameAmplitude L.K) (gradientAmplitude L.K) L.scaledRadius_nonneg
    (frameAmplitude_nonneg L.K) (gradientAmplitude_nonneg L.K)
    L.frame_scaled_bound L.second_scaled_bound n t x

end EulerParentPacketFrames.LabelData
end
end EulerChunkUnit

section EulerChunkUnit

/-! A short-interval estimate for actual differentiable trajectories.
The proof uses the supremum norm and the mean value inequality, so the
constant is two under the stated smallness condition. -/

noncomputable section

namespace EulerShortTimeLinearGrowth

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le_two (T L : ℝ) (hL : 0 ≤ L)
    (f f' : ℝ → E)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (f' t) (Icc (0 : ℝ) T) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ‖f' t‖ ≤ L*‖f t‖)
    (hshort : L*T ≤ 1/2)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖f t‖ ≤ 2*‖f s‖ := by
  have hT : 0 ≤ T := s.property.1.trans s.property.2
  have hsub : Icc (s : ℝ) T ⊆ Icc (0 : ℝ) T :=
    fun _ hr => ⟨s.property.1.trans hr.1,hr.2⟩
  have hd' (r : ℝ) (hr : r ∈ Icc (s : ℝ) T) :
      HasDerivWithinAt f (f' r) (Icc (s : ℝ) T) r :=
    (hd r (hsub hr)).mono hsub
  have hc : ContinuousOn f (Icc (s : ℝ) T) :=
    fun r hr => (hd' r hr).continuousWithinAt
  let V : C(Icc (s : ℝ) T,E) :=
    ⟨fun r => f r,continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hnorm (r : ℝ) (hr : r ∈ Icc (s : ℝ) T) : ‖f' r‖ ≤ L*‖V‖ :=
    (hb r (hsub hr)).trans
      (mul_le_mul_of_nonneg_left (V.norm_coe_le_norm ⟨r,hr⟩) hL)
  have hpoint (u : Icc (s : ℝ) T) :
      ‖V u‖ ≤ ‖f s‖+(L*T)*‖V‖ := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L*‖V‖)
      hd' hnorm (convex_Icc (s : ℝ) T) (show (s : ℝ) ∈ Icc (s : ℝ) T from
        ⟨le_rfl,s.property.2⟩) u.property
    have hdist : ‖(u : ℝ)-(s : ℝ)‖ ≤ T := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u.property.1)]
      linarith [s.property.1,u.property.2]
    have hdiff : ‖f u-f s‖ ≤ (L*T)*‖V‖ :=
      hh.trans ((mul_le_mul_of_nonneg_left hdist (mul_nonneg hL (norm_nonneg V))).trans_eq
        (by ring))
    calc
      ‖V u‖ = ‖(f u-f s)+f s‖ := by simp only [sub_add_cancel]; rfl
      _ ≤ ‖f u-f s‖+‖f s‖ := norm_add_le _ _
      _ ≤ (L*T)*‖V‖+‖f s‖ := add_le_add hdiff le_rfl
      _ = ‖f s‖+(L*T)*‖V‖ := add_comm _ _
  have hV : ‖V‖ ≤ ‖f s‖+(L*T)*‖V‖ :=
    (ContinuousMap.norm_le V (by positivity)).mpr hpoint
  have hsmall := mul_le_mul_of_nonneg_right hshort (norm_nonneg V)
  have hV' : ‖V‖ ≤ 2*‖f s‖ := by linarith
  exact (V.norm_coe_le_norm ⟨t,hst,t.property.2⟩).trans hV'

end EulerShortTimeLinearGrowth
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed source coordinate propagator is an actual physical
tangent solution after multiplication by F R.  Consequently a physical
propagator estimate supplies H3 with only the explicit F and F⁻¹ factors,
preserving exactly the time-profile ratio. -/

noncomputable section

namespace EulerPacketSourcePropagator

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerMeanCoefficients EulerTransversePacketProvider EulerSourceForwardCoefficient
  EulerLinearFundamentalExistence EulerLpSupportedConstructedEvolution
  EulerVolterraConvolution EulerTransverseGramInverse EulerTransverseNormalResidual
  EulerPacketCofactor EulerPacketPiola
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedSpace ℝ U := inferInstance
private local instance : NormedAddCommGroup Space := inferInstance
private local instance : NormedSpace ℝ Space := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] Space) := inferInstance
private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance
private local instance : NormedAlgebra ℝ (Space →ᵇ U →L[ℝ] U) := inferInstance

variable (D : Data U)

abbrev fundamental := fundamentalPath D.T D.T_pos.le
  (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)

def propagator (t s : Icc (0 : ℝ) D.T) (x : Space) : U →L[ℝ] U :=
  ((fundamental D).forward t x).comp ((fundamental D).backward s x)

def coordinate (s : Icc (0 : ℝ) D.T) (x : Space) (v : U) (t : ℝ) : U :=
  extendPath D.T D.T_pos.le (fundamental D).forward t x ((fundamental D).backward s x v)

def physical (s : Icc (0 : ℝ) D.T) (x : Space) (v : U) (t : ℝ) : Space :=
  extendPath D.T D.T_pos.le D.frame.field t x (coordinate D s x v t)

def physicalRhs (t : Icc (0 : ℝ) D.T) (x w : Space) : Space :=
  -(D.M.field t x) w+
    (2*⟪D.normal.field t x,(D.M.field t x) w⟫_ℝ/‖D.normal.field t x‖^2) • D.normal.field t x

@[simp] theorem coordinate_at (s t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    coordinate D s x v t = propagator D t s x v := by
  simp only [coordinate,propagator,extendPath,projIcc_of_mem D.T_pos.le t.property,comp_apply]

@[simp] theorem physical_at (s t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    physical D s x v t = D.frame.field t x (propagator D t s x v) := by
  simp only [physical,coordinate_at,extendPath,projIcc_of_mem D.T_pos.le t.property]

@[simp] theorem propagator_self (s : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    propagator D s s x v = v := by
  have h := congrArg (fun A : Space →ᵇ U →L[ℝ] U => A x v) ((fundamental D).forward_backward s)
  exact h

theorem physical_tangent (s t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    ⟪D.normal.field t x,physical D s x v t⟫_ℝ = 0 := by
  rw [physical_at]
  exact D.frame_tangent t x _

theorem coordinate_hasDerivWithinAt (s t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    HasDerivWithinAt (coordinate D s x v)
      (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower t x
        (coordinate D s x v t)) (Icc (0 : ℝ) D.T) t := by
  have hd := fundamental_pointwise_derivative D.T D.T_pos.le
    (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)
    t t.property x
  have ha := hd.clm_apply (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) D.T)
    ((fundamental D).backward s x v))
  simp only [extendPath,projIcc_of_mem D.T_pos.le t.property,map_zero,add_zero,comp_apply] at ha
  convert ha using 1
  · rfl
  · simp only [coordinate,extendPath,projIcc_of_mem D.T_pos.le t.property]

theorem physical_hasDerivWithinAt (s t : Icc (0 : ℝ) D.T) (x : Space) (v : U) :
    HasDerivWithinAt (physical D s x v) (physicalRhs D t x (physical D s x v t))
      (Icc (0 : ℝ) D.T) t := by
  let a := coordinate D s x v t
  let b := sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower t x a
  have hd : HasDerivWithinAt (physical D s x v)
      (D.frameDerivative.field t x a+D.frame.field t x b) (Icc (0 : ℝ) D.T) t := by
    have hp := (D.frame_derivative t t.property x).clm_apply (coordinate_hasDerivWithinAt D s t x v)
    simp only [extendPath,projIcc_of_mem D.T_pos.le t.property] at hp
    convert hp using 1
    all_goals rfl
  have hnormal : D.normal.field t x ≠ 0 := by
    intro hz
    have hn := D.normal_lower t x
    rw [hz,norm_zero,zero_pow (by omega : 2 ≠ 0)] at hn
    exact (not_le_of_gt D.normalLower_pos) hn
  have he : gram (D.frame.field t x) b =
      (D.frame.field t x).adjoint (0-(2 : ℝ) • D.frameDerivative.field t x a) := by
    change gram (D.frame.field t x) ((-2 : ℝ) •
      gramInverse (D.frame.field t x) D.frameLower D.frameLower_pos (D.frame_lower t x)
        ((D.frame.field t x).adjoint (D.frameDerivative.field t x a))) = _
    rw [map_smul,gram_inverse_apply,map_sub,map_zero,map_smul]
    module
  have hb := physical_velocity_balance (D.frame.field t x) (D.frameDerivative.field t x)
    (D.M.field t x) (D.normal.field t x) hnormal (D.frame_tangent t x) (D.frame_range t x)
    (D.frame_strain t x) a b 0 he
  have hv : physical D s x v t = D.frame.field t x a := by
    simp only [physical,extendPath,projIcc_of_mem D.T_pos.le t.property,a]
  apply hd.congr_deriv
  rw [physicalRhs,hv]
  simp only [inner_zero_right,zero_sub,neg_div,neg_smul] at hb
  linear_combination (norm := module) hb

/-- A physical growth assertion is tested only on genuine solutions of
the literal tangent ODE, with the actual transported normal. -/
def PhysicalGrowth (S : Set Space) (g : Icc (0 : ℝ) D.T → ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ S, ∀ w : ℝ → Space,
    (∀ t : Icc (0 : ℝ) D.T, HasDerivWithinAt w (physicalRhs D t x (w t)) (Icc (0 : ℝ) D.T) t) →
    ⟪D.normal.field ⟨0,le_rfl,D.T_pos.le⟩ x,w 0⟫_ℝ = 0 →
    ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ‖w t‖ ≤ C*g t/g s*‖w s‖

/-- Coordinate norms cost precisely the inverse deformation at the final
time and deformation at the initial time.  No extremum of g is used. -/
theorem propagator_bound_of_physical (S : Set Space)
    (g : Icc (0 : ℝ) D.T → ℝ) (hg : ∀ t, 0 < g t)
    (C F I : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F) (hI : 0 ≤ I)
    (hphysical : PhysicalGrowth D S g C)
    (hframe : ∀ t x, x ∈ S → ‖D.F.field t x‖ ≤ F)
    (hinverse : ∀ t x, x ∈ S → ‖D.FInv.field t x‖ ≤ I)
    (t s : Icc (0 : ℝ) D.T) (hst : s ≤ t) (x : Space) (hx : x ∈ S) :
    ‖propagator D t s x‖ ≤ (I*C*F)*g t/g s := by
  have hr : 0 ≤ C*g t/g s := div_nonneg (mul_nonneg hC (hg t).le) (hg s).le
  apply (propagator D t s x).opNorm_le_bound
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hI hC) hF) (hg t).le) (hg s).le)
  intro v
  have hp := hphysical x hx (physical D s x v) (fun r => physical_hasDerivWithinAt D s r x v)
    (physical_tangent D s ⟨0,le_rfl,D.T_pos.le⟩ x v) t s hst
  have hf : ‖physical D s x v s‖ ≤ F*‖v‖ := by
    rw [physical_at,propagator_self]
    change ‖D.F.field s x (D.R v : Space)‖ ≤ _
    have hRv : ‖(D.R v : Space)‖ = ‖v‖ := D.R.norm_map v
    exact ((D.F.field s x).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hframe s x hx) (norm_nonneg (D.R v : Space))).trans_eq
        (congrArg (fun r => F*r) hRv))
  have hi : ‖propagator D t s x v‖ ≤ I*‖physical D s x v t‖ := by
    calc
      _ = ‖(D.R (propagator D t s x v) : Space)‖ := (D.R.norm_map _).symm
      _ = ‖D.FInv.field t x (physical D s x v t)‖ := by
        rw [physical_at]
        exact (congrArg norm (D.inverse_left t x (D.R (propagator D t s x v) : Space))).symm
      _ ≤ ‖D.FInv.field t x‖*‖physical D s x v t‖ := (D.FInv.field t x).le_opNorm _
      _ ≤ I*‖physical D s x v t‖ := mul_le_mul_of_nonneg_right (hinverse t x hx) (norm_nonneg _)
  calc
    _ ≤ I*‖physical D s x v t‖ := hi
    _ ≤ I*(C*g t/g s*‖physical D s x v s‖) := mul_le_mul_of_nonneg_left hp hI
    _ ≤ I*(C*g t/g s*(F*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hr) hI
    _ = ((I*C*F)*g t/g s)*‖v‖ := by ring

/-- For det F=1, the inverse factor is a proved cofactor bound.  Thus the
physical propagator constant C becomes the polynomial 3 F³ C in H3. -/
theorem propagator_bound_of_deformation (S : Set Space)
    (g : Icc (0 : ℝ) D.T → ℝ) (hg : ∀ t, 0 < g t)
    (C F : ℝ) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hphysical : PhysicalGrowth D S g C)
    (hdet : ∀ t x, x ∈ S → (operatorMatrix (D.F.field t x)).det = 1)
    (hframe : ∀ t x, x ∈ S → ‖D.F.field t x‖ ≤ F)
    (t s : Icc (0 : ℝ) D.T) (hst : s ≤ t) (x : Space) (hx : x ∈ S) :
    ‖propagator D t s x‖ ≤ (3*F^3*C)*g t/g s := by
  have hi (r : Icc (0 : ℝ) D.T) (y : Space) (hy : y ∈ S) : ‖D.FInv.field r y‖ ≤ 3*F^2 := by
    rw [inverse_eq_adjugate (D.F.field r y) (D.FInv.field r y) (hdet r y hy) (D.inverse_left r y)]
    exact (adjugate_norm _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hframe r y hy) 2) (by norm_num))
  have h := propagator_bound_of_physical D S g hg C F (3*F^2) hC hF (by positivity)
    hphysical hframe hi t s hst x hx
  convert h using 1
  ring

end EulerPacketSourcePropagator
end
end EulerChunkUnit

section EulerChunkUnit

/-! Polynomial source envelopes for all transverse inverse radius guards.
The input inverse bound is derived from determinant-one deformation data;
no inverse solver norm or forcing-dependent constant appears in the final
radius. -/

noncomputable section

namespace EulerPacketParentTransverseCosts

open EulerParameterWordGevrey EulerTransverseGevreyInverse
  EulerTransverseCoefficientGevrey EulerTransverseFixedSobolev
  EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev EulerFixedEvolutionSobolev
  EulerSourceCylinderForwardSobolev EulerLinearDuhamel EulerPacketParentMeanCoercivity

def curvatureAmplitude (C C₂ : ℝ) : ℝ := 27*C^2*C₂

def historyCost (q : ℕ) (T R C C₁ C₂ : ℝ) : ℝ :=
  inverseBlockCost (Fin 4) q (inverseEnvelope C C₁) R
    (formCost T C C₁ (curvatureAmplitude C C₂))
    (forcingBlockAmplitude (Fin 4) q T R C C₁ 1)

def accelerationCost (q : ℕ) (R C C₁ V : ℝ) : ℝ :=
  inverseBlockCost (Fin 4) q (gramInverseEnvelope C) R (3*C^2)
    (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 V)

def inverseRadius (R C : ℝ) : ℝ :=
  2*(1+gramInverseEnvelope C*(3*C^2+2))*(R+1)

def forwardCost (q : ℕ) (S Ti R C C₁ Cp : ℝ) : ℝ :=
  forwardSobolevCost (Fin 4) q S Cp (Ti+2)
    (EulerSourceCylinderForwardSobolev.forcingCost (Fin 4) q (inverseRadius R C) C)
    (18*inverseRadius R C*C*C₁) (4*inverseRadius R C)

def radius (q : ℕ) (T S Ti R C C₁ C₂ Cp : ℝ) : ℝ :=
  1+2*(historyCost q T R C C₁ C₂+accelerationCost q R C C₁ 1+
    accelerationCost q R C C₁ (Ti+2))*(sobolevCoefficientRadius (Fin 4) R+1)+
    sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+
    2*forwardCost q S Ti R C C₁ Cp*(sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1)

theorem inverseCost_le (T C C₁ c : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hi : c⁻¹ ≤ gramInverseEnvelope C) : inverseCost T C C₁ c ≤ inverseEnvelope C C₁ := by
  have hc0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hi0 : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  have ht0 : 0 ≤ transportCeiling T C C₁ c := by unfold transportCeiling; positivity
  have ht : transportCeiling T C C₁ c ≤ transportEnvelope C C₁ := by
    unfold transportCeiling transportEnvelope
    calc
      _ ≤ 1+((2*(gramInverseEnvelope C)^2*C^2*C₁+gramInverseEnvelope C*C₁)*1+
        gramInverseEnvelope C*C) := by gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) (by norm_num)

theorem historyCost_nonneg (q : ℕ) (T R C C₁ C₂ : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 ≤ historyCost q T R C C₁ C₂ := by
  have hf : 0 ≤ formCost T C C₁ (curvatureAmplitude C C₂) := by
    unfold formCost derivativeCost curvatureAmplitude; positivity
  have hb := forcingBlockAmplitude_nonneg (Fin 4) q T R C C₁ 1 hT hR hC hC₁ zero_le_one
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R _ hR hf
  have hs := sobolevInverseCost_nonneg (inverseEnvelope C C₁) _ (inverseEnvelope_nonneg C C₁) ha q
  unfold historyCost inverseBlockCost
  positivity

theorem accelerationCost_nonneg (q : ℕ) (R C C₁ V : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hV : 0 ≤ V) :
    0 ≤ accelerationCost q R C C₁ V := by
  have hi : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  have hb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R (3*C^2) hR (by positivity)
  have hs := sobolevInverseCost_nonneg (gramInverseEnvelope C) _ hi hb q
  have hd := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 V hR hC hC₁ zero_le_one hV
  unfold accelerationCost inverseBlockCost
  positivity

theorem inverseRadius_nonneg (R C : ℝ) (hR : 0 ≤ R) : 0 ≤ inverseRadius R C := by
  unfold inverseRadius gramInverseEnvelope
  positivity

theorem forwardCost_nonneg (q : ℕ) (S Ti R C C₁ Cp : ℝ)
    (hS : 0 ≤ S) (hTi : 0 ≤ Ti) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp) :
    0 ≤ forwardCost q S Ti R C C₁ Cp := by
  have hi := inverseRadius_nonneg R C hR
  have ha : 0 ≤ forwardSobolevAmplitude (Fin 4) q S Cp (18*inverseRadius R C*C*C₁) (4*inverseRadius R C) := by
    apply sobolevCoefficientAmplitude_nonneg _ _ _ (by positivity)
    unfold frozenAmplitude; positivity
  have hs := sobolevInverseCost_nonneg 1 _ zero_le_one ha q
  have hf : 0 ≤ EulerSourceCylinderForwardSobolev.forcingCost (Fin 4) q (inverseRadius R C) C := by
    unfold EulerSourceCylinderForwardSobolev.forcingCost
    exact mul_nonneg (by norm_num) (sobolevCoefficientAmplitude_nonneg _ _ _ (by positivity) (by positivity))
  unfold forwardCost forwardSobolevCost
  positivity

theorem historyCost_bound (q : ℕ) (T R C C₁ C₂ c : ℝ)
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc : 0 < c) (hi : c⁻¹ ≤ gramInverseEnvelope C) :
    blockCost (Fin 4) q T R C C₁ (curvatureAmplitude C C₂) c 1 ≤ historyCost q T R C C₁ C₂ := by
  have hI : 0 ≤ inverseCost T C C₁ c := by unfold inverseCost; positivity
  have hf : 0 ≤ formCost T C C₁ (curvatureAmplitude C C₂) := by
    unfold formCost derivativeCost curvatureAmplitude; positivity
  exact inverseBlockCost_mono q hI hR hf
    (forcingBlockAmplitude_nonneg (Fin 4) q T R C C₁ 1 hT hR hC hC₁ zero_le_one)
    (inverseCost_le T C C₁ c hT hT1 hC hC₁ hc hi) le_rfl le_rfl

theorem accelerationCost_bound (q : ℕ) (R C C₁ c V W : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hc : 0 < c)
    (hi : c⁻¹ ≤ gramInverseEnvelope C) (hV : 0 ≤ V) (hVW : V ≤ W) :
    gramBlockCost (Fin 4) q c R C (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 V) ≤
      accelerationCost q R C C₁ W := by
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C hR hC
  have hb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C₁ hR hC₁
  have hd := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 V hR hC hC₁ zero_le_one hV
  apply inverseBlockCost_mono q (inv_nonneg.mpr hc.le) hR (by positivity) hd hi le_rfl
  unfold accelerationBlockAmplitude
  gcongr

theorem inverseRadius_bound (R C c : ℝ) (hR : 0 ≤ R)
    (hi : c⁻¹ ≤ gramInverseEnvelope C) :
    2*EulerTimeLpGramGevrey.gramCost c C 1*(R+1) ≤ inverseRadius R C := by
  have hi0 : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  unfold EulerTimeLpGramGevrey.gramCost inverseRadius
  rw [show 3*C^2+(1 : ℝ)+1=3*C^2+2 by ring]
  gcongr

theorem traceCost_le (T Ti : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hi : T⁻¹ ≤ Ti) :
    traceCost T ≤ Ti+2 := by
  have hTi : 0 ≤ Ti := (inv_nonneg.mpr hT.le).trans hi
  have hs : Real.sqrt T ≤ 1 := by nlinarith [Real.sqrt_nonneg T,Real.sq_sqrt hT.le]
  have hm := mul_le_mul hi hs (Real.sqrt_nonneg T) hTi
  unfold traceCost
  nlinarith

theorem forwardCost_bound (q : ℕ) (S Ti R C C₁ Cp V : ℝ)
    (hS : 0 ≤ S) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp)
    (hV : V ≤ Ti+2) :
    forwardSobolevCost (Fin 4) q S Cp V
      (EulerSourceCylinderForwardSobolev.forcingCost (Fin 4) q (inverseRadius R C) C)
      (18*inverseRadius R C*C*C₁) (4*inverseRadius R C) ≤ forwardCost q S Ti R C C₁ Cp := by
  have hi := inverseRadius_nonneg R C hR
  have ha : 0 ≤ forwardSobolevAmplitude (Fin 4) q S Cp (18*inverseRadius R C*C*C₁) (4*inverseRadius R C) := by
    apply sobolevCoefficientAmplitude_nonneg _ _ _ (by positivity)
    unfold frozenAmplitude; positivity
  have hs := sobolevInverseCost_nonneg 1 _ zero_le_one ha q
  unfold forwardCost forwardSobolevCost
  gcongr

theorem radius_guards (q : ℕ) (T S Ti R C C₁ C₂ Cp : ℝ)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (hTi : 0 ≤ Ti) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCp : 0 ≤ Cp) :
    2*historyCost q T R C C₁ C₂*(sobolevCoefficientRadius (Fin 4) R+1) ≤ radius q T S Ti R C C₁ C₂ Cp ∧
    2*accelerationCost q R C C₁ 1*(sobolevCoefficientRadius (Fin 4) R+1) ≤ radius q T S Ti R C C₁ C₂ Cp ∧
    2*accelerationCost q R C C₁ (Ti+2)*(sobolevCoefficientRadius (Fin 4) R+1) ≤ radius q T S Ti R C C₁ C₂ Cp ∧
    sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C) ≤ radius q T S Ti R C C₁ C₂ Cp ∧
    2*forwardCost q S Ti R C C₁ Cp*(sobolevCoefficientRadius (Fin 4) (4*inverseRadius R C)+1) ≤ radius q T S Ti R C C₁ C₂ Cp := by
  have hw := historyCost_nonneg q T R C C₁ C₂ hT hR hC hC₁ hC₂
  have hg := accelerationCost_nonneg q R C C₁ 1 hR hC hC₁ zero_le_one
  have hc := accelerationCost_nonneg q R C C₁ (Ti+2) hR hC hC₁ (by positivity)
  have hf := forwardCost_nonneg q S Ti R C C₁ Cp hS hTi hR hC hC₁ hCp
  have hr := sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR
  have hi := sobolevCoefficientRadius_nonneg (ι := Fin 4) (4*inverseRadius R C)
    (mul_nonneg (by norm_num) (inverseRadius_nonneg R C hR))
  have hwr := mul_nonneg hw (add_nonneg hr zero_le_one)
  have hgr := mul_nonneg hg (add_nonneg hr zero_le_one)
  have hcr := mul_nonneg hc (add_nonneg hr zero_le_one)
  have hfr := mul_nonneg hf (add_nonneg hi zero_le_one)
  unfold radius
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

end EulerPacketParentTransverseCosts
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Source-only budgets for the genuine forward transverse problem starting at
time zero.  The same fixed radius controls unit forcing and unit initial
coordinates; there is no history interval or terminal variational problem.
-/

noncomputable section

namespace EulerTransversePacketForward

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerGevrey EulerParameterWordGevrey
  EulerSourceCylinderForward EulerSourceCylinderForwardSobolev EulerSourceForwardCoefficient
  EulerLinearFundamentalExistence EulerSourceCylinderTimeBounds EulerLinearDuhamel
  EulerTimeLpGramGevrey EulerLpCylinderTranslation EulerLpCylinderPaths EulerContinuousTimeWeight
  EulerPacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance

structure Budget (D : Data U) (ι : Type*) [Fintype ι] (q : ℕ) where
  g : C(Icc (0 : ℝ) D.T,ℝ)
  positive : ∀ t, 0 < g t
  initial_one : g ⟨0,le_rfl,D.T_pos.le⟩ = 1
  neighborhood : Set Space
  neighborhood_measurable : MeasurableSet neighborhood
  neighborhood_open : IsOpen neighborhood
  support_subset : D.support ⊆ neighborhood
  neighborhood_halfball : ∀ x ∈ neighborhood, ‖x‖ ≤ (1/2 : ℝ)
  Rc : ℝ
  C₀ : ℝ
  C₁ : ℝ
  C : ℝ
  Ri : ℝ
  R : ℝ
  Rc_nonneg : 0 ≤ Rc
  C₀_nonneg : 0 ≤ C₀
  C₁_nonneg : 0 ≤ C₁
  C_nonneg : 0 ≤ C
  frame_bound : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → Space →L[ℝ] Space) x‖ ≤
    C₀*majorant Rc 0 n
  frameDerivative_bound : ∀ n t x,
    ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → Space →L[ℝ] Space) x‖ ≤ C₁*majorant Rc 0 n
  forward_inverse : 2*gramCost D.frameLower C₀ 1*(Rc+1) ≤ Ri
  radius_one : 1 ≤ R
  frame_radius : sobolevCoefficientRadius ι Rc ≤ R
  forcing_radius : sobolevCoefficientRadius ι (4*Ri) ≤ R
  forward_radius :
    2*forwardSobolevCost ι q D.T C 1 (forcingCost ι q Ri C₀*1)
      (18*Ri*C₀*C₁) (4*Ri)*(sobolevCoefficientRadius ι (4*Ri)+1) ≤ R
  propagator : ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
    ‖((fundamentalPath D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)).forward t x).comp
      ((fundamentalPath D.T D.T_pos.le
        (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)).backward s x)‖ ≤
      C*g t/g s

namespace Budget

variable {D : Data U} {ι : Type*} [Fintype ι] {q : ℕ} (L : Budget D ι q)

def velocityCost : ℝ := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀
def derivativeCost : ℝ := physicalCost ι q L.Ri L.C₀ L.C₁ 1 1
def commonCost : ℝ := L.velocityCost+L.derivativeCost

def enlargeRadius (R' : ℝ) (hR : L.R ≤ R') : Budget D ι q :=
  { L with
    R := R'
    radius_one := L.radius_one.trans hR
    frame_radius := L.frame_radius.trans hR
    forcing_radius := L.forcing_radius.trans hR
    forward_radius := L.forward_radius.trans hR }

theorem velocityCost_nonneg : 0 ≤ L.velocityCost :=
  mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg)

theorem derivativeCost_nonneg : 0 ≤ L.derivativeCost := by
  have hi := (EulerTransverseForwardCoefficientGevrey.inverseRadius_bounds
    D.frameLower L.C₀ L.Rc L.Ri D.frameLower_pos L.Rc_nonneg L.forward_inverse).1
  have h0 := L.C₀_nonneg
  have h1 := L.C₁_nonneg
  have hb0 := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) L.C₀ (by positivity) h0
  have hb1 := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) L.C₁ (by positivity) h1
  have hbb := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)
    (by positivity) (by positivity)
  have hbf := sobolevCoefficientAmplitude_nonneg (ι := ι) q (4*L.Ri) (3*L.Ri*L.C₀)
    (by positivity) (by positivity)
  unfold derivativeCost physicalCost coordinateCost
  positivity

theorem commonCost_nonneg : 0 ≤ L.commonCost := add_nonneg L.velocityCost_nonneg L.derivativeCost_nonneg
theorem velocityCost_le_common : L.velocityCost ≤ L.commonCost := le_add_of_nonneg_right L.derivativeCost_nonneg
theorem derivativeCost_le_common : L.derivativeCost ≤ L.commonCost := le_add_of_nonneg_left L.velocityCost_nonneg

variable {P : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (d : ℕ)
  (hforce : ∀ n, block directions q (fun a => pathTranslate P a
    (normalize L.g L.positive (includePath P D.support D.support_measurable G.path))) n 0 ≤ majorant L.R d n)
  (hinitial : ∀ n, block directions q (fun a => translate P a (I.value : CylinderL2 P U)) n 0 ≤ majorant L.R d n)

include hdir hforce hinitial

theorem velocity_unit_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (G.fullVelocityPath I))) n 0 ≤ L.velocityCost*majorant L.R (d+1) n :=
  G.source_velocity_normalized_bound I L.g L.positive directions hdir q
    L.neighborhood L.neighborhood_measurable L.neighborhood_open L.support_subset L.neighborhood_halfball
    L.initial_one L.C 1 1 L.Rc L.C₀ L.C₁ L.Ri L.R L.C_nonneg zero_le_one zero_le_one
    L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.forward_inverse L.frame_bound L.frameDerivative_bound
    L.forcing_radius L.forward_radius L.propagator d
    (fun j => by simpa only [one_mul] using hforce j)
    (fun j => by simpa only [one_mul] using hinitial j) L.frame_radius n

theorem derivative_unit_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (G.fullDerivativePath I))) n 0 ≤ L.derivativeCost*majorant L.R (d+1) n :=
  G.source_derivative_normalized_bound I L.g L.positive directions hdir q
    L.neighborhood L.neighborhood_measurable L.neighborhood_open L.support_subset L.neighborhood_halfball
    L.initial_one L.C 1 1 L.Rc L.C₀ L.C₁ L.Ri L.R L.C_nonneg zero_le_one zero_le_one
    L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.forward_inverse L.frame_bound L.frameDerivative_bound
    L.forcing_radius L.forward_radius L.propagator d
    (fun j => by simpa only [one_mul] using hforce j)
    (fun j => by simpa only [one_mul] using hinitial j) L.radius_one n

end Budget
end EulerTransversePacketForward
end
end EulerChunkUnit


