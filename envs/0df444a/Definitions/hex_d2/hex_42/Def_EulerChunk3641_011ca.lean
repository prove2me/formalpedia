-- Prove2me | Definitions.hex_d2.hex_42.Def_EulerChunk3641_011ca
-- name    : EulerChunk3641_011ca
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:45:26.92314+00:00
-- url     : https://prove2.me/theorems/d242ff6b-dcdd-53d9-889a-deb7b2de432b
-- title:
--   Euler chunk 011ca
-- statement:
--   Euler comparator chamber chunk 011ca, following staged handoff under handoffs/euler/011ca (POST-SEQUENCE row 15, seq after 011bb). Formalization note: staged narrowed handoff, sandbox lake build OK wall 49.8s; imports narrowed 56->19 with predecessor Def_EulerChunk3641_011bb at line 1.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/euler/011ca/chunk_011ca.lean (gate run125).

import Definitions.hex_0d.hex_68.Def_EulerChunk3641_011bb
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section EulerChunkUnit

/-! An isometric embedding of ordinary R³ L² into the angle-independent part of the unit cylinder. -/

noncomputable section

namespace EulerMeanOrdinaryLift

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerLiftedGradientSpace
  EulerMetricTransport
open scoped ContDiff

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private local instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  constructor
  simp only [AddCircle.measure_univ, ENNReal.ofReal_one]

theorem ordinaryProjection_measurePreserving :
    MeasurePreserving (Prod.fst : LiftDomain 1 → Space) (liftMeasure 1) volume :=
  measurePreserving_fst

/-- The added angle has mass one, so this is a genuine L² isometry. -/
def ordinaryLift : EulerMeanSolenoidal.L2 →ₗᵢ[ℝ] LiftL2 1 :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst ordinaryProjection_measurePreserving

theorem ordinaryLift_ae (u : EulerMeanSolenoidal.L2) :
    ordinaryLift u =ᵐ[liftMeasure 1] fun x : LiftDomain 1 => u x.1 :=
  Lp.coeFn_compMeasurePreserving u ordinaryProjection_measurePreserving

/-- Every cylinder translation acts through its actual spatial component on this embedding. -/
theorem ordinaryLift_translation (a : LiftDomain 1) (u : EulerMeanSolenoidal.L2) :
    EulerLiftedGradientSpace.translation 1 a (ordinaryLift u) =
      ordinaryLift (EulerMeanSolenoidal.translation a.1 u) := by
  apply Lp.ext
  filter_upwards [EulerLiftedGradientSpace.translation_ae 1 a (ordinaryLift u),
    (measurePreserving_translation 1 a).quasiMeasurePreserving.ae (ordinaryLift_ae u),
    ordinaryLift_ae (EulerMeanSolenoidal.translation a.1 u),
    ordinaryProjection_measurePreserving.quasiMeasurePreserving.ae
      (EulerMeanSolenoidal.translation_ae a.1 u)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- A smooth cylinder field restricts to a smooth ordinary field at every fixed angle. -/
theorem smooth_angle_slice (g : LiftDomain 1 → Space)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift 1 g x)) (θ : AddCircle (1 : ℝ)) :
    ContDiff ℝ ∞ (fun x : Space => g (x, θ)) := by
  have hi : ContDiff ℝ ∞ (fun x : Space => (x, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  simpa [Function.comp_def, localFieldLift] using (hg (0, θ)).comp hi

/-- Fubini selects a genuine spatial representative from a smooth representative of the lift. -/
theorem exists_smooth_of_lift (u : EulerMeanSolenoidal.L2) (g : LiftDomain 1 → Space)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift 1 g x))
    (hrep : (ordinaryLift u : LiftDomain 1 → Space) =ᵐ[liftMeasure 1] g) :
    ∃ f : Space → Space, ContDiff ℝ ∞ f ∧ (u : Space → Space) =ᵐ[volume] f := by
  have heq : (fun x : LiftDomain 1 => u x.1) =ᵐ[liftMeasure 1] g :=
    (ordinaryLift_ae u).symm.trans hrep
  have hswap : ∀ᵐ z : AddCircle (1 : ℝ) × Space
      ∂(volume : Measure (AddCircle (1 : ℝ))).prod (volume : Measure Space),
      u z.2 = g (z.2, z.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae heq
  have hsections : ∀ᵐ θ : AddCircle (1 : ℝ) ∂volume,
      (u : Space → Space) =ᵐ[volume] fun x => g (x, θ) :=
    Measure.ae_ae_of_ae_prod hswap
  obtain ⟨θ, hθ⟩ := hsections.exists
  exact ⟨fun x => g (x, θ), smooth_angle_slice g hg θ, hθ⟩

end EulerMeanOrdinaryLift
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine smooth ordinary-space representatives reconstructed from smooth L² translation orbits. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanOrdinaryLift
  EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerPressureSpatialRegularity
open scoped ContDiff

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Smoothness is required only of the actual ordinary L² translation orbit. -/
abbrev SmoothOrbit (u : EulerMeanSolenoidal.L2) : Prop :=
  ContDiff ℝ ∞ (fun a : Space => EulerMeanSolenoidal.translation a u)

def orbitDerivative (u : EulerMeanSolenoidal.L2) (v : Space) : EulerMeanSolenoidal.L2 :=
  fderiv ℝ (fun a : Space => EulerMeanSolenoidal.translation a u) 0 v

/-- An orbit derivative is itself an actual translated field, at every base point. -/
theorem orbitDerivative_translation (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (v a : Space) :
    EulerMeanSolenoidal.translation a (orbitDerivative u v) =
      fderiv ℝ (fun b : Space => EulerMeanSolenoidal.translation b u) a v := by
  have H := EulerIsometricAction.hasFDerivAt_all EulerMeanSolenoidal.translation
    EulerMeanSolenoidal.translation_add u
    (fderiv ℝ (fun b : Space => EulerMeanSolenoidal.translation b u) 0)
    ((hu.differentiable (by simp) (0 : Space)).hasFDerivAt) a
  exact (congrArg (fun D : Space →L[ℝ] EulerMeanSolenoidal.L2 => D v) H.fderiv).symm

theorem orbitDerivative_smooth (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v : Space) :
    SmoothOrbit (orbitDerivative u v) := by
  have heq : (fun a : Space => EulerMeanSolenoidal.translation a (orbitDerivative u v)) =
      fun a : Space => fderiv ℝ (fun b : Space => EulerMeanSolenoidal.translation b u) a v :=
    funext fun a => orbitDerivative_translation u hu v a
  change ContDiff ℝ ∞ _
  rw [heq]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem orbitDerivative_hasDerivAt (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v : Space) :
    HasDerivAt (fun t : ℝ => EulerMeanSolenoidal.translation (t • v) u) (orbitDerivative u v) 0 := by
  have H := (hu.differentiable (by simp) (0 : Space)).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  simpa only [Function.comp_def, orbitDerivative] using H.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)

/-- The cylinder jet uses the actual spatial derivative, with zero angular derivative automatically. -/
theorem ordinaryLift_hasDerivAt (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (a : LiftTangent) :
    HasDerivAt
      (fun t : ℝ => EulerLiftedGradientSpace.translation 1 (translationPath 1 a t) (ordinaryLift u))
      (ordinaryLift (orbitDerivative u a.1)) 0 := by
  have H := ordinaryLift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (orbitDerivative_hasDerivAt u hu a.1)
  have heq :
      (fun t : ℝ => EulerLiftedGradientSpace.translation 1 (translationPath 1 a t) (ordinaryLift u)) =
      fun t : ℝ => ordinaryLift (EulerMeanSolenoidal.translation (t • a.1) u) := by
    funext t
    exact ordinaryLift_translation (translationPath 1 a t) u
  rw [heq]
  exact H

/-- Every finite cylinder derivative tree is constructed from genuine ordinary L² derivatives. -/
def ordinarySpatialJet (s : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    SpatialJet 1 standardDirection s (ordinaryLift u) :=
  match s with
  | 0 => .zero (ordinaryLift u)
  | n+1 => .succ
      (fun i => ordinaryLift (orbitDerivative u (standardDirection i).1))
      (fun i => ordinarySpatialJet n (orbitDerivative u (standardDirection i).1)
        (orbitDerivative_smooth u hu (standardDirection i).1))
      (fun i => ordinaryLift_hasDerivAt u hu (standardDirection i))

/-- A smooth genuine L² translation orbit has a genuine C∞ representative on ordinary R³. -/
theorem exists_smooth_representative (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    ∃ f : Space → Space, ContDiff ℝ ∞ f ∧ (u : Space → Space) =ᵐ[volume] f := by
  obtain ⟨g, hg, hrep⟩ := EulerSmoothPressureRepresentative.exists_smooth_representative
    1 (ordinaryLift u) (fun s => ordinarySpatialJet s u hu)
  exact exists_smooth_of_lift u g hg hrep

/-- The reconstructed representative is independent of all choices, by continuous uniqueness. -/
def representative (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) : Space → Space :=
  Classical.choose (exists_smooth_representative u hu)

theorem representative_smooth (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    ContDiff ℝ ∞ (representative u hu) :=
  (Classical.choose_spec (exists_smooth_representative u hu)).1

theorem representative_ae (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    (u : Space → Space) =ᵐ[volume] representative u hu :=
  (Classical.choose_spec (exists_smooth_representative u hu)).2

theorem representative_unique (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : Continuous f) (hrep : (u : Space → Space) =ᵐ[volume] f) :
    representative u hu = f :=
  Measure.eq_of_ae_eq ((representative_ae u hu).symm.trans hrep)
    (representative_smooth u hu).continuous hf

end EulerMeanSmoothRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine Sobolev arrays and bounded spatial evaluation for ordinary L² translation orbits. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanOrdinaryLift
  EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerPressureSpatialRegularity EulerCylinderSobolevSpace EulerSobolevPointEvaluation

open scoped ContDiff

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def coordinateTuple {n : ℕ} (w : Fin n → Fin 4) : Fin n → Space :=
  fun i => (standardDirection (w i)).1

theorem coordinateTuple_norm_le {n : ℕ} (w : Fin n → Fin 4) : ‖coordinateTuple w‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have hdir (i : Fin 4) : ‖(standardDirection i).1‖ ≤ 1 := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [standardDirection_zero, norm_zero, zero_le_one]
    · simp only [standardDirection_succ, PiLp.norm_single, norm_one, le_refl]
  exact hdir (w j)

/-- Iterating an actual strong orbit derivative is the same as evaluating the next full tensor. -/
theorem iteratedFDeriv_orbitDerivative (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (v : Space) (n : ℕ) (a : Space) (m : Fin n → Space) :
    iteratedFDeriv ℝ n (fun b : Space => EulerMeanSolenoidal.translation b (orbitDerivative u v)) a m =
      iteratedFDeriv ℝ (n+1) (fun b : Space => EulerMeanSolenoidal.translation b u) a (Fin.snoc m v) := by
  let F : Space → EulerMeanSolenoidal.L2 := fun b => EulerMeanSolenoidal.translation b u
  have H := (ContinuousLinearMap.apply ℝ EulerMeanSolenoidal.L2 v).iteratedFDeriv_comp_left
    (hu.fderiv_right (m := ∞) (by simp)).contDiffAt (x := a) (i := n) ENat.LEInfty.out
  have He := congrArg (fun G => G m) H
  change iteratedFDeriv ℝ n (fun b => fderiv ℝ F b v) a m =
    iteratedFDeriv ℝ n (fderiv ℝ F) a m v at He
  have heq : (fun b : Space => EulerMeanSolenoidal.translation b (orbitDerivative u v)) =
      fun b : Space => fderiv ℝ F b v :=
    funext fun b => orbitDerivative_translation u hu v b
  rw [heq, He, iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

/-- The coordinates of the constructed jet are actual ordinary-space derivative tensors. -/
theorem ordinarySpatialJet_word (n q : ℕ) (hn : n ≤ q) (u : EulerMeanSolenoidal.L2)
    (hu : SmoothOrbit u) (w : Fin n → Fin 4) :
    (ordinarySpatialJet q u hu).word w = ordinaryLift
      (iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a u) 0 (coordinateTuple w)) := by
  induction n generalizing q u with
  | zero =>
    simp only [SpatialJet.word_zero, iteratedFDeriv_zero_apply,
      EulerMeanSolenoidal.translation_zero]
  | succ n ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [ordinarySpatialJet, SpatialJet.word_succ]
      rw [ih q (by omega) (orbitDerivative u (standardDirection (w (Fin.last n))).1)
        (orbitDerivative_smooth u hu (standardDirection (w (Fin.last n))).1) (Fin.init w)]
      rw [iteratedFDeriv_orbitDerivative u hu]
      congr 2
      change Fin.snoc (Fin.init (coordinateTuple w)) ((coordinateTuple w) (Fin.last n)) = coordinateTuple w
      exact Fin.snoc_init_self _

/-- A concrete element of the previously constructed complete cylinder Sobolev space. -/
def ordinarySobolev (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) : SobolevSpace 1 q :=
  ofJet 1 (ordinarySpatialJet q u hu)

@[simp] theorem ordinarySobolev_value (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    value 1 (ordinarySobolev q u hu) = ordinaryLift u := value_ofJet 1 _

theorem ordinarySobolev_coordinate (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (w : SobolevWord q) :
    (ordinarySobolev q u hu).val w = ordinaryLift
      (iteratedFDeriv ℝ w.1.val (fun a : Space => EulerMeanSolenoidal.translation a u) 0
        (coordinateTuple w.2)) :=
  ordinarySpatialJet_word w.1.val q (Nat.le_of_lt_succ w.1.isLt) u hu w.2

/-- The finite Sobolev array is bounded directly by actual L² orbit-derivative norms. -/
theorem ordinarySobolev_norm_le (q : ℕ) (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    ‖ordinarySobolev q u hu‖ ≤ ∑ n ∈ Finset.range (q+1),
      ‖iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a u) 0‖ := by
  change ‖(ordinarySobolev q u hu).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
  intro w
  rw [ordinarySobolev_coordinate, LinearIsometry.norm_map]
  have Heval := (iteratedFDeriv ℝ w.1.val
    (fun a : Space => EulerMeanSolenoidal.translation a u) 0).unit_le_opNorm (coordinateTuple_norm_le w.2)
  apply Heval.trans
  exact Finset.single_le_sum
    (f := fun n => ‖iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a u) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr w.1.isLt)

/-- Continuity of finitely many actual derivative tensors gives continuity in genuine Sobolev norm. -/
theorem ordinarySobolev_continuous {T : Type*} [TopologicalSpace T]
    (q : ℕ) (u : T → EulerMeanSolenoidal.L2) (hu : ∀ t, SmoothOrbit (u t))
    (hjet : ∀ n ≤ q, Continuous
      (fun t => iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (u t)) 0)) :
    Continuous (fun t => ordinarySobolev q (u t) (hu t)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  have heq : (fun t => (ordinarySobolev q (u t) (hu t)).val w) =
      fun t => ordinaryLift
        (iteratedFDeriv ℝ w.1.val (fun a : Space => EulerMeanSolenoidal.translation a (u t)) 0
          (coordinateTuple w.2)) := funext fun t => ordinarySobolev_coordinate q (u t) (hu t) w
  change Continuous (fun t => (ordinarySobolev q (u t) (hu t)).val w)
  rw [heq]
  exact ordinaryLift.continuous.comp
    ((continuous_eval_const (coordinateTuple w.2)).comp
      (hjet w.1.val (Nat.le_of_lt_succ w.1.isLt)))

end EulerMeanSmoothRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Bounded point evaluation and joint continuity of reconstructed ordinary-space fields. -/

noncomputable section

namespace EulerMeanSmoothRepresentative

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanOrdinaryLift
  EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevPointEvaluation
open scoped ContDiff

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem ordinaryLift_representative_ae (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    (ordinaryLift u : LiftDomain 1 → Space) =ᵐ[liftMeasure 1]
      fun x => representative u hu x.1 :=
  (ordinaryLift_ae u).trans
    (ordinaryProjection_measurePreserving.quasiMeasurePreserving.ae (representative_ae u hu))

/-- The previously constructed bounded Sobolev evaluation is the actual ordinary representative. -/
theorem pointEvaluation_ordinary (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (x : Space) :
    pointEvaluation 1 (x, 0) (ordinarySobolev 3 u hu) = representative u hu x := by
  apply pointEvaluation_eq 1 (x, 0) (ordinarySobolev 3 u hu)
    (fun p : LiftDomain 1 => representative u hu p.1)
    ((representative_smooth u hu).continuous.comp continuous_fst)
  rw [ordinarySobolev_value]
  exact ordinaryLift_representative_ae u hu

/-- Point values are controlled by finitely many actual L² derivatives, uniformly in the spatial point. -/
theorem representative_bound (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (x : Space) :
    ‖representative u hu x‖ ≤ sobolevEmbeddingConstant 1 3 *
      ∑ n ∈ Finset.range 4,
        ‖iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a u) 0‖ := by
  have H := EulerSobolevPointEvaluation.representative_bound 1 (ordinarySobolev 3 u hu) (x, 0)
  change ‖pointEvaluation 1 (x, 0) (ordinarySobolev 3 u hu)‖ ≤
    sobolevEmbeddingConstant 1 3 * ‖ordinarySobolev 3 u hu‖ at H
  rw [pointEvaluation_ordinary] at H
  exact H.trans (mul_le_mul_of_nonneg_left (ordinarySobolev_norm_le 3 u hu)
    (sobolevEmbeddingConstant_nonneg 1 3))

/-- A family with continuous genuine L² derivatives through order three has jointly continuous values. -/
theorem representative_joint_continuous {T : Type*} [TopologicalSpace T]
    (u : T → EulerMeanSolenoidal.L2) (hu : ∀ t, SmoothOrbit (u t))
    (hjet : ∀ n ≤ 3, Continuous
      (fun t => iteratedFDeriv ℝ n (fun a : Space => EulerMeanSolenoidal.translation a (u t)) 0)) :
    Continuous (fun p : T × Space => representative (u p.1) (hu p.1) p.2) := by
  have hc := ordinarySobolev_continuous 3 u hu hjet
  have hp : Continuous (fun p : T × Space =>
      (ordinarySobolev 3 (u p.1) (hu p.1), (p.2, (0 : AddCircle (1 : ℝ))))) :=
    (hc.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
  have H := (EulerSobolevJointEvaluation.pointEvaluation_joint_continuous 1).comp hp
  simpa only [Function.comp_def, pointEvaluation_ordinary] using H

end EulerMeanSmoothRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong ordinary L² spatial derivatives are the classical derivatives of the reconstructed field. -/

noncomputable section


namespace EulerMeanSmoothRepresentative

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerVectorCalculus
  EulerMeanGradientTest
open scoped ContDiff

theorem representative_pointwise_translation_hasDerivAt (u : EulerMeanSolenoidal.L2)
    (hu : SmoothOrbit u) (v x : Space) :
    HasDerivAt (fun t : ℝ => representative u hu (x+t•v))
      (fderiv ℝ (representative u hu) x v) 0 := by
  have H := ((representative_smooth u hu).differentiable (by simp) x).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => x+t•v) v 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  simpa only [Function.comp_def] using H.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)

/-- No prior L² integrability of the classical derivative is assumed. -/
theorem orbitDerivative_ae_fderiv (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v : Space) :
    (orbitDerivative u v : Space → Space) =ᵐ[volume]
      fun x => fderiv ℝ (representative u hu) x v := by
  apply EulerStrongSmoothJet.lp_derivative_ae volume
    (fun t => EulerMeanSolenoidal.translation (t•v) u) (orbitDerivative u v)
    (fun t x => representative u hu (x+t•v))
    (fun x => fderiv ℝ (representative u hu) x v)
    _ (orbitDerivative_hasDerivAt u hu v) (representative_pointwise_translation_hasDerivAt u hu v)
  intro t
  filter_upwards [EulerMeanSolenoidal.translation_ae (t•v) u,
    (measurePreserving_add_right (volume : Measure Space) (t•v)).quasiMeasurePreserving.ae
      (representative_ae u hu)] with x h₁ h₂
  exact h₁.trans h₂

/-- The classical directional derivative is exactly the reconstructed strong derivative. -/
theorem fderiv_representative_apply (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v x : Space) :
    fderiv ℝ (representative u hu) x v =
      representative (orbitDerivative u v) (orbitDerivative_smooth u hu v) x := by
  have H := representative_unique (orbitDerivative u v) (orbitDerivative_smooth u hu v)
    (fun y => fderiv ℝ (representative u hu) y v)
    (((representative_smooth u hu).fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
    (orbitDerivative_ae_fderiv u hu v)
  exact (congrFun H x).symm

theorem representative_directional_memLp (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (v : Space) :
    MemLp (fun x => fderiv ℝ (representative u hu) x v) 2 (volume : Measure Space) :=
  (Lp.memLp (orbitDerivative u v)).ae_eq (orbitDerivative_ae_fderiv u hu v)

/-- The full classical first derivative is genuinely square-integrable. -/
theorem representative_fderiv_memLp (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    MemLp (fderiv ℝ (representative u hu)) 2 (volume : Measure Space) := by
  let f (i : Fin 3) (x : Space) := ‖fderiv ℝ (representative u hu) x (EuclideanSpace.single i 1)‖
  have hf (i : Fin 3) : MemLp (f i) 2 (volume : Measure Space) :=
    (representative_directional_memLp u hu (EuclideanSpace.single i 1)).norm
  have hs : MemLp (∑ i : Fin 3, f i) 2 (volume : Measure Space) :=
    memLp_finsetSum' Finset.univ (fun i _ => hf i)
  apply hs.mono'
    ((representative_smooth u hu).fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  simpa only [Finset.sum_apply, f] using opNorm_le_sum_columns (fderiv ℝ (representative u hu) x)

end EulerMeanSmoothRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Quantitative pointwise bounds for genuine time-H¹ representatives

Absolute continuity and the actual Bochner L² derivative give exact integral
increments, square-root continuity, and initial/terminal trace bounds.
-/

noncomputable section

namespace EulerTimeH1PointwiseBounds

open MeasureTheory Set EulerTimeLp EulerTerminalTimePrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T) (g : TimeLp T E) (η : ℝ → E)
  (hη : AbsolutelyContinuousOnInterval η 0 T)
  (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (g t) t)

include hT hη hder in
/-- The terminal primitive plus the actual terminal value reconstructs any H¹ representative. -/
theorem eq_primitive_add_terminal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    η t = realPrimitive T g t + η T := by
  have hsub : AbsolutelyContinuousOnInterval (fun r => η r-η T) 0 T :=
    hη.sub ((LipschitzWith.const (η T)).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hdsub : ∀ᵐ r ∂timeMeasure T, HasDerivAt (fun s => η s-η T) (g r) r := by
    filter_upwards [hder] with r hr
    exact hr.sub_const (η T)
  have h := eq_realPrimitive_of_ac_hasDerivAt_ae T hT g (fun r => η r-η T)
    hsub hdsub (sub_self _) t ht
  exact sub_eq_iff_eq_add.mp h

include hT hη hder in
/-- The increment is the actual integral of the L² derivative's zero extension. -/
theorem increment_eq_integral (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    η t-η s = ∫ r in s..t, zeroExtension T g r := by
  calc
    η t-η s = (realPrimitive T g t+η T)-(realPrimitive T g s+η T) :=
      congrArg₂ (fun x y : E => x-y)
        (eq_primitive_add_terminal T hT g η hη hder t ht)
        (eq_primitive_add_terminal T hT g η hη hder s hs)
    _ = realPrimitive T g t-realPrimitive T g s := by abel
    _ = ∫ r in s..t, zeroExtension T g r := realPrimitive_increment T g s t

include hT hη hder in
/-- The exact square-root modulus follows from Bochner Cauchy--Schwarz. -/
theorem increment_norm_sq_le (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
    (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖η t-η s‖^2 ≤ (t-s)*‖g‖^2 := by
  have hlocal := norm_integral_sq_le_length_mul (zeroExtension T g) hst
    (zeroExtension_integrable T g).intervalIntegrable
    (zeroExtension_norm_sq_integrable T g).intervalIntegrable
  have hmono : (∫ r in s..t, ‖zeroExtension T g r‖^2) ≤ ‖g‖^2 := by
    rw [intervalIntegral.integral_of_le hst]
    exact (setIntegral_le_integral (zeroExtension_norm_sq_integrable T g)
      (Filter.Eventually.of_forall (fun r => sq_nonneg ‖zeroExtension T g r‖))).trans_eq
      (zeroExtension_norm_sq_integral T g)
  calc
    ‖η t-η s‖^2 = ‖∫ r in s..t, zeroExtension T g r‖^2 :=
      congrArg (fun x : E => ‖x‖^2) (increment_eq_integral T hT g η hη hder s t hs ht)
    _ ≤ (t-s)*(∫ r in s..t, ‖zeroExtension T g r‖^2) := hlocal
    _ ≤ (t-s)*‖g‖^2 := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hst)

include hT hη hder in
/-- A genuine H¹ path has the quantitative square-root continuity bound. -/
theorem increment_norm_le (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
    (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖η t-η s‖ ≤ Real.sqrt (t-s)*‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hst)]
  exact increment_norm_sq_le T hT g η hη hder s t hs ht hst

include hT hη hder in
/-- The actual initial trace and L² derivative control the whole time path. -/
theorem norm_le_initial_add (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖η t‖ ≤ ‖η 0‖+Real.sqrt t*‖g‖ := by
  have hi := increment_norm_le T hT g η hη hder 0 t ⟨le_rfl, hT⟩ ht ht.1
  simp only [sub_zero] at hi
  calc
    ‖η t‖ = ‖(η t-η 0)+η 0‖ := congrArg norm (sub_add_cancel (η t) (η 0)).symm
    _ ≤ ‖η t-η 0‖+‖η 0‖ := norm_add_le _ _
    _ ≤ Real.sqrt t*‖g‖+‖η 0‖ := add_le_add hi le_rfl
    _ = ‖η 0‖+Real.sqrt t*‖g‖ := add_comm _ _

include hT hη hder in
/-- The uniform-in-time version needed by fixed-index inverse estimates. -/
theorem norm_le_initial_add_uniform (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖η t‖ ≤ ‖η 0‖+Real.sqrt T*‖g‖ :=
  (norm_le_initial_add T hT g η hη hder t ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg g)))

include hT hη hder in
/-- The actual terminal trace has the corresponding backward-in-time bound. -/
theorem norm_le_terminal_add (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖η t‖ ≤ ‖η T‖+Real.sqrt (T-t)*‖g‖ := by
  have he := eq_primitive_add_terminal T hT g η hη hder t ht
  calc
    ‖η t‖ = ‖realPrimitive T g t+η T‖ := congrArg norm he
    _ ≤ ‖realPrimitive T g t‖+‖η T‖ := norm_add_le _ _
    _ ≤ Real.sqrt (T-t)*‖g‖+‖η T‖ := add_le_add (realPrimitive_norm_le T g t ht) le_rfl
    _ = ‖η T‖+Real.sqrt (T-t)*‖g‖ := add_comm _ _

end EulerTimeH1PointwiseBounds
end
end EulerChunkUnit


