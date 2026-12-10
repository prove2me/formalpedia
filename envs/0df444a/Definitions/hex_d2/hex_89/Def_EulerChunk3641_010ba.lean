-- Prove2me | Definitions.hex_d2.hex_89.Def_EulerChunk3641_010ba
-- name    : EulerChunk3641_010ba
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T17:32:43.097265+00:00
-- url     : https://prove2.me/theorems/d289ff23-63cf-559a-b089-653f85ca1a7f
-- title:
--   Euler blowup chunk 010ba (#3641)
-- statement:
--   Chunk 010ba of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
import Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
import Definitions.hex_a6.hex_d1.Def_EulerChunk3641_009e
import Definitions.hex_13.hex_dc.Def_EulerChunk3641_009f
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

import Definitions.hex_ee.hex_91.Def_EulerChunk3641_010a
import Definitions.hex_21.hex_44.Def_EulerChunk3641_010bz
section EulerChunkUnit

/-!
# The cylinder forward solution has its actual mixed translation orbit

The coefficient intertwining identity and uniqueness identify the translated
initial-value problem with the genuine mixed translation of the original
solution. Compact support gives an equality on a neighborhood of the zero
translation. No norm estimate depends on the size of that neighborhood.
-/

noncomputable section

namespace EulerLpCylinderSolutionTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpSupportedMultiplier EulerLpSupportedTranslation
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients EulerLinearDuhamel
  EulerContinuousTimeWeight
open scoped ContDiff Topology BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (T : ℝ) (hT : 0 ≤ T)
  (K Ω : Set Space) (hK : MeasurableSet K) (hΩ : MeasurableSet Ω)
  (B : C(Icc (0 : ℝ) T,Field (α := Space) (V := V)))
  (U : Evolution (E := Supported period V K hK) T hT (liftedOperatorPath period K hK T B))

private local instance : NormedAddCommGroup (CylinderL2 period V) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period V) := inferInstance
private local instance : NormedAddCommGroup (Supported period V K hK) := inferInstance
private local instance : NormedSpace ℝ (Supported period V K hK) := inferInstance
private local instance : NormedAddCommGroup (Supported period V Ω hΩ) := inferInstance
private local instance : NormedSpace ℝ (Supported period V Ω hΩ) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,Supported period V K hK) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,Supported period V K hK) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,Supported period V Ω hΩ) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,Supported period V Ω hΩ) := inferInstance

/-- The normalized supported solution has the actual normalized translation orbit. -/
theorem weighted_solution_translation (a : LiftTangent) (ha : shiftedSet a.1 K ⊆ Ω)
    (W : Evolution (E := Supported period V Ω hΩ) T hT (liftedOperatorPath period Ω hΩ T
      (EulerMeanCoefficients.translateCoefficientPath B a.1)))
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,Supported period V K hK))
    (a₀ : Supported period V K hK) :
    includePath period Ω hΩ (W.weightedSolution g hg
      (translatedForcing period Ω hΩ (includePath period K hK f) a)
      (translatedData period Ω hΩ (a₀ : CylinderL2 period V) a)) =
      pathTranslate period a
        (includePath period K hK (U.weightedSolution g hg f a₀)) := by
  let L : Supported period V K hK →L[ℝ] Supported period V Ω hΩ :=
    (EulerLpCylinderTranslation.intoLarger period a K Ω hK hΩ ha).toContinuousLinearMap
  have hL : ∀ t u, liftedOperatorPath period Ω hΩ T
      (EulerMeanCoefficients.translateCoefficientPath B a.1) t (L u) =
        L (liftedOperatorPath period K hK T B t u) := by
    intro t u
    exact EulerLpCylinderCoefficients.operator_intertwines period K hK Ω hΩ a ha (B t) u
  rw [translatedForcing_eq_intoLarger period Ω hΩ K hK f a ha,
    translatedData_eq_intoLarger period Ω hΩ K hK a₀ a ha]
  have he := Evolution.weightedSolution_map
    (E := Supported period V K hK) (F := Supported period V Ω hΩ)
    U W L hL g hg f a₀
  change includePath period Ω hΩ (W.weightedSolution g hg
    (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) (L a₀)) = _
  rw [he]
  apply ContinuousMap.ext
  intro t
  rfl

/-- Normalization preserves the exact local translation identification. -/
theorem weighted_solution_translation_eventually
    (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (W : ∀ a : LiftTangent, Evolution (E := Supported period V Ω hΩ) T hT (liftedOperatorPath period Ω hΩ T
      (EulerMeanCoefficients.translateCoefficientPath B a.1)))
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,Supported period V K hK))
    (a₀ : Supported period V K hK) :
    (fun a : LiftTangent => includePath period Ω hΩ ((W a).weightedSolution g hg
      (translatedForcing period Ω hΩ (includePath period K hK f) a)
      (translatedData period Ω hΩ (a₀ : CylinderL2 period V) a))) =ᶠ[𝓝 0]
      (fun a => pathTranslate period a
        (includePath period K hK (U.weightedSolution g hg f a₀))) := by
  obtain ⟨δ,hδ,hmargin⟩ := compact_support_mixed_margin K Ω hKc hΩo hsub
  filter_upwards [Metric.ball_mem_nhds (0 : LiftTangent) hδ] with a ha
  exact weighted_solution_translation period T hT K Ω hK hΩ B U a
    (hmargin a (by simpa only [Metric.mem_ball, dist_zero_right] using ha)) (W a) g hg f a₀

end EulerLpCylinderSolutionTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuinely smooth translated bounded-field family lifts to actual mixed cylinder coefficients. -/

noncomputable section

namespace EulerLpCylinderCoefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderPaths
  EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ)
  (B : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))

private local instance : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V) := inferInstance
private local instance : NormedAddCommGroup (Supported period V S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period V S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period V S hS →L[ℝ] Supported period V S hS) := inferInstance

include hB in
/-- This requires only actual translated coefficient regularity, so applies to the constructed Gram generator. -/
theorem mixedCoefficient_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent => liftedOperatorPath period S hS T (translateCoefficientPath B a.1)) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
    (F := C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS))
    (liftedOperatorPathMap period S hS T)).comp
      (hB.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff)

include hB in
/-- All actual mixed coefficient derivatives retain the real bounded-field derivative bound. -/
theorem mixedCoefficient_bound (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent => liftedOperatorPath period S hS T
      (translateCoefficientPath B b.1)) a‖ ≤ C := by
  let f := translateCoefficientPath B
  have hright : ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ Space ℝ) a‖ ≤ C := by
    rw [(ContinuousLinearMap.fst ℝ Space ℝ).iteratedFDeriv_comp_right hB a ENat.LEInfty.out]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f a.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Space ℝ)
      _ ≤ C := by simpa only [Finset.prod_const_one,mul_one] using hb a.1
  have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
    (G := C(Icc (0 : ℝ) T,Supported period V S hS →L[ℝ] Supported period V S hS))
    (liftedOperatorPathMap period S hS T)
    ((hB.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff).contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact hleft.trans ((mul_le_mul_of_nonneg_right (liftedOperatorPathMap_norm period S hS T)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

end EulerLpCylinderCoefficients
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Differentiating a genuine frozen-evolution identity

This calculus lemma applies to actual bounded initial-data and Green operators.
The coefficient difference vanishes at the base point, so the resulting
binomial recurrence contains only lower solution derivatives on the right.
-/

noncomputable section

namespace EulerFrozenEvolutionGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The triangular recurrence is derived from actual Fréchet derivatives of
the frozen equation; it is not an assumed sequence estimate. -/
theorem derivative_recurrence
    (B : P → X →L[ℝ] X) (u f : P → X) (a : P → E)
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a)
    (x : P) (H : E →L[ℝ] X) (K : X →L[ℝ] X)
    (heq : ∀ y, u y = H (a y) + K (f y + (B y-B x) (u y))) (n : ℕ) :
    ‖iteratedFDeriv ℝ n u x‖ ≤ ‖H‖*‖iteratedFDeriv ℝ n a x‖ + ‖K‖*
      (‖iteratedFDeriv ℝ n f x‖ + ∑ j ∈ range n,
        (n.choose (j+1) : ℝ) * ‖iteratedFDeriv ℝ (j+1) B x‖ *
          ‖iteratedFDeriv ℝ (n-(j+1)) u x‖) := by
  let C : P → X →L[ℝ] X := fun y => B y-B x
  let p : P → X := fun y => C y (u y)
  let q : P → X := f+p
  have hC : ContDiff ℝ ∞ C := hB.sub contDiff_const
  have hp : ContDiff ℝ ∞ p := hC.clm_apply hu
  have hq : ContDiff ℝ ∞ q := hf.add hp
  have hfreeze : u = (H ∘ a) + (K ∘ q) := funext heq
  have hzero : ‖iteratedFDeriv ℝ 0 C x‖ = 0 := by
    rw [norm_iteratedFDeriv_zero]
    simp [C]
  have hpositive (j : ℕ) : iteratedFDeriv ℝ (j+1) C x = iteratedFDeriv ℝ (j+1) B x := by
    change iteratedFDeriv ℝ (j+1) (B - fun _ => B x) x = _
    rw [iteratedFDeriv_sub_apply (hB.contDiffAt.of_le ENat.LEInfty.out) contDiffAt_const]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
  have hprod := norm_iteratedFDeriv_clm_apply hC hu x (n := n) ENat.LEInfty.out
  rw [sum_range_succ'] at hprod
  simp only [hzero, mul_zero, zero_mul, add_zero, hpositive] at hprod
  have hqnorm : ‖iteratedFDeriv ℝ n q x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n p x‖ := by
    change ‖iteratedFDeriv ℝ n (f+p) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le ENat.LEInfty.out) (hp.contDiffAt.of_le ENat.LEInfty.out)]
    exact norm_add_le _ _
  have hH := H.norm_iteratedFDeriv_comp_left (x := x) ha.contDiffAt (n := n) ENat.LEInfty.out
  have hK := K.norm_iteratedFDeriv_comp_left (x := x) hq.contDiffAt (n := n) ENat.LEInfty.out
  have hsum : ‖iteratedFDeriv ℝ n u x‖ ≤
      ‖iteratedFDeriv ℝ n (H ∘ a) x‖ + ‖iteratedFDeriv ℝ n (K ∘ q) x‖ := by
    conv_lhs => rw [hfreeze]
    rw [iteratedFDeriv_add_apply ((H.contDiff.comp ha).contDiffAt.of_le ENat.LEInfty.out)
      ((K.contDiff.comp hq).contDiffAt.of_le ENat.LEInfty.out)]
    exact norm_add_le _ _
  exact hsum.trans (add_le_add hH (hK.trans (mul_le_mul_of_nonneg_left
    (hqnorm.trans (add_le_add le_rfl hprod)) (norm_nonneg K))))

end EulerFrozenEvolutionGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual all-order profile estimates for the forward initial value problem

Qualitative smoothness comes from the actual fixed-space Volterra inverse.
Quantitative differentiation instead freezes the evolution and uses its
profile-normalized Green operator, whose norm is bounded by `C*T` directly.
The profile's extrema never enter the factorial radius or amplitude.
-/

noncomputable section


namespace EulerLinearDuhamel

open Set Finset ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousTimeWeight
  EulerContinuousPathCalculus EulerGevrey
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (U : ∀ x, Evolution T hT (B x))
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
  (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E)

private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance
private local instance : NormedSpace ℝ (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance

/-- Normalization by a fixed profile preserves actual parameter regularity. -/
theorem weightedSolution_contDiff {n : ℕ∞ω} (hB : ContDiff ℝ n B)
    (hf : ContDiff ℝ n f) (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (fun x => (U x).weightedSolution g hg (f x) (a₀ x)) := by
  have hw : ContDiff ℝ n (fun x => weight g (f x)) := by
    change ContDiff ℝ n ((weight (E := E) g) ∘ f)
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := C(Icc (0 : ℝ) T,E)) (F := C(Icc (0 : ℝ) T,E)) (weight g)).comp hf
  have hs := solution_contDiff T hT B U (fun x => weight g (f x)) a₀ hB hw ha₀
  change ContDiff ℝ n ((normalize (E := E) g hg) ∘
    (fun x => (U x).solution (weight g (f x)) (a₀ x)))
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := C(Icc (0 : ℝ) T,E)) (F := C(Icc (0 : ℝ) T,E)) (normalize g hg)).comp hs

/-- The exact differentiated ODE yields a triangular estimate in the fixed
profile norm, with the same homogeneous and Green operators at every order. -/
theorem weightedSolution_derivative_recurrence
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1) (C : ℝ) (hC : 0 ≤ C)
    (hU : ∀ x (t s : Icc (0 : ℝ) T), s ≤ t → ‖(U x).propagator t s‖ ≤ C*g t/g s)
    (x : P) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => (U y).weightedSolution g hg (f y) (a₀ y)) x‖ ≤
      C*‖iteratedFDeriv ℝ n a₀ x‖ + (C*T)*
        (‖iteratedFDeriv ℝ n f x‖ + ∑ j ∈ range n,
          (n.choose (j+1) : ℝ) * ‖iteratedFDeriv ℝ (j+1) (fun y => multiplier (B y)) x‖ *
            ‖iteratedFDeriv ℝ (n-(j+1))
              (fun y => (U y).weightedSolution g hg (f y) (a₀ y)) x‖) := by
  let u := fun y => (U y).weightedSolution g hg (f y) (a₀ y)
  have hu := weightedSolution_contDiff T hT B U g hg f a₀ hB hf ha₀
  have hfreeze : ∀ y, u y = (U x).weightedInitial g hg (a₀ y) +
      (U x).weightedForcing g hg (f y + (multiplier (B y)-multiplier (B x)) (u y)) := by
    intro y
    have hd : multiplier (B y-B x) = multiplier (B y)-multiplier (B x) := by
      ext p t
      rfl
    simpa only [hd] using (U x).weighted_frozen_solution g hg (U y) (f y) (a₀ y)
  have hr := EulerFrozenEvolutionGevrey.derivative_recurrence
    (fun y => multiplier (B y)) u f a₀ (contDiff_multiplier B hB) hu hf ha₀ x
    ((U x).weightedInitial g hg) ((U x).weightedForcing g hg) hfreeze n
  exact hr.trans (add_le_add
    (mul_le_mul_of_nonneg_right ((U x).weightedInitial_norm g hg hg₀ C hC (hU x)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((U x).weightedForcing_norm g hg hg₀ C hC (hU x)) (by positivity)))

/-- The fixed polynomial amplitude controlling the differentiated forward solve. -/
def forwardCost (T C A D CB : ℝ) : ℝ := 1 + C*A + C*T*(D+CB)

/-- The actual forward solve loses one factorial shift. Its radius condition
contains only the propagator, coefficient and data amplitudes, and time length. -/
theorem weightedSolution_gevrey
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)
    (C A D CB Rc R : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB)
    (hRc : 0 ≤ Rc) (hR : 2*forwardCost T C A D CB*(Rc+1) ≤ R)
    (hU : ∀ x (t s : Icc (0 : ℝ) T), s ≤ t → ‖(U x).propagator t s‖ ≤ C*g t/g s)
    (hcoeff : ∀ j x, ‖iteratedFDeriv ℝ (j+1) B x‖ ≤ CB*(Rc^(j+1)*((j+1).factorial : ℝ)^2))
    (d : ℕ) (hforce : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ D*majorant R d n)
    (hinitial : ∀ n x, ‖iteratedFDeriv ℝ n a₀ x‖ ≤ A*majorant R d n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => (U y).weightedSolution g hg (f y) (a₀ y)) x‖ ≤
      majorant R (d+1) n := by
  let u := fun y => (U y).weightedSolution g hg (f y) (a₀ y)
  let M := forwardCost T C A D CB
  have hCT : 0 ≤ C*T := mul_nonneg hC hT
  have hM : 1 ≤ M := by
    dsimp [M,forwardCost]
    nlinarith [mul_nonneg hC hA, mul_nonneg hCT (add_nonneg hD hCB)]
  have hR0 : 0 ≤ R := le_trans
    (mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one hM)) (by linarith)) hR
  have htop : C*A + C*T*D ≤ M := by
    dsimp [M,forwardCost]
    nlinarith [mul_nonneg hCT hCB]
  have hcoef : C*T*CB ≤ M := by
    dsimp [M,forwardCost]
    nlinarith [mul_nonneg hC hA, mul_nonneg hCT hD]
  apply triangular_inverse_majorant M Rc R hM hRc hR d
    (fun k => majorant R d k) (fun k => ‖iteratedFDeriv ℝ k u x‖) (fun _ => le_rfl) _ n
  intro k
  let S : ℝ := ∑ j ∈ range k, (k.choose (j+1) : ℝ) * Rc^(j+1) *
    ((j+1).factorial : ℝ)^2 * ‖iteratedFDeriv ℝ (k-(j+1)) u x‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hmajor : 0 ≤ majorant R d k := majorant_nonneg R hR0 d k
  have hcoeffOp (j : ℕ) :
      ‖iteratedFDeriv ℝ (j+1) (fun y => multiplier (B y)) x‖ ≤
        CB*(Rc^(j+1)*((j+1).factorial : ℝ)^2) := by
    have hl := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
      (𝕜 := ℝ) (E := P) (F := C(Icc (0 : ℝ) T,E →L[ℝ] E))
      (G := C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E))
      (coefficientMap (K := Icc (0 : ℝ) T) (E := E) (F := E))
      (x := x) hB.contDiffAt (n := j+1) ENat.LEInfty.out
    exact hl.trans ((mul_le_mul_of_nonneg_right coefficientMap_norm (norm_nonneg _)).trans
      (by simpa only [one_mul] using hcoeff j x))
  have hsum : (∑ j ∈ range k, (k.choose (j+1) : ℝ) *
      ‖iteratedFDeriv ℝ (j+1) (fun y => multiplier (B y)) x‖ *
      ‖iteratedFDeriv ℝ (k-(j+1)) u x‖) ≤ CB*S := by
    dsimp [S]
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcoeffOp j) (by positivity : (0 : ℝ) ≤ k.choose (j+1)))
      (norm_nonneg (iteratedFDeriv ℝ (k-(j+1)) u x))
    convert hh using 1
    ring
  have hr := weightedSolution_derivative_recurrence T hT B U g hg f a₀ hB hf ha₀ hg₀ C hC hU x k
  have hb : ‖iteratedFDeriv ℝ k u x‖ ≤ C*(A*majorant R d k) + (C*T)*(D*majorant R d k+CB*S) :=
    hr.trans (add_le_add (mul_le_mul_of_nonneg_left (hinitial k x) hC)
      (mul_le_mul_of_nonneg_left (add_le_add (hforce k x) hsum) hCT))
  change ‖iteratedFDeriv ℝ k u x‖ ≤ M*(majorant R d k+S)
  apply hb.trans
  calc
    _ = (C*A+C*T*D)*majorant R d k+(C*T*CB)*S := by ring
    _ ≤ M*majorant R d k+M*S := add_le_add
      (mul_le_mul_of_nonneg_right htop hmajor) (mul_le_mul_of_nonneg_right hcoef hS)
    _ = _ := by ring

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual fixed-space family for a genuinely regular bounded forward coefficient

The family is constructed from translated coefficient fields and projected
translations of the original data. All homogeneous evolutions are obtained
from the proved Picard construction. On the support-margin neighborhood it
is exactly the mixed cylinder translation orbit of the original solution.
Only the zero-parameter propagator uses the quantitative H3 assumption.
-/

noncomputable section

namespace EulerLpCylinderRegularForward

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpSupportedMultiplier
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderSolutionTranslation
  EulerLpCylinderCoefficients EulerLinearDuhamel EulerLinearFundamentalExistence
  EulerMeanCoefficients
open scoped ContDiff Topology BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (T : ℝ) (hT : 0 ≤ T) (Ω : Set Space) (hΩ : MeasurableSet Ω)
  (B : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))

private local instance : NormedRing (V →L[ℝ] V) := inferInstance
private local instance : NormedRing (Space →ᵇ V →L[ℝ] V) := inferInstance

private local instance : NormedAddCommGroup (CylinderL2 period V) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period V) := inferInstance
private local instance : NormedAddCommGroup (Supported period V Ω hΩ) := inferInstance
private local instance : NormedSpace ℝ (Supported period V Ω hΩ) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 period V) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,Supported period V Ω hΩ) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,Supported period V Ω hΩ) := inferInstance

/-- The actual multiplication coefficient on the one fixed supported space. -/
def coefficientFamily (a : LiftTangent) :
    C(Icc (0 : ℝ) T,Supported period V Ω hΩ →L[ℝ] Supported period V Ω hΩ) :=
  liftedOperatorPath period Ω hΩ T (translateCoefficientPath B a.1)

/-- Its homogeneous evolution is constructed, not assumed. -/
def evolutionFamily (a : LiftTangent) : Evolution T hT (coefficientFamily period T Ω hΩ B a) :=
  constructedEvolution period Ω hΩ T hT (translateCoefficientPath B a.1)

/-- The genuine profile-normalized forced solution in this fixed space. -/
def solutionFamily (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,CylinderL2 period V)) (a₀ : CylinderL2 period V) (a : LiftTangent) :
    C(Icc (0 : ℝ) T,Supported period V Ω hΩ) :=
  (evolutionFamily period T hT Ω hΩ B a).weightedSolution g hg
    (translatedForcing period Ω hΩ f a) (translatedData period Ω hΩ a₀ a)

include hB in
/-- Actual coefficient and data regularity give actual smoothness of the solved family. -/
theorem solutionFamily_contDiff (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,CylinderL2 period V)) (a₀ : CylinderL2 period V)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a a₀)) :
    ContDiff ℝ ∞ (solutionFamily period T hT Ω hΩ B g hg f a₀) :=
  weightedSolution_contDiff T hT (coefficientFamily period T Ω hΩ B) (evolutionFamily period T hT Ω hΩ B)
    g hg (translatedForcing period Ω hΩ f) (translatedData period Ω hΩ a₀)
    (mixedCoefficient_contDiff period Ω hΩ T B hB)
    (translatedForcing_contDiff period Ω hΩ f hf) (translatedData_contDiff period Ω hΩ a₀ ha₀)

/-- Localized pointwise H3 is precisely the needed base-parameter L² bound. -/
theorem evolutionFamily_propagator_zero
    (g : Icc (0 : ℝ) T → ℝ) (hg : ∀ t, 0 < g t) (C : ℝ) (hC : 0 ≤ C)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ Ω,
      ‖((fundamentalPath T hT B).forward t x).comp
        ((fundamentalPath T hT B).backward s x)‖ ≤ C*g t/g s)
    (t s : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖(evolutionFamily period T hT Ω hΩ B 0).propagator t s‖ ≤ C*g t/g s := by
  have hz : translateCoefficientPath B (0 : Space) = B := by
    apply ContinuousMap.ext
    intro r
    exact translated_zero (B r)
  change ‖(constructedEvolution period Ω hΩ T hT (translateCoefficientPath B 0)).propagator t s‖ ≤ _
  rw [hz]
  exact constructedEvolution_propagator_norm period Ω hΩ T hT B g hg C hC hprop t s hst

/-- The locally translated family equals the actual cylinder L² mixed translation orbit
of the actual normalized source solution. -/
theorem solutionFamily_translation_eventually
    (K : Set Space) (hK : MeasurableSet K) (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,Supported period V K hK))
    (a₀ : Supported period V K hK) :
    (fun a : LiftTangent => includePath period Ω hΩ
      (solutionFamily period T hT Ω hΩ B g hg (includePath period K hK f) (a₀ : CylinderL2 period V) a)) =ᶠ[𝓝 0]
      (fun a => pathTranslate period a (includePath period K hK
        ((constructedEvolution period K hK T hT B).weightedSolution g hg f a₀))) :=
  weighted_solution_translation_eventually period T hT K Ω hK hΩ B
    (constructedEvolution period K hK T hT B) hKc hΩo hsub
    (evolutionFamily period T hT Ω hΩ B) g hg f a₀


include hΩ hB in
/-- The locally constructed family proves genuine smoothness of the entire
mixed translation orbit of the actual solution. -/
theorem source_solution_contDiff
    (K : Set Space) (hK : MeasurableSet K) (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (f : C(Icc (0 : ℝ) T,Supported period V K hK)) (a₀ : Supported period V K hK)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period K hK f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period V))) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period K hK
      ((constructedEvolution period K hK T hT B).weightedSolution g hg f a₀))) := by
  apply pathOrbit_contDiff_of_zero
  have hu := solutionFamily_contDiff period T hT Ω hΩ B hB g hg (includePath period K hK f)
    (a₀ : CylinderL2 period V) hf ha₀
  have hi : ContDiff ℝ ∞ (fun a : LiftTangent => includePath period Ω hΩ
      (solutionFamily period T hT Ω hΩ B g hg (includePath period K hK f) (a₀ : CylinderL2 period V) a)) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := C(Icc (0 : ℝ) T,Supported period V Ω hΩ))
      (F := C(Icc (0 : ℝ) T,CylinderL2 period V)) (includePath period Ω hΩ)).comp hu
  exact hi.contDiffAt.congr_of_eventuallyEq
    (solutionFamily_translation_eventually period T hT Ω hΩ B K hK hKc hΩo hsub g hg f a₀).symm

end EulerLpCylinderRegularForward
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# A frozen bounded-operator equation for the actual forward solve

At a chosen parameter x, Duhamel gives an exact equation with coefficient
Id minus the fixed Green operator applied to the coefficient difference.
Its coefficient at x is exactly Id. Thus the fixed-Sobolev inverse estimate
can use the identity inverse; it never requires a norm for a profile-weighted
raw time primitive.
-/

noncomputable section

namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousTimeWeight
  EulerContinuousPathCalculus
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (U : ∀ x, Evolution T hT (B x))
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance
private local instance : NormedSpace ℝ (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance

/-- The exact frozen coefficient, using the actual weighted Green operator. -/
def frozenOperator (x y : P) : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E) :=
  ContinuousLinearMap.id ℝ _ - ((U x).weightedForcing g hg).comp (multiplier (B y)-multiplier (B x))

/-- The exact transformed data under the fixed homogeneous and Green operators. -/
def frozenForcing (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E) (x y : P) : C(Icc (0 : ℝ) T,E) :=
  (U x).weightedInitial g hg (a₀ y)+(U x).weightedForcing g hg (f y)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The frozen coefficient at its base parameter is the identity. -/
theorem frozenOperator_self (x : P) :
    frozenOperator T hT B U g hg x x = ContinuousLinearMap.id ℝ _ := by
  simp only [frozenOperator, sub_self, comp_zero, sub_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The actual normalized Duhamel solution satisfies this bounded-operator equation. -/
theorem frozenOperator_equation (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E) (x y : P) :
    frozenOperator T hT B U g hg x y ((U y).weightedSolution g hg (f y) (a₀ y)) =
      frozenForcing T hT B U g hg f a₀ x y := by
  have hd : multiplier (B y-B x) = multiplier (B y)-multiplier (B x) := by
    ext p t
    rfl
  have h := (U x).weighted_frozen_solution g hg (U y) (f y) (a₀ y)
  rw [hd, map_add] at h
  change (U y).weightedSolution g hg (f y) (a₀ y)-
      (U x).weightedForcing g hg ((multiplier (B y)-multiplier (B x))
        ((U y).weightedSolution g hg (f y) (a₀ y))) = _
  exact sub_eq_iff_eq_add.mpr (by simpa only [frozenForcing, add_assoc] using h)

/-- The frozen coefficient is genuinely smooth in the translated coefficients. -/
theorem frozenOperator_contDiff (hB : ContDiff ℝ ∞ B) (x : P) :
    ContDiff ℝ ∞ (frozenOperator T hT B U g hg x) :=
  contDiff_const.sub (contDiff_const.clm_comp ((contDiff_multiplier B hB).sub contDiff_const))

/-- The transformed data retain the actual parameter smoothness of the original data. -/
theorem frozenForcing_contDiff (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E)
    (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀) (x : P) :
    ContDiff ℝ ∞ (frozenForcing T hT B U g hg f a₀ x) :=
  (((U x).weightedInitial g hg).contDiff.comp ha₀).add
    (((U x).weightedForcing g hg).contDiff.comp hf)

end EulerLinearDuhamel
end
end EulerChunkUnit


