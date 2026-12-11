-- Prove2me | Definitions.hex_05.hex_9f.Def_EulerChunk3641_010ca
-- name    : EulerChunk3641_010ca
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:27:19.211745+00:00
-- url     : https://prove2.me/theorems/059f1879-dc89-5211-8af8-cf611a37a3ef
-- title:
--   Euler blowup chunk 010ca (#3641)
-- statement:
--   Chunk 010ca of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), after predecessors 010bb_e, 010bb_f1 and 010bb_f2; imports Def_EulerChunk3641_010bb_f2 only.
-- source:
--   Local v4.33.1 repointed/narrowed port; see handoffs/euler/010ca/metadata.json.

import Definitions.hex_6f.hex_26.Def_EulerChunk3641_010bb_f2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

section EulerChunkUnit

/-!
# The forward estimate in actual fixed-Sobolev external-word blocks

The normalized Duhamel solution satisfies the constructed frozen equation.
Its inverse at the base point is literally Id. Applying the finite base-order
inverse estimate and then the external-word recurrence gives one factorial
shift at the same input/output radius. Every constant is a fixed polynomial
in the coefficient, data, propagator and time-length constants when q is fixed.
-/

noncomputable section

namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousTimeWeight
  EulerGevrey EulerParameterWordGevrey
open scoped ContDiff

/-- The once-enlarged coefficient amplitude for the frozen equation at fixed base order. -/
def forwardSobolevAmplitude (ι : Type*) [Fintype ι] (q : ℕ) (T C CB Rc : ℝ) : ℝ :=
  sobolevCoefficientAmplitude ι q Rc (frozenAmplitude T C CB)

/-- A fixed polynomial cost for the source's forward Hq external-word estimate. -/
def forwardSobolevCost (ι : Type*) [Fintype ι] (q : ℕ) (T C A D CB Rc : ℝ) : ℝ :=
  1+sobolevInverseCost 1 (forwardSobolevAmplitude ι q T C CB Rc) q *
    (forwardSobolevAmplitude ι q T C CB Rc+C*A+C*T*D)

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E))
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

include hd in
/-- The actual fixed-Hq block of the forward solution gains just one shift,
with an unchanged radius and with H3 used only at the base parameter. -/
theorem weightedSolution_block_gevrey_at
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)
    (C A D CB Rc R : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB)
    (hRc : 0 ≤ Rc)
    (hR : 2*forwardSobolevCost ι q T C A D CB Rc*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hBb : ∀ n y, ‖iteratedFDeriv ℝ n B y‖ ≤ CB*majorant Rc 0 n)
    (x : P) (hU : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ‖(U x).propagator t s‖ ≤ C*g t/g s)
    (d : ℕ) (hforce : ∀ n, block directions q f n x ≤ D*majorant R d n)
    (hinitial : ∀ n, block directions q a₀ n x ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (fun y => (U y).weightedSolution g hg (f y) (a₀ y)) n x ≤
      majorant R (d+1) n := by
  let Aₓ := frozenOperator T hT B U g hg x
  let Fₓ := frozenForcing T hT B U g hg f a₀ x
  let u := fun y => (U y).weightedSolution g hg (f y) (a₀ y)
  let CF := forwardSobolevAmplitude ι q T C CB Rc
  let DF := C*A+C*T*D
  let M := forwardSobolevCost ι q T C A D CB Rc
  have hfrozen : 0 ≤ frozenAmplitude T C CB := by unfold frozenAmplitude; positivity
  have hCF : 0 ≤ CF := sobolevCoefficientAmplitude_nonneg q Rc (frozenAmplitude T C CB) hRc hfrozen
  have hDF : 0 ≤ DF := by dsimp [DF]; positivity
  have hcost : 0 ≤ sobolevInverseCost 1 CF q := sobolevInverseCost_nonneg 1 CF zero_le_one hCF q
  have hMeq : M = 1+sobolevInverseCost 1 CF q*(CF+DF) := by
    dsimp only [M, forwardSobolevCost, CF, DF]
    ring
  have hM : 1 ≤ M := by
    rw [hMeq]
    exact le_add_of_nonneg_right (mul_nonneg hcost (add_nonneg hCF hDF))
  have hMC : sobolevInverseCost 1 CF q*CF ≤ M := by
    rw [hMeq]
    nlinarith [mul_nonneg hcost hDF]
  have hMD : sobolevInverseCost 1 CF q*DF ≤ M := by
    rw [hMeq]
    nlinarith [mul_nonneg hcost hCF]
  have hAₓ : ContDiff ℝ ∞ Aₓ := frozenOperator_contDiff T hT B U g hg hB x
  have hFₓ : ContDiff ℝ ∞ Fₓ := frozenForcing_contDiff T hT B U g hg f a₀ hf ha₀ x
  have hu : ContDiff ℝ ∞ u := weightedSolution_contDiff T hT B U g hg f a₀ hB hf ha₀
  have hAb : ∀ j y, ‖iteratedFDeriv ℝ j Aₓ y‖ ≤ frozenAmplitude T C CB*majorant Rc 0 j :=
    frozenOperator_bound T hT B U g hg hB hg₀ C CB Rc hC hCB hRc hBb x hU
  have hbase : baseSize directions q Aₓ x ≤ CF :=
    baseSize_of_tensor_bound directions hd q Aₓ hAₓ Rc (frozenAmplitude T C CB) hRc hfrozen hAb x
  have hcoeff (j : ℕ) : coefficientBlock directions q Aₓ (j+1) x ≤
      CF*(sobolevCoefficientRadius ι Rc^(j+1)*((j+1).factorial : ℝ)^2) := by
    simpa only [majorant, Nat.add_zero, CF, forwardSobolevAmplitude] using coefficientBlock_of_tensor_bound directions hd q Aₓ hAₓ
      Rc (frozenAmplitude T C CB) hRc hfrozen hAb (j+1) x
  have hFb : ∀ j, block directions q Fₓ j x ≤ DF*majorant R d j :=
    frozenForcing_block_bound T hT B U g hg directions q f a₀ hf ha₀ hg₀ C A D R hC x hU d hforce hinitial
  exact block_inverse_gevrey_at directions q Aₓ u Fₓ hAₓ hu hFₓ
    (frozenOperator_equation T hT B U g hg f a₀ x) x
    (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T,E))
    (fun v => by change Aₓ x v = v; rw [show Aₓ x = ContinuousLinearMap.id ℝ _ from
      frozenOperator_self T hT B U g hg x]; rfl)
    1 CF CF DF M (sobolevCoefficientRadius ι Rc) R hCF hDF hM hMC hMD
    (sobolevCoefficientRadius_nonneg Rc hRc) hR norm_id_le hbase hcoeff d hFb n

end EulerLinearDuhamel
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Localized H3 gives actual mixed cylinder L² fixed-Hq forward estimates

The coefficient is the literal bounded matrix field, the homogeneous and
forced solutions are constructed, and the final derivative block is the
actual mixed R³×R translation orbit of the actual solution. A compact support
inside an open subset of the H3 ball supplies only a qualitative neighborhood.
The radius and polynomial constants do not depend on that support margin.
-/

noncomputable section

namespace EulerLpCylinderRegularForward

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients
  EulerLinearDuhamel EulerLinearFundamentalExistence EulerMeanCoefficients
  EulerGevrey EulerParameterWordGevrey
open scoped ContDiff Topology BoundedContinuousFunction

variable (period : ℝ) [Fact (0 < period)]

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype ι]
  (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T) (Ω : Set Space) (hΩ : MeasurableSet Ω)
  (B : C(Icc (0 : ℝ) T,Space →ᵇ V →L[ℝ] V))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)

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

include hd hg₀ hΩ hB

/-- The constructed fixed-space family has a true fixed-Sobolev word bound
at the base parameter, with the same radius as the data. -/
theorem solutionFamily_block_bound
    (f : C(Icc (0 : ℝ) T,CylinderL2 period V)) (a₀ : CylinderL2 period V)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a f))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a a₀))
    (C A D CB Rc R : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB) (hRc : 0 ≤ Rc)
    (hR : 2*forwardSobolevCost ι q T C A D CB Rc*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hBb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) x‖ ≤ CB*majorant Rc 0 n)
    (hprop : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ Ω,
      ‖((fundamentalPath T hT B).forward t x).comp
        ((fundamentalPath T hT B).backward s x)‖ ≤ C*g t/g s)
    (d : ℕ)
    (hforce : ∀ n, block directions q (fun a : LiftTangent => pathTranslate period a f) n 0 ≤
      D*majorant R d n)
    (hinitial : ∀ n, block directions q (fun a : LiftTangent => translate period a a₀) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (solutionFamily period T hT Ω hΩ B g hg f a₀) n 0 ≤ majorant R (d+1) n := by
  have hBc : ContDiff ℝ ∞ (coefficientFamily period T Ω hΩ B) :=
    mixedCoefficient_contDiff period Ω hΩ T B hB
  have hBbound (j : ℕ) (a : LiftTangent) :
      ‖iteratedFDeriv ℝ j (coefficientFamily period T Ω hΩ B) a‖ ≤ CB*majorant Rc 0 j :=
    mixedCoefficient_bound period Ω hΩ T B hB j (CB*majorant Rc 0 j) (hBb j) a
  exact weightedSolution_block_gevrey_at directions hd q T hT (coefficientFamily period T Ω hΩ B)
    (evolutionFamily period T hT Ω hΩ B) g hg (translatedForcing period Ω hΩ f) (translatedData period Ω hΩ a₀)
    hBc (translatedForcing_contDiff period Ω hΩ f hf) (translatedData_contDiff period Ω hΩ a₀ ha₀)
    hg₀ C A D CB Rc R hC hA hD hCB hRc hR hBbound 0
    (evolutionFamily_propagator_zero period T hT Ω hΩ B g hg C hC hprop) d
    (fun j => (translatedForcing_block_le period Ω hΩ directions q f hf j 0).trans (hforce j))
    (fun j => (translatedData_block_le period Ω hΩ directions q a₀ ha₀ j 0).trans (hinitial j)) n

/-- The actual cylinder-L² solution has the source's fixed-Hq
external-word bound. H3 is used only on its stated ball of radius one half. -/
theorem source_forward_block_bound
    (K : Set Space) (hK : MeasurableSet K) (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1/2 : ℝ))
    (f : C(Icc (0 : ℝ) T,Supported period V K hK))
    (a₀ : Supported period V K hK)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period K hK f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period V)))
    (C A D CB Rc R : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB) (hRc : 0 ≤ Rc)
    (hR : 2*forwardSobolevCost ι q T C A D CB Rc*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hBb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) x‖ ≤ CB*majorant Rc 0 n)
    (hH3 : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
      ‖((fundamentalPath T hT B).forward t x).comp
        ((fundamentalPath T hT B).backward s x)‖ ≤ C*g t/g s)
    (d : ℕ)
    (hforce : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate period a (includePath period K hK f)) n 0 ≤ D*majorant R d n)
    (hinitial : ∀ n, block directions q (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period V)) n 0 ≤
      A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a (includePath period K hK
      ((constructedEvolution period K hK T hT B).weightedSolution g hg f a₀))) n 0 ≤
      majorant R (d+1) n := by
  let u := solutionFamily period T hT Ω hΩ B g hg (includePath period K hK f) (a₀ : CylinderL2 period V)
  have hu : ContDiff ℝ ∞ u := solutionFamily_contDiff period T hT Ω hΩ B hB g hg (includePath period K hK f)
    (a₀ : CylinderL2 period V) hf ha₀
  have he := solutionFamily_translation_eventually period T hT Ω hΩ B K hK hKc hΩo hsub g hg f a₀
  rw [← block_eq_of_eventuallyEq directions q he n]
  exact (includePath_block_le period Ω hΩ directions q u hu n 0).trans
    (solutionFamily_block_bound period directions hd q T hT Ω hΩ B hB g hg hg₀ (includePath period K hK f)
      (a₀ : CylinderL2 period V) hf ha₀ C A D CB Rc R hC hA hD hCB hRc hR hBb
      (fun t s hst x hx => hH3 t s hst x (hΩball x hx)) d hforce hinitial n)

end EulerLpCylinderRegularForward
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The source Gram generator on the genuine cylinder L²

The generator below is constructed from the actual frame and its first
time-derivative field by bounded-field Gram inversion. Its translated
coefficient bounds are derived from the frame jets. The forward solution
has the localized H3 bound and the true fixed-Hq mixed external-word
estimate at the same input/output radius.
-/

noncomputable section

namespace EulerSourceCylinderForward

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients
  EulerLinearDuhamel EulerLinearFundamentalExistence EulerMeanCoefficients
  EulerSourceForwardCoefficient EulerGevrey EulerParameterWordGevrey
  EulerTransverseForwardCoefficientGevrey EulerTimeLpGramGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {U E ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance

/-- Actual homogeneous evolution from the source Gram generator. -/
def evolution (S : Set Space) (hS : MeasurableSet S) :=
  constructedEvolution period S hS T hT (sourceGenerator Q Q₁ c hc hQ)

/-- The source coefficient automatically has the translated regularity needed by the solver. -/
theorem source_coefficient_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (sourceGenerator Q Q₁ c hc hQ)) :=
  sourceGenerator_translation_contDiff Q Q₁ c hc hQ

include hd in
/-- Mixed spatial-angular external words, including a fixed Sobolev base,
obey the same radius for the actual constructed source solution. -/
theorem source_forward_block_bound
    (Ω K : Set Space) (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1/2 : ℝ))
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)
    (f : C(Icc (0 : ℝ) T,Supported period U K hK)) (a₀ : Supported period U K hK)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period K hK f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period U)))
    (C A D Rc C₀ C₁ Ri R : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : Space → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)
    (hR : 2*forwardSobolevCost ι q T C A D (18*Ri*C₀*C₁) (4*Ri)*
      (sobolevCoefficientRadius ι (4*Ri)+1) ≤ R)
    (hH3 : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x : Space, ‖x‖ ≤ (1/2 : ℝ) →
      ‖((fundamentalPath T hT (sourceGenerator Q Q₁ c hc hQ)).forward t x).comp
        ((fundamentalPath T hT (sourceGenerator Q Q₁ c hc hQ)).backward s x)‖ ≤ C*g t/g s)
    (d : ℕ)
    (hforce : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate period a (includePath period K hK f)) n 0 ≤ D*majorant R d n)
    (hinitial : ∀ n, block directions q (fun a : LiftTangent => translate period a (a₀ : CylinderL2 period U)) n 0 ≤
      A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a (includePath period K hK
      ((evolution period T hT Q Q₁ c hc hQ K hK).weightedSolution g hg f a₀))) n 0 ≤
      majorant R (d+1) n := by
  obtain ⟨hRi₀,-⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  exact EulerLpCylinderRegularForward.source_forward_block_bound period directions hd q T hT Ω hΩ
    (sourceGenerator Q Q₁ c hc hQ) (sourceGenerator_translation_contDiff Q Q₁ c hc hQ) g hg hg₀
    K hK hKc hΩo hsub hΩball f a₀ hf ha₀ C A D (18*Ri*C₀*C₁) (4*Ri) R
    hC hA hD (by positivity) (by positivity) hR
    (sourceGenerator_translation_bound Q Q₁ c hc hQ Rc C₀ C₁ Ri hRc hC₀ hC₁ hRi hbQ hbQ₁)
    hH3 d hforce hinitial n

end EulerSourceCylinderForward
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual source forcing and physical velocity on cylinder L²

The projected forcing uses the constructed Gram left inverse. The physical
velocity uses the actual frame. Both preserve the closed spatial support,
actual mixed-orbit smoothness, and the external-word radius at fixed Hq.
-/

noncomputable section

namespace EulerSourceCylinderForcing

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients
  EulerSourceForwardCoefficient EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpCylinderRectangular EulerGevrey EulerParameterWordGevrey
  EulerTimeLpGramGevrey EulerTransverseForwardCoefficientGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {K U E ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (S : Set Space) (hS : MeasurableSet S)
  (Q : SmoothCoefficientPath K (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)

/-- The actual projected forcing on the supported cylinder. -/
def projectedForcing (f : C(K,Supported period E S hS)) : C(K,Supported period U S hS) :=
  supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) f

/-- The actual physical velocity associated with the coordinate field. -/
def physicalVelocity (u : C(K,Supported period U S hS)) : C(K,Supported period E S hS) :=
  supportedMultiplierMap period S hS Q.field u

theorem projectedForcing_contDiff (f : C(K,Supported period E S hS))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS f))) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a
      (includePath period S hS (projectedForcing period S hS Q c hc hQ f))) :=
  supported_product_orbit_contDiff period (sourceForcing Q c hc hQ)
    (sourceForcing_translation_contDiff Q c hc hQ) S hS f hf

omit [CompleteSpace U] [CompleteSpace E] in
theorem physicalVelocity_contDiff (u : C(K,Supported period U S hS))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS u))) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a
      (includePath period S hS (physicalVelocity period S hS Q u))) :=
  supported_product_orbit_contDiff period Q.field Q.translation_contDiff S hS u hu

/-- The source forcing multiplication costs an explicit coefficient polynomial,
with no change to the forcing's radius or shift. -/
theorem projectedForcing_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (f : C(K,Supported period E S hS))
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS f)))
    (Rc C Ri R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hRi : 2*gramCost c C 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbf : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate period a (includePath period S hS f)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a
      (includePath period S hS (projectedForcing period S hS Q c hc hQ f))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q (4*Ri) (3*Ri*C)*D)*majorant R d n := by
  obtain ⟨hRi₀,-⟩ := inverseRadius_bounds c C Rc Ri hc hRc hRi
  change block directions q (fun a : LiftTangent => pathTranslate period a
    (includePath period S hS (supportedMultiplierMap period S hS (sourceForcing Q c hc hQ) f))) n 0 ≤ _
  rw [include_supportedMultiplier]
  exact product_orbit_block_bound period (sourceForcing Q c hc hQ)
    (sourceForcing_translation_contDiff Q c hc hQ) directions hd q (includePath period S hS f) hf
    (4*Ri) (3*Ri*C) R D (by positivity) (by positivity) hD hR
    (sourceForcing_translation_bound Q c hc hQ Rc C Ri hRc hC hRi hbQ) d hbf n

omit [CompleteSpace U] [CompleteSpace E] in
/-- Reconstruction by the physical frame also preserves the same external radius. -/
theorem physicalVelocity_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (u : C(K,Supported period U S hS))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS u)))
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : Space → U →L[ℝ] E) x‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbu : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate period a (includePath period S hS u)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a
      (includePath period S hS (physicalVelocity period S hS Q u))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*D)*majorant R d n := by
  change block directions q (fun a : LiftTangent => pathTranslate period a
    (includePath period S hS (supportedMultiplierMap period S hS Q.field u))) n 0 ≤ _
  rw [include_supportedMultiplier]
  exact product_orbit_block_bound period Q.field Q.translation_contDiff directions hd q
    (includePath period S hS u) hu Rc C R D hRc hC hD hR
    (fun j a => Q.norm_iteratedFDeriv_translation_le j _
      (mul_nonneg hC (majorant_nonneg Rc hRc 0 j)) (hbQ j) a) d hbu n

end EulerSourceCylinderForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The actual source forward equation on cylinder L²

The coordinate path is the constructed Duhamel integral with the genuine
Gram-projected forcing. Its physical velocity has the true within-time
derivative. The projected equation and normal pressure balance are derived
on the actual L² representatives, not assumed as properties of a solver.
-/

noncomputable section

namespace EulerSourceCylinderEquation

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanCoefficients EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderCoefficients
  EulerLpCylinderRectangular EulerSourceForwardCoefficient EulerSourceCylinderForcing
  EulerSourceCylinderForward EulerLinearDuhamel EulerTransverseGramInverse EulerTransverseNormalResidual
  EulerVolterraConvolution
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported period E S hS)) (a₀ : Supported period U S hS)

private local instance : NormedAddCommGroup (Supported period U S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period U S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period E S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period E S hS) := inferInstance

/-- The actual unnormalized coordinate solution; no regularity of a profile g is needed. -/
def coordinates : C(Icc (0 : ℝ) T,Supported period U S hS) :=
  (evolution period T hT Q Q₁ c hc hQ S hS).solution (projectedForcing period S hS Q c hc hQ f) a₀

/-- Its actual ordinary right side. -/
def coordinateDerivative : C(Icc (0 : ℝ) T,Supported period U S hS) :=
  supportedMultiplierMap period S hS (sourceGenerator Q Q₁ c hc hQ)
    (coordinates period S hS T hT Q Q₁ c hc hQ f a₀) + projectedForcing period S hS Q c hc hQ f

/-- The physical transverse velocity A=Q a. -/
def velocity : C(Icc (0 : ℝ) T,Supported period E S hS) :=
  physicalVelocity period S hS Q (coordinates period S hS T hT Q Q₁ c hc hQ f a₀)

/-- Its literal product-rule expression, proved below to be the time derivative. -/
def velocityDerivative : C(Icc (0 : ℝ) T,Supported period E S hS) :=
  supportedMultiplierMap period S hS Q₁.field (coordinates period S hS T hT Q Q₁ c hc hQ f a₀) +
    supportedMultiplierMap period S hS Q.field (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀)

@[simp] theorem coordinates_initial :
    coordinates period S hS T hT Q Q₁ c hc hQ f a₀ ⟨0,le_rfl,hT⟩ = a₀ :=
  (evolution period T hT Q Q₁ c hc hQ S hS).solution_initial _ _

/-- The coordinate equation has its true derivative on the closed time interval. -/
theorem coordinates_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (coordinates period S hS T hT Q Q₁ c hc hQ f a₀))
      (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t) (Icc (0 : ℝ) T) t := by
  have hd := (evolution period T hT Q Q₁ c hc hQ S hS).solution_derivative
    (projectedForcing period S hS Q c hc hQ f) a₀ t
  have hB := congrArg (fun A => A t)
    (supportedPath_eq_square period S hS T (sourceGenerator Q Q₁ c hc hQ))
  change supportedOperatorMap period S hS (sourceGenerator Q Q₁ c hc hQ t) =
    liftedOperatorPath period S hS T (sourceGenerator Q Q₁ c hc hQ) t at hB
  change HasDerivWithinAt _
    (liftedOperatorPath period S hS T (sourceGenerator Q Q₁ c hc hQ) t
      (coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t) +
      projectedForcing period S hS Q c hc hQ f t) (Icc (0 : ℝ) T) t at hd
  rw [← hB] at hd
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath,projIcc_of_mem hT hs]
  rfl

/-- Literal coefficient time derivatives induce the genuine physical time derivative. -/
theorem velocity_hasDerivWithinAt
    (hQt : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space,
      HasDerivWithinAt (fun s => extendPath T hT Q.field s x)
        (extendPath T hT Q₁.field t x) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (velocity period S hS T hT Q Q₁ c hc hQ f a₀))
      (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t) (Icc (0 : ℝ) T) t :=
  supportedProduct_hasDerivWithinAt period S hS T hT Q.field Q₁.field hQt
    (coordinates period S hS T hT Q Q₁ c hc hQ f a₀)
    (coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀)
    (coordinates_hasDerivWithinAt period S hS T hT Q Q₁ c hc hQ f a₀) t

/-- The genuine L² representatives satisfy the projected source equation (12). -/
theorem coordinate_equation_ae (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure period,
      gram (Q.field t x.1) ((coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) =
        (Q.field t x.1).adjoint ((f t : CylinderL2 period E) x - (2 : ℝ) •
          Q₁.field t x.1 ((coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x)) := by
  let u := coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t
  let B := sourceGenerator Q Q₁ c hc hQ t
  let P := sourceForcing Q c hc hQ t
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period B) (u : CylinderL2 period U),
    EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period P) (f t : CylinderL2 period E),
    Lp.coeFn_add (fullOperatorMap period B (u : CylinderL2 period U))
      (fullOperatorMap period P (f t : CylinderL2 period E))] with x hB hP hs
  change gram (Q.field t x.1)
      ((fullOperatorMap period B (u : CylinderL2 period U) +
        fullOperatorMap period P (f t : CylinderL2 period E)) x) = _
  rw [hs]
  simp only [Pi.add_apply,fullOperatorMap_apply]
  rw [hB,hP]
  change gram (Q.field t x.1) ((-2 : ℝ) • gramInverse (Q.field t x.1) c hc (hQ t x.1)
      ((Q.field t x.1).adjoint (Q₁.field t x.1 ((u : CylinderL2 period U) x))) +
    gramInverse (Q.field t x.1) c hc (hQ t x.1) ((Q.field t x.1).adjoint ((f t : CylinderL2 period E) x))) = _
  rw [map_add,map_smul,gram_inverse_apply,gram_inverse_apply,map_sub,map_smul]
  module

/-- The physical velocity's representative is exactly Q times the solved coordinate. -/
theorem velocity_ae (t : Icc (0 : ℝ) T) :
    (velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) =ᵐ[liftMeasure period]
      fun x => Q.field t x.1 ((coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) :=
  EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period (Q.field t)) _

theorem velocityDerivative_ae (t : Icc (0 : ℝ) T) :
    (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) =ᵐ[liftMeasure period]
      fun x => Q₁.field t x.1 ((coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) +
        Q.field t x.1 ((coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period U) x) := by
  let u := coordinates period S hS T hT Q Q₁ c hc hQ f a₀ t
  let a := coordinateDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period (Q₁.field t)) (u : CylinderL2 period U),
    EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period (Q.field t)) (a : CylinderL2 period U),
    Lp.coeFn_add (fullOperatorMap period (Q₁.field t) (u : CylinderL2 period U))
      (fullOperatorMap period (Q.field t) (a : CylinderL2 period U))] with x h₁ h₂ hs
  exact hs.trans (congrArg₂ (·+·) h₁ h₂)

/-- Equation (11)'s literal normal residual follows from the actual coordinate solve. -/
theorem velocity_balance_ae
    (M : Icc (0 : ℝ) T → Space → E →L[ℝ] E) (m : Icc (0 : ℝ) T → Space → E)
    (hm : ∀ t x, m t x ≠ 0)
    (hTangent : ∀ t x v, ⟪m t x,Q.field t x v⟫_ℝ = 0)
    (hRange : ∀ t x η, ⟪m t x,η⟫_ℝ = 0 → ∃ v, Q.field t x v = η)
    (hFlow : ∀ t x, Q₁.field t x = (M t x).comp (Q.field t x))
    (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂liftMeasure period,
      (velocityDerivative period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) x +
        M t x.1 ((velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) x) +
        ((⟪m t x.1,(f t : CylinderL2 period E) x⟫_ℝ - 2*⟪m t x.1,
          M t x.1 ((velocity period S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 period E) x)⟫_ℝ) /
            ‖m t x.1‖^2) • m t x.1 = (f t : CylinderL2 period E) x := by
  filter_upwards [coordinate_equation_ae period S hS T hT Q Q₁ c hc hQ f a₀ t,
    velocity_ae period S hS T hT Q Q₁ c hc hQ f a₀ t,
    velocityDerivative_ae period S hS T hT Q Q₁ c hc hQ f a₀ t] with x he hv hd
  rw [hv,hd]
  exact physical_velocity_balance (Q.field t x.1) (Q₁.field t x.1) (M t x.1) (m t x.1)
    (hm t x.1) (hTangent t x.1) (hRange t x.1) (hFlow t x.1) _ _ _ he

end EulerSourceCylinderEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual source transverse solve preserves the angular zero mode constraint. -/

noncomputable section

namespace EulerSourceCylinderEquation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanCoefficients EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerLpCylinderRectangular EulerSourceForwardCoefficient EulerSourceCylinderForcing
  EulerSourceCylinderForward EulerCylinderAngleAverage
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (f : C(Icc (0 : ℝ) T,Supported P E S hS)) (a₀ : Supported P U S hS)

theorem projectedForcing_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0) (t : Icc (0 : ℝ) T) :
    average P (projectedForcing P S hS Q c hc hQ f t : CylinderL2 P U) = 0 := by
  change average P (fullOperatorMap P (sourceForcing Q c hc hQ t) (f t : CylinderL2 P E)) = 0
  rw [average_fullOperator, hf t, map_zero]

/-- The real Gram-projected Duhamel coordinate solution has zero angular mean. -/
theorem coordinates_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) = 0 :=
  solution_full_average_zero P S hS T hT (sourceGenerator Q Q₁ c hc hQ)
    (evolution P T hT Q Q₁ c hc hQ S hS)
    (projectedForcing P S hS Q c hc hQ f) a₀
    (projectedForcing_average_zero P S hS T Q c hc hQ f hf) ha₀ t

/-- Physical reconstruction by the true frame preserves the same zero mode. -/
theorem velocity_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (velocity P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P E) = 0 := by
  change average P (fullOperatorMap P (Q.field t)
    (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U)) = 0
  rw [average_fullOperator, coordinates_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
    map_zero]

theorem coordinateDerivative_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (coordinateDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) = 0 := by
  change average P (fullOperatorMap P (sourceGenerator Q Q₁ c hc hQ t)
      (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) +
    fullOperatorMap P (sourceForcing Q c hc hQ t) (f t : CylinderL2 P E)) = 0
  rw [map_add, average_fullOperator, average_fullOperator,
    coordinates_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ hf ha₀ t, hf t,
    map_zero, map_zero, add_zero]

/-- The actual within-time derivative also has zero mean, as follows from its equation. -/
theorem velocityDerivative_average_zero
    (hf : ∀ t, average P (f t : CylinderL2 P E) = 0)
    (ha₀ : average P (a₀ : CylinderL2 P U) = 0) (t : Icc (0 : ℝ) T) :
    average P (velocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P E) = 0 := by
  change average P (fullOperatorMap P (Q₁.field t)
      (coordinates P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U) +
    fullOperatorMap P (Q.field t)
      (coordinateDerivative P S hS T hT Q Q₁ c hc hQ f a₀ t : CylinderL2 P U)) = 0
  rw [map_add, average_fullOperator, average_fullOperator,
    coordinates_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
    coordinateDerivative_average_zero P S hS T hT Q Q₁ c hc hQ f a₀ hf ha₀ t,
    map_zero, map_zero, add_zero]

end EulerSourceCylinderEquation
end
end EulerChunkUnit


