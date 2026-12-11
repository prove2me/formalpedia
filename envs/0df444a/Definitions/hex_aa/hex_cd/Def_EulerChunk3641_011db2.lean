-- Prove2me | Definitions.hex_aa.hex_cd.Def_EulerChunk3641_011db2
-- name    : EulerChunk3641_011db2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:09:19.364801+00:00
-- url     : https://prove2.me/theorems/aacd845d-1aec-5349-bcf6-d7a52c146a32
-- title:
--   EulerChunk3641_011db2
-- statement:
--   EulerChunk3641_011db2 following staged handoff handoffs/euler/011db2/chunk_011db2.lean. Fresh narrowed replacement for burned EulerChunk3641_011db (job 20c4aa6e ERROR 300s timeout); single import Definitions.Def_EulerChunk3641_011da (predecessor PUBLISHED tid fc0a6d62), all 18 Mathlib imports dropped resolving transitively; sandbox EXIT0 + lake build with successor probe EXIT0.
-- source:
--   Local v4.33.1 port; see handoffs/euler/011db2/chunk_011db2.lean (gate run138).

import Definitions.hex_fc.hex_0a.Def_EulerChunk3641_011da

section EulerChunkUnit

/-!
# Algebra of literal smooth square-integrable spatial fields

All jets below remain actual Fréchet derivatives. The operations preserve
their genuine L² classes and continuity in an external parameter.
-/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory ContinuousLinearMap EulerSmoothLimit Filter
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def jetPostcompose (L : V →L[ℝ] W) (n : ℕ) :
    (Space [×n]→L[ℝ] V) →L[ℝ] (Space [×n]→L[ℝ] W) :=
  compContinuousMultilinearMapL ℝ (fun _ : Fin n => Space) V W L

def mapField (L : V →L[ℝ] W) (A : SmoothL2Field V) : SmoothL2Field W where
  field := L ∘ A.field
  smooth := L.contDiff.comp A.smooth
  integrable n := (jetPostcompose L n).comp_memLp' (A.integrable n) |>.ae_eq
    (Eventually.of_forall (fun _x => (L.iteratedFDeriv_comp_left A.smooth.contDiffAt ENat.LEInfty.out).symm))

@[simp] theorem mapField_field (L : V →L[ℝ] W) (A : SmoothL2Field V) (_x : Space) :
    (mapField L A).field _x = L (A.field _x) := rfl

theorem toLp_mapField (L : V →L[ℝ] W) (A : SmoothL2Field V) :
    (mapField L A).toLp = L.compLpL 2 volume A.toLp := by
  apply Lp.ext
  filter_upwards [(mapField L A).toLp_ae, L.coeFn_compLpL A.toLp, A.toLp_ae] with x h₁ h₂ h₃
  exact h₁.trans ((congrArg L h₃).symm.trans h₂.symm)

theorem jetLp_mapField (L : V →L[ℝ] W) (A : SmoothL2Field V) (n : ℕ) :
    (mapField L A).jetLp n = (jetPostcompose L n).compLpL 2 volume (A.jetLp n) := by
  apply Lp.ext
  filter_upwards [(mapField L A).jetLp_ae n, (jetPostcompose L n).coeFn_compLpL (A.jetLp n),
    A.jetLp_ae n] with x h₁ h₂ h₃
  exact h₁.trans ((L.iteratedFDeriv_comp_left (x := x) A.smooth.contDiffAt ENat.LEInfty.out).trans
    ((congrArg (jetPostcompose L n) h₃).symm.trans h₂.symm))

def addField (A B : SmoothL2Field V) : SmoothL2Field V where
  field := A.field+B.field
  smooth := A.smooth.add B.smooth
  integrable n := ((A.integrable n).add (B.integrable n)).ae_eq
    (Eventually.of_forall (fun x => (iteratedFDeriv_add_apply (i := n) (x := x)
      (A.smooth.contDiffAt.of_le ENat.LEInfty.out) (B.smooth.contDiffAt.of_le ENat.LEInfty.out)).symm))

@[simp] theorem addField_field (A B : SmoothL2Field V) (x : Space) :
    (addField A B).field x = A.field x+B.field x := rfl

theorem toLp_addField (A B : SmoothL2Field V) : (addField A B).toLp = A.toLp+B.toLp := by
  apply Lp.ext
  filter_upwards [(addField A B).toLp_ae, A.toLp_ae, B.toLp_ae,
    Lp.coeFn_add A.toLp B.toLp] with x h₁ h₂ h₃ h₄
  exact h₁.trans ((congrArg₂ (fun v w : V => v+w) h₂ h₃).symm.trans h₄.symm)

theorem jetLp_addField (A B : SmoothL2Field V) (n : ℕ) :
    (addField A B).jetLp n = A.jetLp n+B.jetLp n := by
  apply Lp.ext
  filter_upwards [(addField A B).jetLp_ae n, A.jetLp_ae n, B.jetLp_ae n,
    Lp.coeFn_add (A.jetLp n) (B.jetLp n)] with x h₁ h₂ h₃ h₄
  have hd := iteratedFDeriv_add_apply (i := n) (x := x)
    (A.smooth.contDiffAt.of_le ENat.LEInfty.out) (B.smooth.contDiffAt.of_le ENat.LEInfty.out)
  exact h₁.trans (hd.trans ((congrArg₂ (fun u v : Space [×n]→L[ℝ] V => u+v) h₂ h₃).symm.trans h₄.symm))

def zeroField : SmoothL2Field V where
  field := 0
  smooth := contDiff_const
  integrable n := by
    rw [iteratedFDeriv_zero]
    exact MemLp.zero

theorem jetLp_derivative (A : SmoothL2Field V) (n : ℕ) :
    A.derivative.jetLp n =
      (continuousMultilinearCurryRightEquiv' ℝ n Space V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (A.jetLp (n+1)) := by
  let L : (Space [×(n+1)]→L[ℝ] V) →L[ℝ] (Space [×n]→L[ℝ] (Space →L[ℝ] V)) :=
    (continuousMultilinearCurryRightEquiv' ℝ n Space V).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [A.derivative.jetLp_ae n,
    ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ)
      (E := Space [×(n+1)]→L[ℝ] V) (F := Space [×n]→L[ℝ] (Space →L[ℝ] V))
      (σ := RingHom.id ℝ) L (A.jetLp (n+1)),
    A.jetLp_ae (n+1)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, iteratedFDeriv_succ_eq_comp_right]
  exact ((continuousMultilinearCurryRightEquiv' ℝ n Space V).apply_symm_apply _).symm

def directionalField (A : SmoothL2Field V) (v : Space) : SmoothL2Field V :=
  mapField (ContinuousLinearMap.apply ℝ V v) A.derivative

@[simp] theorem directionalField_field (A : SmoothL2Field V) (v x : Space) :
    (directionalField A v).field x = fderiv ℝ A.field x v := rfl

theorem toLp_eq_jet_zero (A : SmoothL2Field V) :
    A.toLp = (continuousMultilinearCurryFin0 ℝ Space V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (A.jetLp 0) := by
  let L := (continuousMultilinearCurryFin0 ℝ Space V).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [A.toLp_ae, L.coeFn_compLpL (A.jetLp 0), A.jetLp_ae 0] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, iteratedFDeriv_zero_eq_comp]
  exact ((continuousMultilinearCurryFin0 ℝ Space V).apply_symm_apply _).symm

variable {K : Type*} [TopologicalSpace K]

theorem continuous_toLp (A : K → SmoothL2Field V)
    (hA : Continuous (fun t => (A t).jetLp 0)) : Continuous (fun t => (A t).toLp) := by
  have he : (fun t => (A t).toLp) =
      fun t => (continuousMultilinearCurryFin0 ℝ Space V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume ((A t).jetLp 0) := funext (fun t => toLp_eq_jet_zero (A t))
  rw [he]
  exact ContinuousLinearMap.continuous _ |>.comp hA

theorem continuous_jetLp_mapField (L : V →L[ℝ] W) (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t => (mapField L (A t)).jetLp n) := by
  have he : (fun t => (mapField L (A t)).jetLp n) =
      fun t => (jetPostcompose L n).compLpL 2 volume ((A t).jetLp n) :=
    funext (fun t => jetLp_mapField L (A t) n)
  rw [he]
  exact ContinuousLinearMap.continuous _ |>.comp (hA n)

theorem continuous_jetLp_addField (A B : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n))
    (hB : ∀ n, Continuous (fun t => (B t).jetLp n)) (n : ℕ) :
    Continuous (fun t => (addField (A t) (B t)).jetLp n) := by
  have he : (fun t => (addField (A t) (B t)).jetLp n) =
      (fun t => (A t).jetLp n)+(fun t => (B t).jetLp n) :=
    funext (fun t => jetLp_addField (A t) (B t) n)
  rw [he]
  exact (hA n).add (hB n)

theorem continuous_jetLp_derivative (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t => (A t).derivative.jetLp n) := by
  have he : (fun t => (A t).derivative.jetLp n) =
      fun t => (continuousMultilinearCurryRightEquiv' ℝ n Space V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume ((A t).jetLp (n+1)) := funext (fun t => jetLp_derivative (A t) n)
  rw [he]
  exact ContinuousLinearMap.continuous _ |>.comp (hA (n+1))

theorem continuous_jetLp_directionalField (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) (v : Space) (n : ℕ) :
    Continuous (fun t => (directionalField (A t) v).jetLp n) :=
  continuous_jetLp_mapField (ContinuousLinearMap.apply ℝ V v) (fun t => (A t).derivative)
    (continuous_jetLp_derivative A hA) n

end EulerLpTranslation.SmoothL2Field
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Literal smooth L² fields from the actual solved translation orbit

All full spatial derivative tensors of the canonical representative are in
L². Their L² classes are reconstructed from the finitely many genuine strong
coordinate derivatives. A smooth orbit of a continuous-time path supplies
continuity of every tensor jet in time.
-/

noncomputable section

namespace EulerMeanSmoothRepresentative

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanClassicalWordBounds EulerParameterWordGevrey EulerLpFiniteTensor
  EulerMeanTimeContinuousTranslation
open scoped ContDiff

/-- The literal tensor-valued L² field assembled from actual strong derivatives. -/
def orbitTensorLp (u : L2) (n : ℕ) : Lp (Space [×n]→L[ℝ] Space) 2 (volume : Measure Space) :=
  tensorLpReassembly (volume : Measure Space) n (fun w => ordinaryWord direction u w)

theorem orbitTensorLp_ae (u : L2) (hu : SmoothOrbit u) (n : ℕ) :
    (orbitTensorLp u n : Space → (Space [×n]→L[ℝ] Space)) =ᵐ[volume]
      iteratedFDeriv ℝ n (representative u hu) := by
  apply tensorLpReassembly_eq_ae
  intro w
  exact ordinaryWord_ae direction u hu w

/-- Integrability of full tensors is proved, rather than added as an output hypothesis. -/
theorem representative_iteratedFDeriv_memLp (u : L2) (hu : SmoothOrbit u) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (representative u hu)) 2 (volume : Measure Space) :=
  (Lp.memLp (orbitTensorLp u n)).ae_eq (orbitTensorLp_ae u hu n)

/-- A smooth translation orbit produces a genuine smooth spatial L² field. -/
def smoothL2Field (u : L2) (hu : SmoothOrbit u) : EulerLpTranslation.SmoothL2Field Space where
  field := representative u hu
  smooth := representative_smooth u hu
  integrable := representative_iteratedFDeriv_memLp u hu

@[simp] theorem smoothL2Field_field (u : L2) (hu : SmoothOrbit u) (x : Space) :
    (smoothL2Field u hu).field x = representative u hu x := rfl

@[simp] theorem smoothL2Field_toLp (u : L2) (hu : SmoothOrbit u) :
    (smoothL2Field u hu).toLp = u := by
  apply Lp.ext
  exact (smoothL2Field u hu).toLp_ae.trans (representative_ae u hu).symm

@[simp] theorem smoothL2Field_jetLp (u : L2) (hu : SmoothOrbit u) (n : ℕ) :
    (smoothL2Field u hu).jetLp n = orbitTensorLp u n := by
  apply Lp.ext
  exact ((smoothL2Field u hu).jetLp_ae n).trans (orbitTensorLp_ae u hu n).symm

/-- A finite coordinate family is all that the qualitative tensor reconstruction uses. -/
theorem orbitTensorLp_continuous {K : Type*} [TopologicalSpace K]
    (u : K → L2) (n : ℕ)
    (h : ∀ w : Fin n → Fin 3, Continuous (fun t => ordinaryWord direction (u t) w)) :
    Continuous (fun t => orbitTensorLp (u t) n) :=
  (tensorLpReassembly (V := Space) (volume : Measure Space) n).continuous.comp (continuous_pi h)

/-- Every literal tensor jet of the reconstructed path is continuous in L². -/
theorem smoothL2Field_path_jet_continuous (T : ℝ)
    (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p)) (n : ℕ) :
    Continuous (fun t => (smoothL2Field (p t) (pathTranslation_evaluation_contDiff T p hp t)).jetLp n) := by
  simp only [smoothL2Field_jetLp]
  apply orbitTensorLp_continuous
  intro w
  let q : C(Icc (0 : ℝ) T,L2) :=
    iteratedFDeriv ℝ n (fun a : Space => pathTranslation T a p) 0 (fun i => direction (w i))
  have he : (fun t => ordinaryWord direction (p t) w) = q := by
    funext t
    unfold ordinaryWord wordDerivative
    rw [path_orbit_tensor_evaluation T p hp]
    rfl
  rw [he]
  exact q.continuous

end EulerMeanSmoothRepresentative
end
end EulerChunkUnit

section EulerChunkUnit

/-! The ordinary curl as a bounded antisymmetrization of actual L² gradient tensors. -/

noncomputable section

namespace EulerMeanCurlTensor

open MeasureTheory EulerSmoothLimit EulerVectorCalculus EulerMeanSolenoidal
  EulerMeanCutoffCurl EulerMeanGradientTest EulerMeanBoundary
open scoped ContDiff ENNReal NNReal

def coordinateInsertion (i j : Fin 3) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

theorem coordinateInsertion_norm_le (i j : Fin 3) : ‖coordinateInsertion i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa [coordinateInsertion, ContinuousLinearMap.smulRight_apply, norm_smul] using PiLp.norm_apply_le v j

def coordinateL2 (i j : Fin 3) : L2 →L[ℝ] L2 :=
  (coordinateInsertion i j).compLpL 2 volume

theorem coordinateL2_ae (i j : Fin 3) (u : L2) :
    coordinateL2 i j u =ᵐ[volume] fun x => (u x j) • EuclideanSpace.single i 1 :=
  (coordinateInsertion i j).coeFn_compLpL (p := 2) (μ := volume) u

theorem coordinateL2_apply_norm_le (i j : Fin 3) (u : L2) : ‖coordinateL2 i j u‖ ≤ ‖u‖ := by
  refine ((coordinateInsertion i j).norm_compLp_le u).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (coordinateInsertion_norm_le i j) (norm_nonneg u)

/-- Each output component is the difference of the two off-diagonal derivative entries. -/
def curlTensor : GradientTensor →L[ℝ] L2 :=
  ∑ i : Fin 3,
    ((coordinateL2 i (i+2)).comp (PiLp.proj 2 (fun _ : Fin 3 => L2) (i+1)) -
      (coordinateL2 i (i+1)).comp (PiLp.proj 2 (fun _ : Fin 3 => L2) (i+2)))

theorem curlTensor_apply (G : GradientTensor) :
    curlTensor G = ∑ i : Fin 3,
      (coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))) := by
  simp [curlTensor]

/-- A fixed universal contraction bound; sharpness is not needed for localization. -/
theorem curlTensor_norm_le (G : GradientTensor) : ‖curlTensor G‖ ≤ 6 * ‖G‖ := by
  rw [curlTensor_apply]
  calc
    _ ≤ ∑ i : Fin 3, ‖coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, 2 * ‖G‖ := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := (coordinateL2_apply_norm_le i (i+2) (G (i+1))).trans (PiLp.norm_apply_le G (i+1))
      have h2 := (coordinateL2_apply_norm_le i (i+1) (G (i+2))).trans (PiLp.norm_apply_le G (i+2))
      exact (norm_sub_le _ _).trans (by linarith)
    _ = 6 * ‖G‖ := by simp; ring

theorem curlTensor_ae (G : GradientTensor) :
    curlTensor G =ᵐ[volume] fun x => WithLp.toLp 2 (fun i : Fin 3 =>
      (G (i+1) x) (i+2) - (G (i+2) x) (i+1)) := by
  rw [curlTensor_apply]
  have hpart (i : Fin 3) :
      (coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))) =ᵐ[volume]
        fun x => ((G (i+1) x) (i+2) - (G (i+2) x) (i+1)) • EuclideanSpace.single i 1 := by
    filter_upwards [Lp.coeFn_sub (coordinateL2 i (i+2) (G (i+1)))
      (coordinateL2 i (i+1) (G (i+2))), coordinateL2_ae i (i+2) (G (i+1)),
      coordinateL2_ae i (i+1) (G (i+2))] with x hs h1 h2
    simp only [Pi.sub_apply] at hs
    rw [hs, h1, h2, sub_smul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin 3 => coordinateL2 i (i+2) (G (i+1)) - coordinateL2 i (i+1) (G (i+2))),
    ae_all_iff.mpr hpart] with x hs hp
  simp only [Finset.sum_apply] at hs
  rw [hs]
  simp_rw [hp]
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- On genuine test gradients the tensor operator is exactly the ordinary classical curl. -/
theorem curlTensor_test_ae (f : Test) :
    curlTensor (testGradient f) =ᵐ[volume] vectorCurl (f : Space → Space) := by
  filter_upwards [curlTensor_ae (testGradient f),
    ae_all_iff.mpr (fun i => derivativeColumn_ae f i)] with x hc hd
  rw [hc, vectorCurl_eq_matrix _ x ((f.smooth.differentiable (by simp)).differentiableAt)]
  ext i
  change (derivativeColumn f (i+1) x) (i+2) - (derivativeColumn f (i+2) x) (i+1) = _
  rw [hd, hd]
  rfl

/-- The source's field `w`, formed directly from the weak potential's gradient tensor. -/
def harmonicPart (χ : Cutoff) (z : L2) : L2 :=
  curlTensor (weakPotential χ z : GradientTensor)

theorem harmonicPart_norm_le (χ : Cutoff) (z : L2) :
    ‖harmonicPart χ z‖ ≤ 6 * ‖weakPotential χ z‖ :=
  curlTensor_norm_le (weakPotential χ z : GradientTensor)

end EulerMeanCurlTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Local energy identities for the harmonic part of the mean inverse

The mean inverse requires an interior L² estimate for a genuinely harmonic
field. This file starts that argument with the classical localized energy
identity, proved by ordinary-space integration by parts. No interior estimate
or mean-value formula is assumed.
-/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
open scoped ContDiff

theorem gradient_mul {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (f * g) x =
      g x • gradient f x + f x • gradient g x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem localized_gradient_identity (η h : Space → ℝ)
    (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h) (x : Space) :
    ‖gradient (η * h) x‖ ^ 2 =
      ⟪gradient (η * (η * h)) x, gradient h x⟫_ℝ +
        h x ^ 2 * ‖gradient η x‖ ^ 2 := by
  have hdη : DifferentiableAt ℝ η x := (hη.differentiable (by simp)).differentiableAt
  have hdh : DifferentiableAt ℝ h x := (hh.differentiable (by simp)).differentiableAt
  rw [← real_inner_self_eq_norm_sq,
    gradient_mul hdη hdh, gradient_mul hdη (hdη.mul hdh), gradient_mul hdη hdh]
  simp only [Pi.mul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [real_inner_comm (gradient h x) (gradient η x)]
  ring

/-- Exact localized Dirichlet-energy identity for a classical harmonic scalar. -/
theorem caccioppoli_identity (η h : Space → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, divergence (gradient h) x = 0) :
    (∫ x, ‖gradient (η * h) x‖ ^ 2) =
      ∫ x, h x ^ 2 * ‖gradient η x‖ ^ 2 := by
  have hcProduct : HasCompactSupport (η * h) := hcη.mul_right (f' := h)
  have hcGradient : HasCompactSupport (gradient (η * h)) := compactSupport_gradient hcProduct
  have hcGradientη : HasCompactSupport (gradient η) := compactSupport_gradient hcη
  have hcSquaredη : HasCompactSupport (fun x => ‖gradient η x‖ ^ 2) :=
    hcGradientη.comp_left (g := fun v : Space => ‖v‖ ^ 2) (by simp)
  have hcompactA : HasCompactSupport (fun x => ‖gradient (η * h) x‖ ^ 2) :=
    hcGradient.comp_left (g := fun v : Space => ‖v‖ ^ 2) (by simp)
  have hcompactC : HasCompactSupport (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2) :=
    hcSquaredη.mul_left (f := fun x => h x ^ 2)
  have hA : Integrable (fun x => ‖gradient (η * h) x‖ ^ 2) :=
    ((contDiff_gradient (hη.mul hh)).continuous.norm.pow 2).integrable_of_hasCompactSupport hcompactA
  have hC : Integrable (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2) :=
    ((hh.continuous.pow 2).mul ((contDiff_gradient hη).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      hcompactC
  have hcTest : HasCompactSupport (η * (η * h)) := hcη.mul_right (f' := η * h)
  have hip := gradient_test_integration_by_parts (gradient h) (contDiff_gradient hh)
    (η * (η * h)) hcTest (hη.mul (hη.mul hh))
  have hzero (x : Space) : η x * (η x * h x) * divergence (gradient h) x = 0 := by
    by_cases hx : x ∈ tsupport η
    · rw [hharmonic x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      ring
  simp only [Pi.mul_apply] at hip
  simp_rw [hzero] at hip
  simp only [integral_zero, neg_zero] at hip
  have hrewrite : (fun x =>
      ⟪gradient (η * (η * h)) x, gradient h x⟫_ℝ) =
      (fun x => ‖gradient (η * h) x‖ ^ 2 - h x ^ 2 * ‖gradient η x‖ ^ 2) := by
    funext x
    linarith [localized_gradient_identity η h hη hh x]
  rw [hrewrite, integral_sub hA hC] at hip
  exact sub_eq_zero.mp hip

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Canonical Laplacian and the quantitative local harmonic energy bound. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal
open scoped ContDiff

theorem gradient_coordinate (f : Space → ℝ) (x : Space) (i : Fin 3) :
    gradient f x i = partialDerivative f i x := by
  simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, partialDerivative]
    using (inner_gradient_left (f := f) (x := x) (y := EuclideanSpace.single i 1))

theorem laplacian_eq_coordinate_sum (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space) :
    Δ f x = ∑ i : Fin 3, partialDerivative (partialDerivative f i) i x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, partialDerivative]
  change _ = (fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x)
    (EuclideanSpace.single i 1)
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

/-- The Laplacian used in the harmonic argument is the canonical one. -/
theorem divergence_gradient_eq_laplacian (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space) :
    divergence (gradient f) x = Δ f x := by
  rw [divergence_eq_coordinate_sum, laplacian_eq_coordinate_sum f hf x]
  apply Finset.sum_congr rfl
  intro i _
  rw [← fderiv_coordinate (gradient f) x
    (((contDiff_gradient hf).differentiable (by simp)).differentiableAt) i]
  have heq : (fun y => gradient f y i) = partialDerivative f i :=
    funext fun y => gradient_coordinate f y i
  rw [heq]
  rfl

theorem caccioppoli_identity_of_laplacian (η h : Space → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0) :
    (∫ x, ‖gradient (η * h) x‖ ^ 2) = ∫ x, h x ^ 2 * ‖gradient η x‖ ^ 2 :=
  caccioppoli_identity η h hcη hη hh
    (fun x hx => (divergence_gradient_eq_laplacian h hh x).trans (hharmonic x hx))

private theorem norm_sub_sq_le_twice (a b : Space) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hab := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The usual Caccioppoli inequality, with an explicit universal constant. -/
theorem caccioppoli_bound (η h : Space → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0) :
    (∫ x, η x ^ 2 * ‖gradient h x‖ ^ 2) ≤
      4 * ∫ x, h x ^ 2 * ‖gradient η x‖ ^ 2 := by
  have hcProduct : HasCompactSupport (η * h) := hcη.mul_right (f' := h)
  have hcA : HasCompactSupport (fun x => ‖gradient (η * h) x‖ ^ 2) :=
    (compactSupport_gradient hcProduct).comp_left (g := fun v : Space => ‖v‖ ^ 2) (by simp)
  have hcC : HasCompactSupport (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2) :=
    ((compactSupport_gradient hcη).comp_left (g := fun v : Space => ‖v‖ ^ 2) (by simp)).mul_left
      (f := fun x => h x ^ 2)
  have hcD : HasCompactSupport (fun x => η x ^ 2 * ‖gradient h x‖ ^ 2) :=
    (hcη.comp_left (g := fun s : ℝ => s ^ 2) (by simp)).mul_right
      (f' := fun x => ‖gradient h x‖ ^ 2)
  have hA : Integrable (fun x => ‖gradient (η * h) x‖ ^ 2) :=
    ((contDiff_gradient (hη.mul hh)).continuous.norm.pow 2).integrable_of_hasCompactSupport hcA
  have hC : Integrable (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2) :=
    ((hh.continuous.pow 2).mul ((contDiff_gradient hη).continuous.norm.pow 2)).integrable_of_hasCompactSupport hcC
  have hD : Integrable (fun x => η x ^ 2 * ‖gradient h x‖ ^ 2) :=
    ((hη.continuous.pow 2).mul ((contDiff_gradient hh).continuous.norm.pow 2)).integrable_of_hasCompactSupport hcD
  have hpoint (x : Space) : η x ^ 2 * ‖gradient h x‖ ^ 2 ≤
      2 * ‖gradient (η * h) x‖ ^ 2 + 2 * (h x ^ 2 * ‖gradient η x‖ ^ 2) := by
    have heq : η x • gradient h x = gradient (η * h) x - h x • gradient η x := by
      rw [gradient_mul ((hη.differentiable (by simp)).differentiableAt)
        ((hh.differentiable (by simp)).differentiableAt)]
      abel
    have hnorm := norm_sub_sq_le_twice (gradient (η * h) x) (h x • gradient η x)
    rw [← heq] at hnorm
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hnorm
  have hint := integral_mono hD ((hA.const_mul 2).add (hC.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hint
  rw [integral_add (hA.const_mul 2) (hC.const_mul 2), integral_const_mul,
    integral_const_mul, caccioppoli_identity_of_laplacian η h hcη hη hh hharmonic] at hint
  linarith

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Harmonicity of actual coordinate derivatives on an open subset of R³. -/

noncomputable section

namespace EulerMeanHarmonic

open InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff Topology

theorem partialDerivative_sum (f : Fin 3 → Space → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (j : Fin 3) (x : Space) :
    partialDerivative (fun y => ∑ i : Fin 3, f i y) j x =
      ∑ i : Fin 3, partialDerivative (f i) j x := by
  unfold partialDerivative
  rw [(HasFDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    (((hf i).differentiable (by simp)).differentiableAt).hasFDerivAt)).fderiv]
  simp

theorem laplacian_partialDerivative (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (x : Space) :
    Δ (partialDerivative f i) x = partialDerivative (Δ f) i x := by
  have hsum : Δ f = fun y => ∑ j : Fin 3, partialDerivative (partialDerivative f j) j y :=
    funext fun y => laplacian_eq_coordinate_sum f hf y
  rw [laplacian_eq_coordinate_sum _ (contDiff_partialDerivative f hf i) x, hsum,
    partialDerivative_sum _ (fun j => contDiff_partialDerivative _
      (contDiff_partialDerivative f hf j) j)]
  apply Finset.sum_congr rfl
  intro j _
  have heq : partialDerivative (partialDerivative f i) j =
      partialDerivative (partialDerivative f j) i :=
    funext fun y => partialDerivative_comm f (hf.of_le ENat.LEInfty.out) i j y
  rw [heq]
  exact partialDerivative_comm (partialDerivative f j)
    ((contDiff_partialDerivative f hf j).of_le ENat.LEInfty.out) i j x

/-- Differentiating a harmonic function preserves harmonicity on the same open set. -/
theorem partialDerivative_harmonic_on (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (U : Set Space) (hU : IsOpen U) (hh : ∀ x ∈ U, Δ f x = 0) (i : Fin 3) :
    ∀ x ∈ U, Δ (partialDerivative f i) x = 0 := by
  intro x hx
  rw [laplacian_partialDerivative f hf i x]
  have heq : Δ f =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hh y hy
  unfold partialDerivative
  rw [heq.fderiv_eq]
  simp

def wordDerivative : List (Fin 3) → (Space → ℝ) → Space → ℝ
  | [], f => f
  | i :: word, f => partialDerivative (wordDerivative word f) i

theorem wordDerivative_smooth (word : List (Fin 3)) (f : Space → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wordDerivative word f) := by
  induction word with
  | nil => exact hf
  | cons i word ih => exact contDiff_partialDerivative _ ih i

theorem wordDerivative_harmonic_on (word : List (Fin 3)) (f : Space → ℝ)
    (hf : ContDiff ℝ ∞ f) (U : Set Space) (hU : IsOpen U)
    (hh : ∀ x ∈ U, Δ f x = 0) : ∀ x ∈ U, Δ (wordDerivative word f) x = 0 := by
  induction word with
  | nil => exact hh
  | cons i word ih =>
    exact partialDerivative_harmonic_on _ (wordDerivative_smooth word f hf) U hU ih i

end EulerMeanHarmonic
end
end EulerChunkUnit


