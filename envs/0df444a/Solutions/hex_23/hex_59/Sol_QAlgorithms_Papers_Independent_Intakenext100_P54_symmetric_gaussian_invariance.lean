-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.symmetric_gaussian_invariance
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:38.538965+00:00
-- url     : https://prove2.me/submissions/2bece494-cfc0-47e5-a328-da1d433dc04c

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace SymmetricLaw
private abbrev V (D : ℕ) := EuclideanSpace ℂ (Fin D)
private abbrev J (D : ℕ) := (_i : Fin D) × Fin 2
private def basis (D : ℕ) := Pi.orthonormalBasis (fun _ : Fin D => Complex.orthonormalBasisOneI)
private def coords {D : ℕ} (z : V D) := ((basis D).repr z).ofLp
private def ix {D : ℕ} (j : J D) : Fin D × Bool := (j.1, finTwoEquiv j.2)
private theorem ix_inj (D : ℕ) : Function.Injective (@ix D) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨rfl,hb⟩ := Prod.mk.inj h
  have hab : a = b := finTwoEquiv.injective hb
  cases hab; rfl
private theorem coord_eq {D : ℕ} (z : V D) (j : J D) :
    coords z j = if (ix j).2 then (z j.1).im else (z j.1).re := by
  obtain ⟨i,k⟩ := j
  change (Complex.orthonormalBasisOneI.repr (z i)) k = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases k <;> rfl

theorem scaled_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : ℕ) (s : ℝ≥0) (G : Ω → V D) (hG : SymmetricGaussian μ D s G) :
    μ.map G = (stdGaussian (V D)).map (fun z => Real.sqrt ((s / (2*D) : ℝ≥0):ℝ) • z) := by
  let v := s / (2*D)
  let c := Real.sqrt (v:ℝ)
  let C := @coords D
  have hm : Measurable C := by unfold C coords; fun_prop
  have hinj : Function.Injective C := fun _ _ h => (basis D).repr.injective (WithLp.ofLp_injective 2 h)
  apply (hm.measurableEmbedding hinj).map_injective
  have std : (stdGaussian (V D)).map C = Measure.pi (fun _ : J D => gaussianReal 0 1) := by
    change ((stdGaussian (V D)).map (WithLp.ofLp ∘ (basis D).repr)) = _
    rw [← Measure.map_map (by fun_prop) (basis D).repr.continuous.measurable, stdGaussian_map,
      ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  obtain ⟨mg,ind,law⟩ := hG
  let X (j : J D) (w : Ω) := C (G w) j
  have mX (j : J D) : Measurable (X j) := (measurable_pi_apply j).comp (hm.comp mg)
  have hX : iIndepFun X μ := by
    simpa only [X,C,coord_eq,ix] using ind.precomp (ix_inj D)
  have laws (j : J D) : μ.map (X j) = gaussianReal 0 v := by
    simpa only [X,C,coord_eq,ix,v] using law (ix j)
  have prod := hX.map_fun_eq_pi_map (fun j => (mX j).aemeasurable)
  simp_rw [laws] at prod
  let scale (a : J D → ℝ) := fun i => c * a i
  have ms : Measurable scale := by unfold scale; fun_prop
  have one : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]; simp only [mul_zero,mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have joint := (measurePreserving_pi (fun _ : J D => gaussianReal 0 1)
    (fun _ => gaussianReal 0 v) (f := fun _ => (c * ·)) (fun _ => ⟨by fun_prop,one⟩)).map_eq
  rw [Measure.map_map hm mg, Measure.map_map hm (by fun_prop)]
  change μ.map (fun w i => X i w) = (stdGaussian (V D)).map (C ∘ fun z => c • z)
  rw [prod, ← joint, ← std, Measure.map_map ms hm]
  congr 1
  funext z i
  change c * ((basis D).repr z) i = ((basis D).repr (c • z)) i
  rw [map_smul]; rfl
end SymmetricLaw

private theorem second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : ℕ) (hd : 0 < D) (s : ℝ≥0) (G : Ω → EuclideanSpace ℂ (Fin D))
    (hG : SymmetricGaussian μ D s G) :
    Integrable (fun w => ‖G w‖^2) μ ∧ (∫ w, ‖G w‖^2 ∂μ) = s := by
  let v := s / (2 * D)
  let X (j : Fin D × Bool) (w : Ω) := if j.2 then (G w j.1).im else (G w j.1).re
  obtain ⟨mg,_,law⟩ := hG
  have mX (j) : Measurable (X j) := by unfold X; split <;> fun_prop
  have lp := memLp_id_gaussianReal (μ := 0) (v := v) 2
  have vi := variance_eq_sub (X := id) (μ := gaussianReal 0 v) lp
  rw [variance_id_gaussianReal] at vi
  have mean : (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = v := by
    change (v:ℝ) = (∫ x : ℝ, x^2 ∂gaussianReal 0 v) - (∫ x, x ∂gaussianReal 0 v)^2 at vi
    simpa [integral_id_gaussianReal] using vi.symm
  have hi (j) : Integrable (fun w => X j w ^2) μ := by
    apply (integrable_map_measure (g := fun x : ℝ => x^2) (by fun_prop) (mX j).aemeasurable).mp
    rw [show μ.map (X j) = gaussianReal 0 v from law j]
    exact lp.integrable_sq
  have he (j) : (∫ w, X j w ^2 ∂μ) = v := by
    rw [← mean, ← show μ.map (X j) = gaussianReal 0 v from law j, integral_map (mX j).aemeasurable (by fun_prop)]
  have energy : (fun w => ‖G w‖^2) = fun w => ∑ j, X j w ^2 := by
    funext w
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [Complex.sq_norm]
    simp [Fintype.sum_prod_type,X,Complex.normSq_apply,sq,add_comm]
  rw [energy]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp [he,v]
  field_simp

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : ℕ) (hD : 0 < D) (s : ℝ≥0) (_hs : 0 < s) (G : Ω → EuclideanSpace ℂ (Fin D))
    (hG : SymmetricGaussian μ D s G) :
    (∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      μ.map (fun w => act U.val (G w)) = μ.map G) ∧
    Integrable (fun w => ‖G w‖^2) μ ∧ (∫ w, ‖G w‖^2 ∂μ) = s := by
  refine ⟨?_,second_moment μ D hD s G hG⟩
  intro U
  let T := Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ)
  let A : unitary (EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) :=
    ⟨T U.val, Unitary.map_mem T U.property⟩
  let u := Unitary.linearIsometryEquiv A
  let g : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin D) :=
    { u.toLinearEquiv.restrictScalars ℝ with norm_map' := u.norm_map }
  let c := Real.sqrt ((s / (2*D) : ℝ≥0):ℝ)
  change μ.map (g ∘ G) = μ.map G
  rw [← Measure.map_map g.continuous.measurable hG.1, SymmetricLaw.scaled_law μ D s G hG,
    Measure.map_map g.continuous.measurable (by fun_prop)]
  change (stdGaussian _).map (g ∘ fun z => c • z) = _
  rw [show (g ∘ fun z => c • z) = (fun z => c • z) ∘ g by funext z; exact g.map_smul c z,
    ← Measure.map_map (by fun_prop) g.continuous.measurable, stdGaussian_map]
end
