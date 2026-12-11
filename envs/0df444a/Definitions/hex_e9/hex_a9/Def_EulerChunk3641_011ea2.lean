-- Prove2me | Definitions.hex_e9.hex_a9.Def_EulerChunk3641_011ea2
-- name    : EulerChunk3641_011ea2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:12:05.164142+00:00
-- url     : https://prove2.me/theorems/e9a916cc-1fc3-5447-a9a3-0bef5a973359
-- title:
--   EulerChunk3641_011ea2
-- statement:
--   EulerChunk3641_011ea2 following restaged handoff handoffs/euler/011ea2/chunk_011ea2.lean. Euler chunk 011ea restaged with sole import Definitions.Def_EulerChunk3641_011db2 (predecessor PUBLISHED tid aacd845d, job 7168284a); body byte-identical to staged 011ea after the import block, replacing the burned Def_EulerChunk3641_011db import (job 20c4aa6e ERROR 300s timeout). Verified by gate rebuild EXIT0 against the 011db2 olean in sandbox.
-- source:
--   Local v4.33.1 port; see handoffs/euler/011ea2/chunk_011ea2.lean (gate run139 restage).

import Definitions.hex_aa.hex_cd.Def_EulerChunk3641_011db2

section EulerChunkUnit

/-! Ordinary smooth vector-calculus identities with the canonical Mathlib Laplacian. -/

noncomputable section

namespace EulerMeanVectorIdentities

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest EulerMeanHarmonic
open scoped ContDiff

def vectorPartial (f : Space → Space) (i : Fin 3) (x : Space) : Space :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem vectorPartial_smooth (f : Space → Space) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (vectorPartial f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem vectorPartial_compact (f : Space → Space) (hc : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (vectorPartial f i) := hc.fderiv_apply ℝ (EuclideanSpace.single i 1)

theorem vectorPartial_apply (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (x : Space) :
    vectorPartial f i x j = partialDerivative (fun y => f y j) i x :=
  (fderiv_coordinate f x ((hf.differentiable (by simp)).differentiableAt)
    j (EuclideanSpace.single i 1)).symm

theorem vector_laplacian_coordinate (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (x : Space) (i : Fin 3) :
    (Δ f x) i = Δ (fun y => f y i) x := by
  have h2 : ContDiffAt ℝ 2 f x := (hf.of_le ENat.LEInfty.out).contDiffAt
  exact (h2.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)).symm

theorem vector_laplacian_eq_sum (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    Δ f = fun x => ∑ i : Fin 3, vectorPartial (vectorPartial f i) i x := by
  funext x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vectorPartial]
  change _ = (fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x)
    (EuclideanSpace.single i 1)
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

theorem vector_laplacian_smooth (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  rw [vector_laplacian_eq_sum f hf]
  exact ContDiff.sum (fun i _ => vectorPartial_smooth _ (vectorPartial_smooth f hf i) i)

theorem vector_laplacian_compact (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : HasCompactSupport (Δ f) := by
  rw [vector_laplacian_eq_sum f hf]
  simp only [Fin.sum_univ_three]
  exact ((vectorPartial_compact _ (vectorPartial_compact f hc 0) 0).add
    (vectorPartial_compact _ (vectorPartial_compact f hc 1) 1)).add
    (vectorPartial_compact _ (vectorPartial_compact f hc 2) 2)

theorem vectorCurl_smooth (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vectorCurl f) := contDiff_curl _ ((contDiff_piLp 2).mp hf)

theorem vectorCurl_support (f : Space → Space) : tsupport (vectorCurl f) ⊆ tsupport f :=
  tsupport_curl_subset _ _ (isClosed_tsupport f)
    (fun i => tsupport_comp_subset (g := fun v : Space => v i) rfl f)

theorem vectorCurl_compact (f : Space → Space) (hc : HasCompactSupport f) :
    HasCompactSupport (vectorCurl f) := hc.of_isClosed_subset
      (isClosed_tsupport _) (vectorCurl_support f)

def curlTest (f : Test) : Test :=
  ⟨vectorCurl (f : Space → Space), vectorCurl_smooth f f.smooth, vectorCurl_compact f f.compact⟩

def laplacianTest (f : Test) : Test :=
  ⟨Δ (f : Space → Space), vector_laplacian_smooth f f.smooth,
    vector_laplacian_compact f f.smooth f.compact⟩

theorem divergence_coordinate_sum (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    divergence f = fun x => ∑ i : Fin 3, partialDerivative (fun y => f y i) i x := by
  funext x
  rw [divergence_eq_coordinate_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (fderiv_coordinate f x ((hf.differentiable (by simp)).differentiableAt)
    i (EuclideanSpace.single i 1)).symm

theorem divergence_smooth (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (divergence f) := by
  rw [divergence_coordinate_sum f hf]
  exact ContDiff.sum (fun i _ => contDiff_partialDerivative _ ((contDiff_piLp 2).mp hf i) i)

theorem partialDerivative_sub (f g : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) :
    partialDerivative (fun y => f y - g y) i x = partialDerivative f i x - partialDerivative g i x := by
  unfold partialDerivative
  rw [fderiv_fun_sub ((hf.differentiable (by simp)).differentiableAt)
    ((hg.differentiable (by simp)).differentiableAt)]
  rfl

/-- The classical curl-curl identity, with genuine Fréchet derivatives and canonical Laplacian. -/
theorem vectorCurl_vectorCurl (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    vectorCurl (vectorCurl f) = gradient (divergence f) - Δ f := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y => f y i) := (contDiff_piLp 2).mp hf i
  have hsub (a b c d e : Fin 3) (x : Space) :
      partialDerivative (fun y => partialDerivative (fun z => f z a) b y -
        partialDerivative (fun z => f z c) d y) e x =
      partialDerivative (partialDerivative (fun z => f z a) b) e x -
        partialDerivative (partialDerivative (fun z => f z c) d) e x :=
    partialDerivative_sub _ _ (contDiff_partialDerivative _ (hc a) b)
      (contDiff_partialDerivative _ (hc c) d) e x
  have hcomm (a i j : Fin 3) (x : Space) :
      partialDerivative (partialDerivative (fun z => f z a) i) j x =
        partialDerivative (partialDerivative (fun z => f z a) j) i x :=
    partialDerivative_comm _ ((hc a).of_le ENat.LEInfty.out) i j x
  funext x
  let d (a i j : Fin 3) := partialDerivative (partialDerivative (fun z => f z a) i) j x
  ext i
  simp only [Pi.sub_apply, PiLp.sub_apply, gradient_coordinate, vector_laplacian_coordinate f hf,
    divergence_coordinate_sum f hf,
    partialDerivative_sum _ (fun j => contDiff_partialDerivative _ (hc j) j),
    laplacian_eq_coordinate_sum _ (hc i), vectorCurl, curl_apply, hsub]
  fin_cases i
  · norm_num [Fin.sum_univ_three, Fin.add_def]
    change d 1 0 1 - d 0 1 1 - (d 0 2 2 - d 2 0 2) =
      d 0 0 0 + d 1 1 0 + d 2 2 0 - (d 0 0 0 + d 0 1 1 + d 0 2 2)
    have h₁ : d 1 0 1 = d 1 1 0 := hcomm 1 0 1 x
    have h₂ : d 2 0 2 = d 2 2 0 := hcomm 2 0 2 x
    linarith
  · norm_num [Fin.sum_univ_three, Fin.add_def]
    change d 2 1 2 - d 1 2 2 - (d 1 0 0 - d 0 1 0) =
      d 0 0 1 + d 1 1 1 + d 2 2 1 - (d 1 0 0 + d 1 1 1 + d 1 2 2)
    have h₁ : d 0 1 0 = d 0 0 1 := hcomm 0 1 0 x
    have h₂ : d 2 1 2 = d 2 2 1 := hcomm 2 1 2 x
    linarith
  · norm_num [Fin.sum_univ_three, Fin.add_def]
    change d 0 2 0 - d 2 0 0 - (d 2 1 1 - d 1 2 1) =
      d 0 0 2 + d 1 1 2 + d 2 2 2 - (d 2 0 0 + d 2 1 1 + d 2 2 2)
    have h₁ : d 0 2 0 = d 0 0 2 := hcomm 0 2 0 x
    have h₂ : d 1 2 1 = d 1 1 2 := hcomm 1 2 1 x
    linarith

theorem divergence_compact (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : HasCompactSupport (divergence f) := by
  rw [divergence_coordinate_sum f hf]
  have hpart (i : Fin 3) : HasCompactSupport (partialDerivative (fun y => f y i) i) :=
    (hc.comp_left (g := fun v : Space => v i) rfl).fderiv_apply ℝ (EuclideanSpace.single i 1)
  simp only [Fin.sum_univ_three]
  change HasCompactSupport (partialDerivative (fun y => f y 0) 0 +
    partialDerivative (fun y => f y 1) 1 + partialDerivative (fun y => f y 2) 2)
  exact ((hpart 0).add (hpart 1)).add (hpart 2)

/-- The ordinary curl commutes with the canonical vector-valued Laplacian. -/
theorem laplacian_vectorCurl (f : Space → Space) (hf : ContDiff ℝ ∞ f) :
    Δ (vectorCurl f) = vectorCurl (Δ f) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y => f y i) := (contDiff_piLp 2).mp hf i
  have heq (i : Fin 3) : (fun y => (Δ f y) i) = Δ (fun y => f y i) :=
    funext fun y => vector_laplacian_coordinate f hf y i
  funext x
  ext i
  rw [vector_laplacian_coordinate _ (vectorCurl_smooth f hf)]
  change Δ (partialDerivative (fun y => f y (i+2)) (i+1) -
      partialDerivative (fun y => f y (i+1)) (i+2)) x =
    partialDerivative (fun y => (Δ f y) (i+2)) (i+1) x -
      partialDerivative (fun y => (Δ f y) (i+1)) (i+2) x
  rw [((contDiff_partialDerivative _ (hc (i+2)) (i+1)).of_le ENat.LEInfty.out).contDiffAt.laplacian_sub
    ((contDiff_partialDerivative _ (hc (i+1)) (i+2)).of_le ENat.LEInfty.out).contDiffAt]
  simp only [laplacian_partialDerivative _ (hc _), heq]

end EulerMeanVectorIdentities
end
end EulerChunkUnit

section EulerChunkUnit

/-! Classical integration by parts and its extension to the actual homogeneous gradient space. -/

noncomputable section

namespace EulerMeanCurlIntegration

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest EulerMeanVectorIdentities
  EulerMeanCurlTensor
open scoped ContDiff

def partialTest (f : Test) (i : Fin 3) : Test :=
  ⟨vectorPartial (f : Space → Space) i, vectorPartial_smooth f f.smooth i,
    vectorPartial_compact f f.compact i⟩

theorem test_memLp (f : Test) : MemLp (f : Space → Space) 2 volume :=
  f.smooth.continuous.memLp_of_hasCompactSupport f.compact

def testValue (f : Test) : L2 := (test_memLp f).toLp (f : Space → Space)

theorem testValue_ae (f : Test) : testValue f =ᵐ[volume] (f : Space → Space) :=
  (test_memLp f).coeFn_toLp

theorem test_inner_integrable (f g : Test) :
    Integrable (fun x => ⟪(f : Space → Space) x, (g : Space → Space) x⟫_ℝ) :=
  (f.smooth.continuous.inner g.smooth.continuous).integrable_of_hasCompactSupport
    (f.compact.comp₂_left g.compact (inner_zero_left (0 : Space)))

theorem test_inner_eq_integral (f g : Test) :
    ⟪testValue f, testValue g⟫_ℝ = ∫ x, ⟪(f : Space → Space) x, (g : Space → Space) x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testValue_ae f, testValue_ae g] with x hf hg
  rw [hf, hg]

theorem directional_integration_by_parts (f g : Test) (i : Fin 3) :
    (∫ x, ⟪vectorPartial (f : Space → Space) i x, (g : Space → Space) x⟫_ℝ) =
      -∫ x, ⟪(f : Space → Space) x, vectorPartial (g : Space → Space) i x⟫_ℝ := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Space)) (B := innerSL ℝ) (v := EuclideanSpace.single i 1)
    (test_inner_integrable (partialTest f i) g)
    (test_inner_integrable f (partialTest g i)) (test_inner_integrable f g)
    (fun x _ => (f.smooth.differentiable (by simp)).differentiableAt)
    (fun x _ => (g.smooth.differentiable (by simp)).differentiableAt)
  change (∫ x, ⟪(f : Space → Space) x, vectorPartial (g : Space → Space) i x⟫_ℝ) =
    -∫ x, ⟪vectorPartial (f : Space → Space) i x, (g : Space → Space) x⟫_ℝ at h
  linarith

/-- The actual tensor inner product has the usual distributional Laplacian formula. -/
theorem testGradient_pairing (f g : Test) :
    ⟪EulerMeanGradientTest.testGradient f, EulerMeanGradientTest.testGradient g⟫_ℝ =
      -∫ x, ⟪(f : Space → Space) x, Δ (g : Space → Space) x⟫_ℝ := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ i : Fin 3, ∫ x,
        ⟪vectorPartial (f : Space → Space) i x, vectorPartial (g : Space → Space) i x⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [testGradient_apply, testGradient_apply, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [derivativeColumn_ae f i, derivativeColumn_ae g i] with x hf hg
      rw [hf, hg]
      rfl
    _ = ∑ i : Fin 3, -∫ x,
        ⟪(f : Space → Space) x, vectorPartial (vectorPartial (g : Space → Space) i) i x⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      exact directional_integration_by_parts f (partialTest g i) i
    _ = _ := by
      rw [vector_laplacian_eq_sum (g : Space → Space) g.smooth]
      simp_rw [inner_sum]
      have hsum := integral_finsetSum Finset.univ
        (fun (i : Fin 3) _ => test_inner_integrable f (partialTest (partialTest g i) i))
      change (∫ x, ∑ i : Fin 3, ⟪(f : Space → Space) x,
        vectorPartial (vectorPartial (g : Space → Space) i) i x⟫_ℝ) = _ at hsum
      rw [hsum]
      simp only [Finset.sum_neg_distrib]
      rfl

theorem scalar_partial_ibp (f g : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (i : Fin 3) :
    (∫ x, partialDerivative f i x * g x) = -∫ x, f x * partialDerivative g i x := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space)) (v := EuclideanSpace.single i 1)
    (((contDiff_partialDerivative f hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_right))
    ((hf.continuous.mul (contDiff_partialDerivative g hg i).continuous).integrable_of_hasCompactSupport
      hfc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
    (fun x _ => (hg.differentiable (by simp)).differentiableAt)
  change (∫ x, f x * partialDerivative g i x) = -∫ x, partialDerivative f i x * g x at h
  linarith

theorem integral_three_sub (a b c d e f : Space → ℝ)
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c)
    (hd : Integrable d) (he : Integrable e) (hf : Integrable f) :
    (∫ x, (a x - b x) + (c x - d x) + (e x - f x)) =
      ((∫ x, a x) - ∫ x, b x) + ((∫ x, c x) - ∫ x, d x) +
        ((∫ x, e x) - ∫ x, f x) := by
  have h₁ := integral_add ((ha.sub hb).add (hc.sub hd)) (he.sub hf)
  have h₂ := integral_add (ha.sub hb) (hc.sub hd)
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
  rw [h₁, h₂, integral_sub ha hb, integral_sub hc hd, integral_sub he hf]

/-- The ordinary real curl is formally self-adjoint on compact smooth vector tests. -/
theorem integral_curl_selfadjoint (f g : Test) :
    (∫ x, ⟪vectorCurl (f : Space → Space) x, (g : Space → Space) x⟫_ℝ) =
      ∫ x, ⟪(f : Space → Space) x, vectorCurl (g : Space → Space) x⟫_ℝ := by
  let fc (a : Fin 3) (x : Space) := (f : Space → Space) x a
  let gc (a : Fin 3) (x : Space) := (g : Space → Space) x a
  have hfs (a : Fin 3) : ContDiff ℝ ∞ (fc a) := (contDiff_piLp 2).mp f.smooth a
  have hgs (a : Fin 3) : ContDiff ℝ ∞ (gc a) := (contDiff_piLp 2).mp g.smooth a
  have hfc (a : Fin 3) : HasCompactSupport (fc a) :=
    f.compact.comp_left (g := fun v : Space => v a) rfl
  have hgc (a : Fin 3) : HasCompactSupport (gc a) :=
    g.compact.comp_left (g := fun v : Space => v a) rfl
  have hl (a b i : Fin 3) : Integrable (fun x => partialDerivative (fc a) i x * gc b x) :=
    ((contDiff_partialDerivative _ (hfs a) i).continuous.mul (hgs b).continuous).integrable_of_hasCompactSupport
      ((hfc a).fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_right
  have hr (a b i : Fin 3) : Integrable (fun x => fc a x * partialDerivative (gc b) i x) :=
    ((hfs a).continuous.mul (contDiff_partialDerivative _ (hgs b) i).continuous).integrable_of_hasCompactSupport
      (hfc a).mul_right
  have hleft (x : Space) : ⟪vectorCurl (f : Space → Space) x, (g : Space → Space) x⟫_ℝ =
      (partialDerivative (fc 2) 1 x * gc 0 x - partialDerivative (fc 1) 2 x * gc 0 x) +
      (partialDerivative (fc 0) 2 x * gc 1 x - partialDerivative (fc 2) 0 x * gc 1 x) +
      (partialDerivative (fc 1) 0 x * gc 2 x - partialDerivative (fc 0) 1 x * gc 2 x) := by
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, vectorCurl, curl_apply]
    change (partialDerivative (fc 2) 1 x - partialDerivative (fc 1) 2 x) * gc 0 x +
      (partialDerivative (fc 0) 2 x - partialDerivative (fc 2) 0 x) * gc 1 x +
      (partialDerivative (fc 1) 0 x - partialDerivative (fc 0) 1 x) * gc 2 x = _
    ring
  have hright (x : Space) : ⟪(f : Space → Space) x, vectorCurl (g : Space → Space) x⟫_ℝ =
      (fc 0 x * partialDerivative (gc 2) 1 x - fc 0 x * partialDerivative (gc 1) 2 x) +
      (fc 1 x * partialDerivative (gc 0) 2 x - fc 1 x * partialDerivative (gc 2) 0 x) +
      (fc 2 x * partialDerivative (gc 1) 0 x - fc 2 x * partialDerivative (gc 0) 1 x) := by
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, vectorCurl, curl_apply]
    change fc 0 x * (partialDerivative (gc 2) 1 x - partialDerivative (gc 1) 2 x) +
      fc 1 x * (partialDerivative (gc 0) 2 x - partialDerivative (gc 2) 0 x) +
      fc 2 x * (partialDerivative (gc 1) 0 x - partialDerivative (gc 0) 1 x) = _
    ring
  simp_rw [hleft, hright]
  rw [integral_three_sub _ _ _ _ _ _ (hl 2 0 1) (hl 1 0 2) (hl 0 1 2)
      (hl 2 1 0) (hl 1 2 0) (hl 0 2 1),
    integral_three_sub _ _ _ _ _ _ (hr 0 2 1) (hr 0 1 2) (hr 1 0 2)
      (hr 1 2 0) (hr 2 1 0) (hr 2 0 1)]
  simp_rw [scalar_partial_ibp _ _ (hfs _) (hgs _) (hfc _) (hgc _)]
  ring

theorem curlTensor_test_eq (f : Test) :
    curlTensor (EulerMeanGradientTest.testGradient f) = testValue (curlTest f) := by
  apply Lp.ext
  exact (curlTensor_test_ae f).trans (testValue_ae (curlTest f)).symm

theorem test_gradient_curl_pairing (f g : Test) :
    ⟪EulerMeanGradientTest.testGradient f, EulerMeanGradientTest.testGradient (curlTest g)⟫_ℝ =
      -⟪curlTensor (EulerMeanGradientTest.testGradient f), testValue (laplacianTest g)⟫_ℝ := by
  rw [testGradient_pairing, curlTensor_test_eq, test_inner_eq_integral]
  change -(∫ x, ⟪(f : Space → Space) x, Δ (vectorCurl (g : Space → Space)) x⟫_ℝ) =
    -∫ x, ⟪vectorCurl (f : Space → Space) x, Δ (g : Space → Space) x⟫_ℝ
  rw [laplacian_vectorCurl (g : Space → Space) g.smooth]
  exact congrArg Neg.neg (integral_curl_selfadjoint f (laplacianTest g)).symm

/-- Distributional integration by parts survives passage to the closed homogeneous gradient space. -/
theorem homogeneous_curl_pairing (u : homogeneousSpace) (g : Test) :
    ⟪u, homogeneousGradient (curlTest g)⟫_ℝ =
      -⟪curlTensor (u : GradientTensor), testValue (laplacianTest g)⟫_ℝ := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const)
      (((curlTensor.continuous.comp continuous_subtype_val).inner continuous_const).neg)
  · intro f
    exact test_gradient_curl_pairing f g

end EulerMeanCurlIntegration
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The localized weak Newtonian potential produces the source's actual curl field `w`.
Its complement is distributionally harmonic wherever the cutoff is one.
-/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal EulerMeanCutoffCurl EulerMeanGradientTest EulerMeanBoundary
  EulerMeanCurlTensor EulerMeanVectorIdentities EulerMeanCurlIntegration
open scoped ContDiff

/-- Distributional harmonicity of an actual ordinary L² vector field on a set. -/
def WeakHarmonicOn (U : Set Space) (u : EulerMeanSolenoidal.L2) : Prop :=
  ∀ φ : Space → Space, HasCompactSupport φ → ContDiff ℝ ∞ φ →
    tsupport φ ⊆ U → (∫ x, ⟪u x, Δ φ x⟫_ℝ) = 0

theorem l2_test_pairing (u : L2) (f : Test) :
    ⟪u, testValue f⟫_ℝ = ∫ x, ⟪u x, (f : Space → Space) x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testValue_ae f] with x hx
  rw [hx]

def divergenceGradient (f : Test) : L2 :=
  EulerMeanSolenoidal.testGradient (divergence (f : Space → Space))
    (divergence_compact f f.smooth f.compact) (divergence_smooth f f.smooth)

theorem divergenceGradient_ae (f : Test) :
    divergenceGradient f =ᵐ[volume] gradient (divergence (f : Space → Space)) :=
  EulerMeanSolenoidal.testGradient_ae _ _ _

theorem divergenceGradient_mem (f : Test) : divergenceGradient f ∈ gradientSpace :=
  testGradient_mem _ _ _

theorem testValue_curlcurl (f : Test) :
    testValue (curlTest (curlTest f)) = divergenceGradient f - testValue (laplacianTest f) := by
  apply Lp.ext
  filter_upwards [testValue_ae (curlTest (curlTest f)), divergenceGradient_ae f,
    testValue_ae (laplacianTest f), Lp.coeFn_sub (divergenceGradient f) (testValue (laplacianTest f))]
    with x hcc hg hl hs
  rw [hcc, hs]
  change vectorCurl (vectorCurl (f : Space → Space)) x =
    divergenceGradient f x - testValue (laplacianTest f) x
  rw [hg, hl, vectorCurl_vectorCurl f f.smooth]
  rfl

theorem solenoidal_curlcurl_pairing (z : L2) (hz : z ∈ solenoidalSpace) (f : Test) :
    ⟪z, testValue (curlTest (curlTest f))⟫_ℝ = -⟪z, testValue (laplacianTest f)⟫_ℝ := by
  rw [testValue_curlcurl, inner_sub_right]
  have hg : ⟪z, divergenceGradient f⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hz (divergenceGradient f) (divergenceGradient_mem f)
  rw [hg, zero_sub]

theorem cutoff_curlTest_eq (χ : Cutoff) (U : Set Space)
    (hχ : ∀ x ∈ U, χ.field x = 1) (f : Test) (hf : tsupport (f : Space → Space) ⊆ U) :
    (fun x => χ.field x • (curlTest f : Space → Space) x) = vectorCurl (f : Space → Space) := by
  funext x
  by_cases hx : x ∈ U
  · change χ.field x • vectorCurl (f : Space → Space) x = _
    rw [hχ x hx, one_smul]
  · have hs : x ∉ tsupport (vectorCurl (f : Space → Space)) :=
      fun h => hx (hf (vectorCurl_support f h))
    change χ.field x • vectorCurl (f : Space → Space) x = _
    rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]

/-- The actual curl tensor of any homogeneous potential remains solenoidal. -/
theorem homogeneous_curl_solenoidal (u : homogeneousSpace) :
    curlTensor (u : GradientTensor) ∈ solenoidalSpace := by
  refine homogeneousGradient_dense.induction_on u ?_ ?_
  · exact gradientSpace.isClosed_orthogonal.preimage
      (curlTensor.continuous.comp continuous_subtype_val)
  · intro f
    change curlTensor (EulerMeanGradientTest.testGradient f) ∈ solenoidalSpace
    rw [curlTensor_test_eq]
    exact curl_mem_solenoidal _ ((contDiff_piLp 2).mp f.smooth) (test_memLp (curlTest f))

theorem harmonicPart_solenoidal (χ : Cutoff) (z : L2) :
    harmonicPart χ z ∈ solenoidalSpace := homogeneous_curl_solenoidal (weakPotential χ z)

/-- The source's `z - w` is genuinely weakly harmonic where the actual cutoff equals one. -/
theorem weakHarmonicOn_sub_harmonicPart (χ : Cutoff) (U : Set Space) (z : L2)
    (hz : z ∈ solenoidalSpace) (hχ : ∀ x ∈ U, χ.field x = 1) :
    WeakHarmonicOn U (z - harmonicPart χ z) := by
  intro φ hc hs hsupport
  let f : Test := ⟨φ, hs, hc⟩
  have h₁ : ⟪weakPotential χ z, homogeneousGradient (curlTest f)⟫_ℝ =
      ⟪z, testValue (curlTest (curlTest f))⟫_ℝ := by
    rw [weakPotential_pairing, cutoff_curlTest_eq χ U hχ f hsupport, l2_test_pairing]
    rfl
  have h₂ := homogeneous_curl_pairing (weakPotential χ z) f
  have h₃ := solenoidal_curlcurl_pairing z hz f
  have hi : ⟪z - harmonicPart χ z, testValue (laplacianTest f)⟫_ℝ = 0 := by
    rw [inner_sub_left]
    change ⟪z, testValue (laplacianTest f)⟫_ℝ -
      ⟪curlTensor (weakPotential χ z : GradientTensor), testValue (laplacianTest f)⟫_ℝ = 0
    linarith
  exact (l2_test_pairing (z - harmonicPart χ z) (laplacianTest f)).symm.trans hi

/-- A quantitative decomposition constructed from the cutoff and the given solenoidal field. -/
theorem exists_weak_harmonic_decomposition (χ : Cutoff) (U : Set Space) (z : L2)
    (hz : z ∈ solenoidalSpace) (hχ : ∀ x ∈ U, χ.field x = 1) :
    ∃ w : L2, w = harmonicPart χ z ∧ w ∈ solenoidalSpace ∧
      ‖w‖ ≤ 6 * ‖weakPotential χ z‖ ∧ WeakHarmonicOn U (z - w) :=
  ⟨harmonicPart χ z, rfl, harmonicPart_solenoidal χ z, harmonicPart_norm_le χ z,
    weakHarmonicOn_sub_harmonicPart χ U z hz hχ⟩

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! The scalar R³ H² estimate used for harmonic interior control. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus EulerSobolev
  EulerSmoothSobolev
open scoped ContDiff ENNReal SchwartzMap LineDeriv

theorem partialDerivative_twice (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (x : Space) :
    partialDerivative (partialDerivative f i) i x =
      iteratedFDeriv ℝ 2 f x (fun _ : Fin 2 => EuclideanSpace.single i 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  rw [iteratedFDeriv_two_apply]
  change (fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x)
    (EuclideanSpace.single i 1) = _
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

theorem complex_eLpNorm_toReal (f : Space → ℝ) (hf : AEStronglyMeasurable f volume) :
    (eLpNorm (fun x => (f x : ℂ)) 2 volume).toReal = lpNorm f 2 volume := by
  have he : eLpNorm (fun x => (f x : ℂ)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => by simp)
  rw [he, toReal_eLpNorm hf]

/-- This is the existing Fourier Sobolev estimate applied to the actual scalar
function and its actual twofold coordinate derivatives, with no embedding
estimate supplied as a hypothesis. -/
theorem scalar_pointwise_le_H2 (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Space) :
    |f x| ≤ embeddingConstant 3 2 (by norm_num) *
      (lpNorm f 2 volume + (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i : Fin 3, lpNorm (partialDerivative (partialDerivative f i) i) 2 volume) := by
  have hcF : HasCompactSupport (Complex.ofRealCLM ∘ f) :=
    hc.comp_left (g := Complex.ofRealCLM) (by simp)
  have hsF : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := Complex.ofRealCLM.contDiff.comp hf
  let F : 𝓢(Space, ℂ) := hcF.toSchwartzMap hsF
  have hF (y : Space) : F y = (f y : ℂ) := rfl
  have hnorm : ‖F.toLp 2‖ = lpNorm f 2 volume := by
    rw [SchwartzMap.norm_toLp]
    change (eLpNorm (fun y => (f y : ℂ)) 2 volume).toReal = _
    exact complex_eLpNorm_toReal f hf.continuous.aestronglyMeasurable
  have hder (i : Fin 3) (y : Space) :
      pureDerivative 3 2 (EuclideanSpace.single i 1) F y =
        (partialDerivative (partialDerivative f i) i y : ℂ) := by
    rw [pureDerivative, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ 2 (Complex.ofRealCLM ∘ f) y
      (fun _ : Fin 2 => EuclideanSpace.single i 1) = _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt ENat.LEInfty.out]
    rw [partialDerivative_twice f hf i y]
    rfl
  have hnormDer (i : Fin 3) :
      ‖(pureDerivative 3 2 (EuclideanSpace.single i 1) F).toLp 2‖ =
        lpNorm (partialDerivative (partialDerivative f i) i) 2 volume := by
    rw [SchwartzMap.norm_toLp]
    have heq : (pureDerivative 3 2 (EuclideanSpace.single i 1) F : Space → ℂ) =
        fun y => (partialDerivative (partialDerivative f i) i y : ℂ) := funext (hder i)
    rw [heq]
    exact complex_eLpNorm_toReal _
      (contDiff_partialDerivative _ (contDiff_partialDerivative f hf i) i).continuous.aestronglyMeasurable
  have h := pointwise_le_L2_second_derivatives F x
  rw [hnorm, hF] at h
  simp_rw [hnormDer] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

theorem lpNorm_sq_eq_integral_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (f : Space → V)
    (hf : MemLp f 2 volume) : (lpNorm f 2 volume) ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hn : ‖hf.toLp f‖ = lpNorm f 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]
  rw [← hn, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem lpNorm_sq_eq_integral_sq (f : Space → ℝ) (hf : MemLp f 2 volume) :
    (lpNorm f 2 volume) ^ 2 = ∫ x, f x ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using lpNorm_sq_eq_integral_norm_sq f hf

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Quantitative cutoff energy estimates used in the three-dimensional interior bound. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal
open scoped ContDiff

theorem integrable_weighted_square (η h : Space → ℝ) (hcη : HasCompactSupport η)
    (hη : Continuous η) (hh : Continuous h) : Integrable (fun x => η x ^ 2 * h x ^ 2) := by
  have hc : HasCompactSupport (fun x => η x ^ 2 * h x ^ 2) :=
    (hcη.comp_left (g := fun s : ℝ => s ^ 2) (by simp)).mul_right
      (f' := fun x => h x ^ 2)
  exact ((hη.pow 2).mul (hh.pow 2)).integrable_of_hasCompactSupport hc

theorem integrable_weighted_gradient_square (η h : Space → ℝ)
    (hcη : HasCompactSupport η) (hη : Continuous η) (hh : ContDiff ℝ ∞ h) :
    Integrable (fun x => η x ^ 2 * ‖gradient h x‖ ^ 2) := by
  have hc : HasCompactSupport (fun x => η x ^ 2 * ‖gradient h x‖ ^ 2) :=
    (hcη.comp_left (g := fun s : ℝ => s ^ 2) (by simp)).mul_right
      (f' := fun x => ‖gradient h x‖ ^ 2)
  exact ((hη.pow 2).mul ((contDiff_gradient hh).continuous.norm.pow 2)).integrable_of_hasCompactSupport hc

theorem integrable_square_gradient_cutoff (η h : Space → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : Continuous h) :
    Integrable (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2) := by
  have hc : HasCompactSupport (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2) :=
    ((compactSupport_gradient hcη).comp_left (g := fun v : Space => ‖v‖ ^ 2) (by simp)).mul_left
      (f := fun x => h x ^ 2)
  exact ((hh.pow 2).mul ((contDiff_gradient hη).continuous.norm.pow 2)).integrable_of_hasCompactSupport hc

theorem gradient_eq_zero_off_support (η : Space → ℝ) {x : Space}
    (hx : x ∉ tsupport η) : gradient η x = 0 := by
  simp only [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

theorem cutoff_gradient_majorant (η ρ : Space → ℝ) (C : ℝ)
    (hC : ∀ x, ‖gradient η x‖ ≤ C) (hρ : ∀ x ∈ tsupport η, ρ x = 1) (x : Space) :
    ‖gradient η x‖ ^ 2 ≤ C ^ 2 * ρ x ^ 2 := by
  by_cases hx : x ∈ tsupport η
  · rw [hρ x hx, one_pow, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  · rw [gradient_eq_zero_off_support η hx, norm_zero, zero_pow (by norm_num)]
    positivity

theorem cutoff_square_majorant (η ρ : Space → ℝ)
    (hη : ∀ x, |η x| ≤ 1) (hρ : ∀ x ∈ tsupport η, ρ x = 1) (x : Space) :
    η x ^ 2 ≤ ρ x ^ 2 := by
  by_cases hx : x ∈ tsupport η
  · rw [hρ x hx]
    nlinarith [sq_abs (η x), hη x, abs_nonneg (η x)]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by norm_num)]
    positivity

theorem partialDerivative_sq_le_gradient_sq (h : Space → ℝ) (i : Fin 3) (x : Space) :
    partialDerivative h i x ^ 2 ≤ ‖gradient h x‖ ^ 2 := by
  rw [← gradient_coordinate]
  have hb := PiLp.norm_apply_le (gradient h x) i
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [Real.norm_eq_abs, sq_abs] using hs

/-- A cutoff derivative estimate transports Caccioppoli to a larger weight. -/
theorem caccioppoli_weighted_bound (η ρ h : Space → ℝ) (C : ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0)
    (hi : Integrable (fun x => ρ x ^ 2 * h x ^ 2))
    (hbound : ∀ x, ‖gradient η x‖ ^ 2 ≤ C ^ 2 * ρ x ^ 2) :
    (∫ x, η x ^ 2 * ‖gradient h x‖ ^ 2) ≤
      4 * C ^ 2 * ∫ x, ρ x ^ 2 * h x ^ 2 := by
  have hmono : (∫ x, h x ^ 2 * ‖gradient η x‖ ^ 2) ≤
      C ^ 2 * ∫ x, ρ x ^ 2 * h x ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_square_gradient_cutoff η h hcη hη hh.continuous)
      (hi.const_mul (C ^ 2))
    intro x
    nlinarith [mul_le_mul_of_nonneg_left (hbound x) (sq_nonneg (h x))]
  have hc := caccioppoli_bound η h hcη hη hh hharmonic
  nlinarith

end EulerMeanHarmonic
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual nested smooth cutoffs, with finite derivative bounds independent of the field. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerVectorCalculus EulerMeanSolenoidal
open scoped ContDiff

private theorem derivative_bound_exists (f : Space → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
  (hc.iteratedFDeriv n).exists_bound_of_continuous (hs.continuous_iteratedFDeriv ENat.LEInfty.out)

def derivativeBound (f : Space → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) : ℝ :=
  max 1 (Classical.choose (derivative_bound_exists f hc hs n))

theorem one_le_derivativeBound (f : Space → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) : 1 ≤ derivativeBound f hc hs n := le_max_left _ _

theorem norm_iteratedFDeriv_le_derivativeBound (f : Space → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ derivativeBound f hc hs n :=
  (Classical.choose_spec (derivative_bound_exists f hc hs n) x).trans (le_max_right _ _)

theorem norm_gradient_le_derivativeBound (f : Space → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (x : Space) : ‖gradient f x‖ ≤ derivativeBound f hc hs 1 := by
  have hn : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := (toDual ℝ Space).symm.norm_map _
  rw [hn, ← norm_iteratedFDeriv_one]
  exact norm_iteratedFDeriv_le_derivativeBound f hc hs 1 x

theorem abs_secondPartial_le_derivativeBound (f : Space → ℝ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (i : Fin 3) (x : Space) :
    |partialDerivative (partialDerivative f i) i x| ≤ derivativeBound f hc hs 2 := by
  rw [partialDerivative_twice f hs i x, ← Real.norm_eq_abs]
  have h := (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ : Fin 2 => EuclideanSpace.single i 1)
  have hb : ‖iteratedFDeriv ℝ 2 f x (fun _ : Fin 2 => EuclideanSpace.single i 1)‖ ≤
      ‖iteratedFDeriv ℝ 2 f x‖ := by
    simpa only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using h
  exact hb.trans (norm_iteratedFDeriv_le_derivativeBound f hc hs 2 x)

def innerBump : ContDiffBump (0 : Space) := ⟨1/2, 5/8, by norm_num, by norm_num⟩
def middleBump : ContDiffBump (0 : Space) := ⟨3/4, 13/16, by norm_num, by norm_num⟩
def outerBump : ContDiffBump (0 : Space) := ⟨7/8, 15/16, by norm_num, by norm_num⟩

def innerCutoff : Space → ℝ := innerBump
def middleCutoff : Space → ℝ := middleBump
def outerCutoff : Space → ℝ := outerBump

theorem inner_smooth : ContDiff ℝ ∞ innerCutoff := innerBump.contDiff
theorem middle_smooth : ContDiff ℝ ∞ middleCutoff := middleBump.contDiff
theorem outer_smooth : ContDiff ℝ ∞ outerCutoff := outerBump.contDiff
theorem inner_compact : HasCompactSupport innerCutoff := innerBump.hasCompactSupport
theorem middle_compact : HasCompactSupport middleCutoff := middleBump.hasCompactSupport
theorem outer_compact : HasCompactSupport outerCutoff := outerBump.hasCompactSupport

theorem inner_support : tsupport innerCutoff = Metric.closedBall 0 (5/8 : ℝ) :=
  innerBump.tsupport_eq
theorem middle_support : tsupport middleCutoff = Metric.closedBall 0 (13/16 : ℝ) :=
  middleBump.tsupport_eq
theorem outer_support : tsupport outerCutoff = Metric.closedBall 0 (15/16 : ℝ) :=
  outerBump.tsupport_eq

theorem abs_inner_le_one (x : Space) : |innerCutoff x| ≤ 1 := by
  change |innerBump x| ≤ 1
  rw [abs_of_nonneg innerBump.nonneg]
  exact innerBump.le_one
theorem abs_middle_le_one (x : Space) : |middleCutoff x| ≤ 1 := by
  change |middleBump x| ≤ 1
  rw [abs_of_nonneg middleBump.nonneg]
  exact middleBump.le_one
theorem abs_outer_le_one (x : Space) : |outerCutoff x| ≤ 1 := by
  change |outerBump x| ≤ 1
  rw [abs_of_nonneg outerBump.nonneg]
  exact outerBump.le_one

theorem inner_one_on_halfBall {x : Space} (hx : x ∈ Metric.closedBall 0 (1/2 : ℝ)) :
    innerCutoff x = 1 := innerBump.one_of_mem_closedBall hx

theorem middle_one_on_inner_support {x : Space} (hx : x ∈ tsupport innerCutoff) :
    middleCutoff x = 1 := by
  rw [inner_support] at hx
  exact middleBump.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by norm_num [middleBump]) hx)

theorem outer_one_on_middle_support {x : Space} (hx : x ∈ tsupport middleCutoff) :
    outerCutoff x = 1 := by
  rw [middle_support] at hx
  exact outerBump.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by norm_num [outerBump]) hx)

theorem outer_one_on_inner_support {x : Space} (hx : x ∈ tsupport innerCutoff) :
    outerCutoff x = 1 := by
  rw [inner_support] at hx
  exact outerBump.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by norm_num [outerBump]) hx)

theorem outer_support_unitBall : tsupport outerCutoff ⊆ Metric.ball 0 (1 : ℝ) := by
  rw [outer_support]
  exact Metric.closedBall_subset_ball (by norm_num)

theorem middle_support_unitBall : tsupport middleCutoff ⊆ Metric.ball 0 (1 : ℝ) := by
  rw [middle_support]
  exact Metric.closedBall_subset_ball (by norm_num)

end EulerMeanHarmonic
end
end EulerChunkUnit


