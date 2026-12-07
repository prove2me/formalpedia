-- Prove2me | solution 1 for WeakCosmicCensorship.connD_symm
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T13:05:08.648423+00:00
-- url     : https://prove2.me/submissions/3cf18270-71d3-4c39-ba22-d3f71219665b

import Mathlib
import Definitions.hex_b4.hex_23.Def_wcc_connD

open Set Filter Topology StrongCosmicCensorship

namespace WeakCosmicCensorship

lemma pd_congr_nhds (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hfg : f =ᶠ[𝓝 x] g) : pd a f x = pd a g x := by
  simp only [pd]
  rw [hfg.fderiv_eq]

lemma isLorentzianMatrix_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    Matrix.transpose A = A := by
  obtain ⟨P, -, rfl⟩ := h
  have hm : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    simp [minkowskiMatrix, Matrix.diagonal_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm, Matrix.mul_assoc]

lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hab : Matrix.transpose (g x) a b = g x a b := by rw [h]
  simpa [Matrix.transpose_apply] using hab.symm

lemma christoffel_symm_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr_nhds b _ _ x (e d c), pd_congr_nhds c _ _ x (e b d),
    pd_congr_nhds d _ _ x (e b c)]
  ring

lemma pd3_pd3_comm (a b : Fin 3) (f : Coords3 → ℝ) (x : Coords3)
    (hf : ContDiffAt ℝ 2 f x) :
    pd3 a (fun y => pd3 b f y) x = pd3 b (fun y => pd3 a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir3 a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir3 a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir3 a) x)
  simp only [pd3, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir3 a) (dir3 b)

lemma pd3_jac34_comm (a b : Fin 3) (ι : Coords3 → Coords) (A : Fin 4) (x : Coords3)
    (hι : ContDiffAt ℝ 2 ι x) :
    pd3 a (fun y => jac34 ι y A b) x = pd3 b (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp : ContDiffAt ℝ 2 ((fun v : Coords => v A) ∘ ι) x := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  exact pd3_pd3_comm a b (fun z => ι z A) x hf

/-- The covariant derivative of the Jacobian is symmetric in the two slice directions. -/
theorem _root_.solution {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  simp only [connD]
  rw [pd3_jac34_comm a b ι A x hι]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [christoffel_symm_slice hs hx A D C]
  ring

end WeakCosmicCensorship
