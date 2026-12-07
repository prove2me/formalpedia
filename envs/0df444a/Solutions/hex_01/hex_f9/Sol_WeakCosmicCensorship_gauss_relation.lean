-- Prove2me | solution 1 for WeakCosmicCensorship.gauss_relation
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T16:48:12.413887+00:00
-- url     : https://prove2.me/submissions/818ea4c1-d2a6-4ecd-9dde-1f72c881c776

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_b4.hex_23.Def_wcc_connD
open Set Filter Topology StrongCosmicCensorship
namespace WeakCosmicCensorship

/-! ## Chart calculus on the slice

The Gauss-Codazzi computation of the target `gauss_codazzi_constraints` needs the
chart derivative `pd3` to behave like an ordinary partial derivative when it is
pulled back along the embedding.  This file begins that layer.
-/

/-- The directional derivative of a constant field vanishes. -/
lemma pd3_const (a : Fin 3) (c : ℝ) (x : Coords3) : pd3 a (fun _ => c) x = 0 := by
  simp [pd3]

/-- The chart derivative is additive. -/
lemma pd3_add (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y + g y) x = pd3 a f x + pd3 a g x := by
  have hfun : (fun y => f y + g y) = f + g := rfl
  simp only [hfun, pd3, fderiv_add hf hg, add_apply]

/-- The chart derivative is additive over a finite sum. -/
lemma pd3_sum {ι : Type*} {s : Finset ι} (a : Fin 3) (F : ι → Coords3 → ℝ) (x : Coords3)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd3 a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd3 a (F i) x := by
  have hfun : (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    funext y
    simp
  rw [hfun, pd3, fderiv_sum hF]
  simp [pd3]

/-- The chart derivative obeys the product rule. -/
lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hfun : (fun y => f y * g y) = f * g := rfl
  simp only [hfun, pd3, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The chart derivative of a function of the ambient point composed with the embedding
is the ambient gradient contracted with the Jacobian of the embedding. -/
lemma pd3_comp (a : Fin 3) (φ : Coords → ℝ) (ι : Coords3 → Coords) (x : Coords3)
    (hφ : DifferentiableAt ℝ φ (ι x)) (hι : DifferentiableAt ℝ ι x) :
    pd3 a (fun y => φ (ι y)) x = ∑ A : Fin 4, pd A φ (ι x) * jac34 ι x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (ι y)) = φ ∘ ι := rfl
  have hderiv : HasFDerivAt (φ ∘ ι) ((fderiv ℝ φ (ι x)).comp (fderiv ℝ ι x)) x :=
    hφ.hasFDerivAt.comp x hι.hasFDerivAt
  have h1 : pd3 a (fun y => φ (ι y)) x
      = fderiv ℝ φ (ι x) (fderiv ℝ ι x (dir3 a)) := by
    rw [hfun]
    simp only [pd3, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (ι x) v = ∑ A : Fin 4, v A * pd A φ (ι x) := by
    intro v
    show (fderiv ℝ φ (ι x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (ι x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ ι x (dir3 a)) A = jac34 ι x A a from by
    simp [jac34, pd3, fderiv_apply hι A]]
  ring

/-- The chart derivative of the induced metric, expanded along the embedding:
the metric varies through the ambient point and through the two Jacobian columns. -/
lemma pd3_inducedMetric (c a b : Fin 3) (g : MetricField) (ι : Coords3 → Coords)
    (x : Coords3) (hι : DifferentiableAt ℝ ι x)
    (hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x))
    (hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x) :
    pd3 c (fun y => inducedMetric g ι y a b) x =
      ∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hι
  have hterm : ∀ A B : Fin 4,
      DifferentiableAt ℝ (fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x :=
    fun A B => ((hcomp A B).mul (hj A a)).mul (hj B b)
  have hsum : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) (fun B _ => hterm A B)
    have hfun : (fun y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
        = ∑ B : Fin 4, fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b := by
      funext y
      simp
    rw [hfun]
    exact h
  simp only [inducedMetric, Matrix.of_apply]
  rw [pd3_sum (a := c) (F := fun A y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun A _ => hsum A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum (a := c) (F := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun B _ => hterm A B)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * jac34 ι y A a) (g := fun y => jac34 ι y B b)
    (hf := (hcomp A B).mul (hj A a)) (hg := hj B b)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => jac34 ι y A a)
    (hf := hcomp A B) (hg := hj A a)]
  rw [pd3_comp (φ := fun z => g z A B) (ι := ι) (hφ := hg A B) (hι := hι)]
  ring

/-! ## Symmetry of the metric and of the ambient Christoffel symbols -/

/-- A Lorentzian matrix is symmetric, being congruent to the symmetric Minkowski matrix. -/
lemma isLorentzianMatrix_symm {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    Matrix.transpose A = A := by
  obtain ⟨P, -, rfl⟩ := h
  have hm : Matrix.transpose minkowskiMatrix = minkowskiMatrix := by
    simp [minkowskiMatrix, Matrix.diagonal_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hm, Matrix.mul_assoc]

/-- The metric of a spacetime is symmetric at each point of its chart. -/
lemma metric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b : Fin 4) : g x a b = g x b a := by
  have h := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hab : Matrix.transpose (g x) a b = g x a b := by rw [h]
  simpa [Matrix.transpose_apply] using hab.symm

/-- The chart derivative only sees the values of the field near the point. -/
lemma pd_congr {a : Fin 4} {f f' : Coords → ℝ} {x : Coords} (h : f =ᶠ[𝓝 x] f') :
    pd a f x = pd a f' x := by
  simp only [pd]
  rw [h.fderiv_eq]

/-- The Christoffel symbols of a spacetime are symmetric in their lower pair, so the
connection they define is torsion-free at every point of the chart. -/
lemma christoffel_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b c : Fin 4) : christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr (a := b) (e d c), pd_congr (a := c) (e b d), pd_congr (a := d) (e b c)]
  ring

/-- Mixed chart derivatives of a `C^2` field agree (Clairaut). -/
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

/-- The mixed chart derivatives of the Jacobian columns of a `C^2` embedding agree. -/
lemma pd3_jac34_comm (a b : Fin 3) (ι : Coords3 → Coords) (A : Fin 4) (x : Coords3)
    (hι : ContDiffAt ℝ 2 ι x) :
    pd3 a (fun y => jac34 ι y A b) x = pd3 b (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp : ContDiffAt ℝ 2 ((fun v : Coords => v A) ∘ ι) x := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  exact pd3_pd3_comm a b (fun z => ι z A) x hf

/-- The second fundamental form of an embedding in a spacetime is symmetric: the
mixed derivatives of the embedding agree and the Christoffel symbols are
symmetric in their lower pair. -/
lemma secondFundForm_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) :
    secondFundForm g ι n x a b = secondFundForm g ι n x b a := by
  have hS : ∀ A : Fin 4,
      (∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b)
        = ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g A C D (ι x) * jac34 ι x C b * jac34 ι x D a := by
    intro A
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
    rw [christoffel_symm hs hx A D C]
    ring
  simp only [secondFundForm, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_jac34_comm a b ι A x hι, hS A]

/-- The induced metric of an embedding in a spacetime is symmetric, since the ambient
metric is. -/
lemma inducedMetric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a b : Fin 3) :
    inducedMetric g ι x a b = inducedMetric g ι x b a := by
  simp only [inducedMetric, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring

/-! ## The ambient inverse metric in terms of the induced metric

The Gauss relation needs the inverse of the ambient metric written through the induced
metric `h` and the unit normal `n`, namely `g⁻¹ = J h⁻¹ Jᵀ - n nᵀ`.  At a point this is
pure linear algebra: for a nondegenerate symmetric matrix `G`, a full-rank `J` and a
vector `n` that is `G`-orthogonal to the columns of `J` with `G(n,n) = -1`, the columns
of `J` together with `n` span, and the inverse of `G` in that spanning set is block
diagonal.
-/

section InverseMetric

variable {G : Matrix (Fin 4) (Fin 4) ℝ} {J : Matrix (Fin 4) (Fin 3) ℝ} {n : Fin 4 → ℝ}
  {h : Matrix (Fin 3) (Fin 3) ℝ}

/-- The Minkowski matrix has nonzero determinant. -/
lemma minkowskiMatrix_det_ne_zero : minkowskiMatrix.det ≠ 0 := by
  rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  rintro i -
  by_cases h : i = 0 <;> simp [h]

/-- A Lorentzian matrix is invertible. -/
lemma isLorentzianMatrix_isUnit_det {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    IsUnit A.det := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : (Matrix.transpose P * minkowskiMatrix * P).det
      = P.det * P.det * minkowskiMatrix.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hd]
  exact (hP.mul hP).mul (isUnit_iff_ne_zero.2 minkowskiMatrix_det_ne_zero)

/-- The parameterisation `(c, β) ↦ J c + β n` of the plane spanned by the columns of `J`
together with the normal vector `n`. -/
noncomputable def frameMap (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) :
    ((Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Matrix.mulVec J x.1 + x.2 • n
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
    abel
  map_smul' c x := by
    simp [Matrix.mulVec_smul, smul_add, smul_smul]

/-- The value of `frameMap` on a pair. -/
lemma frameMap_apply (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) (c : Fin 3 → ℝ) (β : ℝ) :
    frameMap J n (c, β) = Matrix.mulVec J c + β • n := rfl

/-- The unit normal is null-paired with the Jacobian columns, in the ambient inverse form
of the orthogonality condition. -/
lemma dotProduct_normal_jac (hsym : Matrix.transpose G = G)
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0) (c : Fin 3 → ℝ) :
    dotProduct n (Matrix.mulVec G (Matrix.mulVec J c)) = 0 := by
  rw [Matrix.dotProduct_mulVec]
  have h1 : Matrix.vecMul n G = Matrix.mulVec G n := by
    rw [← Matrix.mulVec_transpose, hsym]
  rw [h1, Matrix.dotProduct_mulVec]
  have h2 : Matrix.vecMul (Matrix.mulVec G n) J
      = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) := by
    rw [Matrix.mulVec_transpose]
  rw [h2, Matrix.mulVec_mulVec, hnorm]
  simp

/-- The columns of `J` together with `n` span, i.e. `frameMap` is injective. -/
lemma frameMap_injective (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) :
    Function.Injective (frameMap J n) := by
  rintro ⟨c, β⟩ ⟨c', β'⟩ hcc
  have h0 : frameMap J n ((c, β) - (c', β')) = 0 := by
    rw [map_sub, hcc, sub_self]
  rw [frameMap_apply, Prod.fst_sub, Prod.snd_sub] at h0
  have hkey : dotProduct n (Matrix.mulVec G (Matrix.mulVec J (c - c')))
      + (β - β') * dotProduct n (Matrix.mulVec G n) = 0 := by
    have hc := congrArg (fun v => dotProduct n (Matrix.mulVec G v)) h0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hc
    simpa [smul_eq_mul] using hc
  rw [dotProduct_normal_jac hsym hnorm (c - c'), hunit] at hkey
  have hβ : β = β' := by linarith
  have hc : c = c' := by
    have hz : Matrix.mulVec J (c - c') = 0 := by
      have hzero : Matrix.mulVec J (c - c') + (β - β') • n = 0 := h0
      rw [sub_eq_zero.2 hβ, zero_smul, add_zero] at hzero
      exact hzero
    have h2 : Matrix.mulVec J (c - c') = Matrix.mulVec J 0 := by simp [hz]
    exact sub_eq_zero.1 (hJ h2)
  rw [hc, hβ]

/-- Every vector is a combination of the columns of `J` and the normal `n`. -/
lemma frame_span (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1) (v : Fin 4 → ℝ) :
    ∃ (c : Fin 3 → ℝ) (β : ℝ), v = Matrix.mulVec J c + β • n := by
  have hinj := frameMap_injective hsym hJ hnorm hunit
  have hfr : Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective (frameMap J n) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  obtain ⟨⟨c, β⟩, hc⟩ := hsurj v
  exact ⟨c, β, by rw [← hc, frameMap_apply]⟩

/-- If `h = Jᵀ G J` and `h` kills `w`, then `w` vanishes. -/
lemma mulVec_eq_zero_of_induced (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) {w : Fin 3 → ℝ} (hw : Matrix.mulVec h w = 0) :
    w = 0 := by
  have hGinj : Function.Injective (Matrix.mulVec G) :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det G).2 hG)
  have hy : Matrix.mulVec G (Matrix.mulVec J w) = 0 := by
    have hself : dotProduct (Matrix.mulVec G (Matrix.mulVec J w))
        (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
      obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit
        (Matrix.mulVec G (Matrix.mulVec J w))
      have h1 : dotProduct (Matrix.mulVec J c)
          (Matrix.mulVec G (Matrix.mulVec J w)) = 0 := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec]
        have hJt : Matrix.vecMul (Matrix.mulVec G (Matrix.mulVec J w)) J
            = Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J w)) := by
          rw [Matrix.mulVec_transpose]
        rw [hJt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh, hw]
        simp
      have h2 : dotProduct n (Matrix.mulVec G (Matrix.mulVec J w)) = 0 :=
        dotProduct_normal_jac hsym hnorm w
      have h1' : dotProduct (Matrix.mulVec J c) (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h1
      have h2' : dotProduct n (Matrix.mulVec J c + β • n) = 0 := by
        rw [← hvc]
        exact h2
      rw [hvc, add_dotProduct, smul_dotProduct, h1', h2']
      simp
    exact dotProduct_self_eq_zero.1 hself
  have hJw : Matrix.mulVec J w = 0 := hGinj (by rw [hy, Matrix.mulVec_zero])
  exact hJ (by rw [hJw, Matrix.mulVec_zero])

/-- The induced metric `h = Jᵀ G J` is invertible. -/
lemma inducedMetric_isUnit_det (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) : IsUnit h.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : Matrix.mulVec h (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.1 (mulVec_eq_zero_of_induced hG hsym hJ hnorm hunit hh h0)

/-- The ambient inverse in terms of the induced inverse and the unit normal:
`G⁻¹ = J h⁻¹ Jᵀ - n nᵀ`. -/
theorem inverse_eq_frame_decomposition (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) (hhG : IsUnit h.det) :
    G⁻¹ = J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n := by
  set X := J * h⁻¹ * Matrix.transpose J - Matrix.vecMulVec n n with hX
  have hXJ : ∀ c : Fin 3 → ℝ, Matrix.mulVec X (Matrix.mulVec G (Matrix.mulVec J c))
      = Matrix.mulVec J c := by
    intro c
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G (Matrix.mulVec J c))
        = Matrix.mulVec h c := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hh]
    have hhinv : Matrix.mulVec h⁻¹ (Matrix.mulVec h c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul h hhG, Matrix.one_mulVec]
    rw [hJt, hhinv, dotProduct_normal_jac hsym hnorm c]
    simp
  have hXn : Matrix.mulVec X (Matrix.mulVec G n) = n := by
    rw [hX, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    have hJt : Matrix.mulVec (Matrix.transpose J) (Matrix.mulVec G n) = 0 := by
      rw [Matrix.mulVec_mulVec, hnorm]
    rw [hJt, hunit]
    simp
  have hleft : X * G = 1 := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    obtain ⟨c, β, hvc⟩ := frame_span hsym hJ hnorm hunit v
    rw [hvc, Matrix.mulVec_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hXJ c, hXn, Matrix.one_mulVec]
  exact Matrix.inv_eq_left_inv hleft

end InverseMetric

/-! ## The inverse of the induced metric of an embedded slice -/

section InducedInverse

variable {U : Set Coords} {g : MetricField}

/-- The coordinate inner product is the Euclidean dot product of the first vector with the
metric applied to the second. -/
lemma gip_eq_dotProduct (g : MetricField) (x : Coords) (u v : Coords) :
    gip g x u v = dotProduct u (Matrix.mulVec (g x) v) := by
  simp only [gip, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

/-- The induced metric is the pullback of the ambient metric along the Jacobian. -/
lemma inducedMetric_eq_mul (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) :
    inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x := by
  ext a b
  simp only [inducedMetric, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_assoc, mul_comm]

/-- The orthogonality of the unit normal to the Jacobian columns, in the form of a matrix
vanishing on the normal vector. -/
lemma mulVec_transpose_mul_eq_zero {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) :
    Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) = 0 := by
  funext b
  show Matrix.mulVec (Matrix.transpose (jac34 ι x) * g (ι x)) (n x) b = 0
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← hnorm b]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [metric_symm hs hx i k]
  ring

/-- The inverse of the ambient metric at a point of the slice, in terms of the induced
metric and the unit normal: `g⁻¹ = J h⁻¹ Jᵀ - n nᵀ`. -/
theorem ginv_eq_inducedMetric_sub {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    ginv g (ι x) = jac34 ι x * (inducedMetric g ι x)⁻¹ * Matrix.transpose (jac34 ι x)
      - Matrix.vecMulVec (n x) (n x) := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  have hh : inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x :=
    inducedMetric_eq_mul g ι x
  have hhG : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' hh
  exact inverse_eq_frame_decomposition hsym hJ hnorm' hunit' hh hhG

end InducedInverse

/-! ## Metric compatibility of the chart connection

The Gauss relation compares the induced connection with the tangential projection of the
ambient one, so it needs the ambient connection to be metric: the derivative of the metric
is the Christoffel symbol contracted with the metric.  This is proved here in the chart,
from the definition of the Christoffel symbols and the invertibility of the metric.
-/

section MetricCompatibility

variable {U : Set Coords} {g : MetricField}

/-- The inverse metric is symmetric. -/
lemma ginv_symm (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d e : Fin 4) :
    ginv g x d e = ginv g x e d := by
  have hsym : Matrix.transpose (g x) = g x := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have ht : Matrix.transpose (ginv g x) = ginv g x := by
    rw [ginv, Matrix.transpose_nonsing_inv, hsym]
  have hde := congrFun (congrFun ht d) e
  simpa [Matrix.transpose_apply] using hde.symm

/-- The inverse metric is a left inverse of the metric. -/
lemma sum_ginv_mul_metric (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have hG : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h := Matrix.nonsing_inv_mul (g x) hG
  have hdc := congrFun (congrFun h d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

/-- The metric-dual of the Christoffel symbol is the Christoffel symbol of the first
kind: the contraction of `Γᵉ_{ab}` with the metric in the upper index is
`½ (∂ₐ g_{cb} + ∂_b g_{ac} - ∂_c g_{ab})`. -/
lemma sum_christoffel_mul_metric (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := by
    intro d
    rw [← sum_ginv_mul_metric hs hx d c]
    exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm hs hx e d]
  calc ∑ e : Fin 4, christoffel g e a b x * g x e c
      = ∑ e : Fin 4, ∑ d : Fin 4, ((1 / 2 : ℝ) * ginv g x e d *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x)) * g x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ d : Fin 4, ginv g x e d * g x e c *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c) *
          (pd a (fun z => g z d b) x + pd b (fun z => g z a d) x
            - pd d (fun z => g z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
        simp only [hsum]
        simp

/-- Metric compatibility of the chart connection: the derivative of a metric entry is the
Christoffel symbol contracted with the metric. -/
lemma pd_metric_eq_christoffel (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    refine pd_congr ?_
    filter_upwards [hs.isOpen.mem_nhds hx] with z hz
    exact metric_symm hs hz c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b := by
    exact Finset.sum_congr rfl fun e _ => by rw [metric_symm hs hx b e]
  rw [sum_christoffel_mul_metric hs hx a b c, h2, sum_christoffel_mul_metric hs hx a c b,
    hbc]
  ring

/-- Metric compatibility along the embedding: the chart derivative of a metric entry
composed with the slice is the ambient Christoffel symbol contracted with the metric and
the Jacobian. -/
lemma pd3_metric_eq_christoffel (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp (φ := fun z => g z a b) (ι := ι) (hφ := hdiff a b) (hι := hι)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel hs hx E a b]

end MetricCompatibility

/-! ## The Gauss relation: the ambient derivative of the Jacobian

The covariant derivative of the Jacobian columns along the slice, taken with the ambient
connection, splits into a tangential part, which is the induced connection, and a normal
part, which is minus the second fundamental form by definition.  This section computes the
tangential projection and identifies it with the Christoffel symbol of the induced metric.
-/

section Gauss

variable {U : Set Coords} {g : MetricField}

/-- The second fundamental form is minus the normal projection of the covariant derivative
of the Jacobian. -/
lemma secondFundForm_eq_connD (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * n x B := rfl

/-- The Jacobian entries of a `C²` embedding are differentiable. -/
lemma jac34_differentiableAt {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 2 ι x)
    (A : Fin 4) (a : Fin 3) : DifferentiableAt ℝ (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 2 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 2 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    have hcomp := hproj.contDiffAt.comp x hι
    simpa [Function.comp_def] using hcomp
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z : Coords3 => ι z A)) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have happ : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun z : Coords3 => ι z A) y (dir3 a)) x :=
    hd.clm_apply (differentiableAt_const (dir3 a))
  simpa [jac34, pd3] using happ

/-- The connection matrix of the slice: the ambient Christoffel symbol with the slice
direction contracted into its first lower index. -/
noncomputable def Wmat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun F A => ∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c

/-- Metric compatibility along the slice in matrix form: the chart derivative of the
ambient metric is the connection matrix slotted into its two lower indices. -/
lemma pd3_metric_matrix (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3}
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (c : Fin 3) :
    Matrix.of (fun A B => pd3 c (fun y => g (ι y) A B) x)
      = Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x := by
  ext A B
  simp only [Matrix.of_apply]
  rw [pd3_metric_eq_christoffel hs ι x hx hι A B c]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Wmat, Matrix.of_apply]
  have hL : (∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
        + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F) * jac34 ι x E c)
      = (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
        + ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hL]
  have h1 : (∑ E : Fin 4, ∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B * jac34 ι x E c)
      = ∑ F : Fin 4, (∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c) * g (ι x) F B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun E _ => by ring
  have h2 : (∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E B (ι x) * g (ι x) A F * jac34 ι x E c)
      = ∑ F : Fin 4, g (ι x) A F * ∑ E : Fin 4, christoffel g F E B (ι x) * jac34 ι x E c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by ring
  rw [h1, h2]

/-- The covariant derivative of the Jacobian, with the connection part written as the
product of the slice connection matrix with the Jacobian. -/
lemma connD_unfold (g : MetricField) (ι : Coords3 → Coords) (c a : Fin 3) (A : Fin 4)
    (x : Coords3) :
    connD g ι c a A x
      = pd3 c (fun y => jac34 ι y A a) x + (Wmat g ι c x * jac34 ι x) A a := by
  have h2 : (Wmat g ι c x * jac34 ι x) A a
      = ∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g A C D (ι x) * jac34 ι x C c * jac34 ι x D a := by
    simp only [Wmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [connD, ← h2]

/-- A double sum of a matrix entry against the two Jacobian columns is the corresponding
entry of the matrix product. -/
lemma sum_mul_jac34 (ι : Coords3 → Coords) (x : Coords3) (Y : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, Y A B * jac34 ι x A a * jac34 ι x B b
      = (Matrix.transpose (jac34 ι x) * Y * jac34 ι x) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

/-- The first connection term of the pullback identity, as a matrix product entry. -/
lemma sum_connD_first (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * (W * jac34 ι x) A a * jac34 ι x B b := by
  have hL : (Matrix.transpose (W * jac34 ι x) * G * jac34 ι x) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, (W * jac34 ι x) A a * G A B * jac34 ι x B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

/-- The second connection term of the pullback identity, as a matrix product entry. -/
lemma sum_connD_second (ι : Coords3 → Coords) (x : Coords3)
    (W G : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 3) :
    (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ A : Fin 4, ∑ B : Fin 4, G A B * jac34 ι x A a * (W * jac34 ι x) B b := by
  have hL : (Matrix.transpose (jac34 ι x) * G * (W * jac34 ι x)) a b
      = ∑ B : Fin 4, ∑ A : Fin 4, jac34 ι x A a * G A B * (W * jac34 ι x) B b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Matrix.transpose_apply]
  rw [hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

/-- Metric compatibility of the induced metric along the slice: the chart derivative of the
induced metric is the covariant derivative of the Jacobian slotted into its two slots. -/
lemma pd3_inducedMetric_eq_connD (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (c a b : Fin 3) :
    pd3 c (fun y => inducedMetric g ι y a b) x
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x) := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by simp)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hj : ∀ A : Fin 4, ∀ a : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A a) x :=
    fun A A' => jac34_differentiableAt hι A A'
  rw [pd3_inducedMetric c a b g ι x hιd hg hj]
  have hcomp : ∀ A B : Fin 4, (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c)
      = pd3 c (fun y => g (ι y) A B) x := fun A B =>
    (pd3_comp c (fun z => g z A B) ι x (hg A B) hιd).symm
  have hM : ∀ A B : Fin 4, pd3 c (fun y => g (ι y) A B) x
      = (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) A B := by
    intro A B
    have h := congrFun (congrFun (pd3_metric_matrix hs hx hιd c) A) B
    simpa [Matrix.of_apply] using h
  have hS1 : (∑ A : Fin 4, ∑ B : Fin 4,
        (∑ C : Fin 4, pd C (fun z => g z A B) (ι x) * jac34 ι x C c) *
          jac34 ι x A a * jac34 ι x B b)
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b := by
    simp only [hcomp, hM]
    rw [sum_mul_jac34 ι x
      (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) a b]
    have hmat : Matrix.transpose (jac34 ι x) *
        (Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x) *
          jac34 ι x
        = Matrix.transpose (Wmat g ι c x * jac34 ι x) * g (ι x) * jac34 ι x
          + Matrix.transpose (jac34 ι x) * g (ι x) * (Wmat g ι c x * jac34 ι x) := by
      rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.add_apply, sum_connD_first ι x (Wmat g ι c x) (g (ι x)) a b,
      sum_connD_second ι x (Wmat g ι c x) (g (ι x)) a b]
  have hS2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
          + jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  have hT : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (connD g ι c a A x * jac34 ι x B b + jac34 ι x A a * connD g ι c b B x))
      = (∑ A : Fin 4, ∑ B : Fin 4,
            g (ι x) A B * (Wmat g ι c x * jac34 ι x) A a * jac34 ι x B b
          + ∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * jac34 ι x A a * (Wmat g ι c x * jac34 ι x) B b)
        + (∑ A : Fin 4, ∑ B : Fin 4,
              g (ι x) A B * pd3 c (fun y => jac34 ι y A a) x * jac34 ι x B b
            + ∑ A : Fin 4, ∑ B : Fin 4,
                g (ι x) A B * jac34 ι x A a * pd3 c (fun y => jac34 ι y B b) x) := by
    simp only [connD_unfold, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
  rw [hS1, hS2, ← hT]

/-- The covariant derivative of the Jacobian is symmetric in the two slice directions: the
chart is torsion-free. -/
lemma connD_symm (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  simp only [connD]
  rw [pd3_jac34_comm a b ι A x hι]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [christoffel_symm hs hx A D C]
  ring

/-- Swapping the two slots of a two-index contraction with the metric. -/
lemma sum_metric_swap (hs : IsSpacetime U g) (ι : Coords3 → Coords) {x : Coords3}
    (hx : ι x ∈ U) (f j : Fin 4 → ℝ) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (f A * j B)
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (j A * f B) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring

/-- The Gauss relation in contracted form: twice the tangential projection of the covariant
derivative of the Jacobian is the combination of derivatives of the induced metric that the
Christoffel symbol of the induced metric is built from. -/
lemma gauss_secondFundForm (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x) (a b d : Fin 3) :
    2 * ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = pd3 a (fun y => inducedMetric g ι y b d) x
        + pd3 b (fun y => inducedMetric g ι y a d) x
        - pd3 d (fun y => inducedMetric g ι y a b) x := by
  rw [pd3_inducedMetric_eq_connD hs ι x hx hι a b d,
    pd3_inducedMetric_eq_connD hs ι x hx hι b a d,
    pd3_inducedMetric_eq_connD hs ι x hx hι d a b]
  have hs1 : ∀ A : Fin 4, connD g ι b a A x = connD g ι a b A x :=
    fun A => connD_symm hs hx hι b a A
  have hs2 : ∀ A : Fin 4, connD g ι d a A x = connD g ι a d A x :=
    fun A => connD_symm hs hx hι d a A
  have hs3 : ∀ A : Fin 4, connD g ι d b A x = connD g ι b d A x :=
    fun A => connD_symm hs hx hι d b A
  simp only [hs1, hs2, hs3, mul_add, Finset.sum_add_distrib]
  rw [sum_metric_swap hs ι hx (fun A => connD g ι a d A x) (fun B => jac34 ι x B b)]
  ring

/-- The chart derivative on the slice only sees the values of the field near the point. -/
lemma pd3_congr {a : Fin 3} {f f' : Coords3 → ℝ} {x : Coords3} (h : f =ᶠ[𝓝 x] f') :
    pd3 a f x = pd3 a f' x := by
  simp only [pd3]
  rw [h.fderiv_eq]

/-- The induced metric of an embedded slice is invertible. -/
lemma inducedMetric_isUnit_det_slice {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    IsUnit (inducedMetric g ι x).det := by
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  exact inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' (inducedMetric_eq_mul g ι x)

/-- The inverse of the induced metric contracts against it to the Kronecker symbol. -/
lemma sum_ginv3_mul_inducedMetric {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (d e : Fin 3) :
    ∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c
      = if d = e then 1 else 0 := by
  have hh : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  have h := Matrix.mul_nonsing_inv (inducedMetric g ι x) hh
  have hde := congrFun (congrFun h d) e
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hde

/-- The Christoffel symbol of the induced metric, contracted against the induced metric, is
the combination of derivatives of the induced metric that defines it. -/
lemma christoffel3_contract {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
  have h1 : ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x)) *
          inducedMetric g ι x d c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [christoffel3]
    ring
  have h2 : (1 / 2 : ℝ) * ∑ c : Fin 3, (∑ e : Fin 3, ginv3 (inducedMetric g ι) x c e *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)) *
        inducedMetric g ι x d c
      = (1 / 2 : ℝ) * ∑ e : Fin 3,
          (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
            (pd3 a (fun y => inducedMetric g ι y e b) x
              + pd3 b (fun y => inducedMetric g ι y a e) x
              - pd3 e (fun y => inducedMetric g ι y a b) x) := by
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  have h3 : (1 / 2 : ℝ) * ∑ e : Fin 3,
        (∑ c : Fin 3, ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) *
          (pd3 a (fun y => inducedMetric g ι y e b) x
            + pd3 b (fun y => inducedMetric g ι y a e) x
            - pd3 e (fun y => inducedMetric g ι y a b) x)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    have hdelta : ∀ e : Fin 3, (∑ c : Fin 3,
        ginv3 (inducedMetric g ι) x c e * inducedMetric g ι x d c) = if d = e then 1 else 0 :=
      fun e => sum_ginv3_mul_inducedMetric hs ι n x hx himm hnorm hunit d e
    simp only [hdelta]
    congr 1
    simp [Finset.sum_ite_eq]
  exact h1.trans (h2.trans h3)

/-- The Gauss relation: the tangential projection of the ambient covariant derivative of the
Jacobian is the Christoffel symbol of the induced metric contracted against it. -/
theorem gauss_relation {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by
  have h2 := gauss_secondFundForm hs ι x hx hι a b d
  have hcc := christoffel3_contract hs ι n x hx himm hnorm hunit a b d
  have hsym1 : ∀ c : Fin 3, inducedMetric g ι x c d = inducedMetric g ι x d c :=
    fun c => inducedMetric_symm hs ι x hx c d
  have hR : (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d)
      = (1 / 2 : ℝ) * (pd3 a (fun y => inducedMetric g ι y d b) x
          + pd3 b (fun y => inducedMetric g ι y a d) x
          - pd3 d (fun y => inducedMetric g ι y a b) x) := by
    rw [← hcc]
    exact Finset.sum_congr rfl fun c _ => by rw [hsym1 c]
  have hsym2 : pd3 a (fun y => inducedMetric g ι y b d) x
      = pd3 a (fun y => inducedMetric g ι y d b) x := by
    refine pd3_congr ?_
    have hcont : ContinuousAt ι x := ContDiffAt.continuousAt hι
    filter_upwards [hcont.eventually_mem (hs.isOpen.mem_nhds hx)] with y hy
    exact inducedMetric_symm hs ι y hy b d
  rw [hR, ← hsym2]
  linarith

/-- The second fundamental form is minus the ambient inner product of the covariant
derivative of the Jacobian with the unit normal. -/
lemma secondFundForm_eq_neg_gip (g : MetricField) (ι : Coords3 → Coords)
    (n : Coords3 → Coords) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -gip g (ι x) (fun A => connD g ι a b A x) (n x) := by
  rw [secondFundForm_eq_connD]
  simp only [gip]

/-- An ambient vector expands in the frame formed by the Jacobian columns and the unit normal,
with coefficients read off from its inner products and the induced inverse metric.  This is the
general form of the Gauss formula. -/
lemma vec_eq_frame_sum {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (w : Fin 4 → ℝ) :
    w = Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
          (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) w)))
        - (dotProduct (n x) (Matrix.mulVec (g (ι x)) w)) • n x := by
  have hgdet : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have h4 : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) w) = w := by
    rw [Matrix.mulVec_mulVec, ginv,
      Matrix.nonsing_inv_mul (g (ι x)) hgdet, Matrix.one_mulVec]
  have h3 : ginv g (ι x)
      = jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x)
        - Matrix.vecMulVec (n x) (n x) := by
    simpa [ginv3] using ginv_eq_inducedMetric_sub hs ι n x hx himm hnorm hunit
  have hmain : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) w)
      = Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
            (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) w)))
          - (dotProduct (n x) (Matrix.mulVec (g (ι x)) w)) • n x := by
    rw [h3, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec]
    simp
  rw [← hmain]
  exact h4.symm

/-- The Gauss formula: the ambient covariant derivative of a Jacobian column splits into its
tangential part, which is the induced connection, and its normal part, which is the second
fundamental form.  The proof inverts the ambient metric using `g⁻¹ = J h⁻¹ Jᵀ - n nᵀ`. -/
lemma gauss_formula {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x
      = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
        + secondFundForm g ι n x a b * n x A := by
  have hgdet : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hhdet : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  set v : Fin 4 → ℝ := fun A => connD g ι a b A x with hv
  set cc : Fin 3 → ℝ := fun c => christoffel3 (inducedMetric g ι) c a b x with hcc
  -- the ambient metric contracted with the normal and the Jacobian columns
  have h1 : Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)
      = Matrix.mulVec (inducedMetric g ι x) cc := by
    funext e
    have hgr := gauss_relation hs ι n x hx hι himm hnorm hunit a b e
    have hL : (∑ i : Fin 4, jac34 ι x i e * (∑ j : Fin 4, g (ι x) i j * v j))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (v j * jac34 ι x i e) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    have hR : (∑ i : Fin 3,
          inducedMetric g ι x e i * christoffel3 (inducedMetric g ι) i a b x)
        = ∑ i : Fin 3,
            christoffel3 (inducedMetric g ι) i a b x * inducedMetric g ι x i e := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inducedMetric_symm hs ι x hx e i]
      ring
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hcc]
    rw [hL, hR, ← hgr]
  -- the induced inverse undoes the induced metric
  have h2 : Matrix.mulVec (ginv3 (inducedMetric g ι) x)
      (Matrix.mulVec (inducedMetric g ι x) cc) = cc := by
    rw [Matrix.mulVec_mulVec, ginv3,
      Matrix.nonsing_inv_mul (inducedMetric g ι x) hhdet, Matrix.one_mulVec]
  -- the explicit inverse of the ambient metric
  have h3 : ginv g (ι x)
      = jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x)
        - Matrix.vecMulVec (n x) (n x) := by
    simpa [ginv3] using ginv_eq_inducedMetric_sub hs ι n x hx himm hnorm hunit
  have h4 : Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v) = v := by
    rw [Matrix.mulVec_mulVec, ginv,
      Matrix.nonsing_inv_mul (g (ι x)) hgdet, Matrix.one_mulVec]
  -- the normal component is minus the second fundamental form
  have hvn : dotProduct (n x) (Matrix.mulVec (g (ι x)) v)
      = - secondFundForm g ι n x a b := by
    rw [secondFundForm_eq_connD, neg_neg]
    have hL : (∑ i : Fin 4, n x i * (∑ j : Fin 4, g (ι x) i j * connD g ι a b j x))
        = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (connD g ι a b j x * n x i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [metric_symm hs hx j i]
      ring
    simp only [dotProduct, Matrix.mulVec, hv]
    rw [hL]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hvec : (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
        (Matrix.mulVec (g (ι x)) v)) A
      = n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
    rw [Matrix.vecMulVec_mulVec]
    simp
  -- the tangential part is the induced connection
  have hJ : (Matrix.mulVec
        (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
        (Matrix.mulVec (g (ι x)) v)) A
      = (Matrix.mulVec (jac34 ι x) cc) A := by
    have e1 : Matrix.mulVec (jac34 ι x) (Matrix.mulVec (ginv3 (inducedMetric g ι) x)
          (Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) v)))
        = Matrix.mulVec
          (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
          (Matrix.mulVec (g (ι x)) v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [← e1, h1, h2]
  calc connD g ι a b A x
      = v A := by rw [hv]
    _ = (Matrix.mulVec (ginv g (ι x)) (Matrix.mulVec (g (ι x)) v)) A := by rw [h4]
    _ = (Matrix.mulVec (jac34 ι x * ginv3 (inducedMetric g ι) x * Matrix.transpose (jac34 ι x))
            (Matrix.mulVec (g (ι x)) v)) A
          - (Matrix.mulVec (Matrix.vecMulVec (n x) (n x))
              (Matrix.mulVec (g (ι x)) v)) A := by
          rw [h3, Matrix.sub_mulVec, Pi.sub_apply]
    _ = (Matrix.mulVec (jac34 ι x) cc) A
          - n x A * (dotProduct (n x) (Matrix.mulVec (g (ι x)) v)) := by
          rw [hJ, hvec]
    _ = (∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c)
          + secondFundForm g ι n x a b * n x A := by
          rw [hvn]
          have hsum : (Matrix.mulVec (jac34 ι x) cc) A
              = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * jac34 ι x A c := by
            simp only [Matrix.mulVec, dotProduct, hcc]
            exact Finset.sum_congr rfl fun c _ => by ring
          rw [hsum]
          ring

end Gauss

/-! ## Uniqueness of the unit normal

The Gauss formula expands a vector in the frame of the Jacobian columns and the normal.
Applied to a second unit normal it shows that two unit normals to the same slice differ by a
sign, which is what lets a smooth normal be matched to the development's pointwise one.
-/

/-- The ambient inner product is homogeneous in its first argument. -/
lemma gip_smul (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x (c • u) v = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The ambient inner product is homogeneous in its second argument. -/
lemma gip_smul_right (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x u (c • v) = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Two unit normals to the same slice agree up to sign. -/
lemma normal_eq_smul {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n n' : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1)
    (hnorm' : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n' x A * jac34 ι x B b = 0)
    (hunit' : gip g (ι x) (n' x) (n' x) = -1) :
    ∃ c : ℝ, c * c = 1 ∧ n' x = c • n x := by
  -- a second normal has no tangential component
  have horth : Matrix.mulVec (Matrix.transpose (jac34 ι x)) (Matrix.mulVec (g (ι x)) (n' x))
      = 0 := by
    funext e
    have hcon : (Matrix.mulVec (Matrix.transpose (jac34 ι x))
          (Matrix.mulVec (g (ι x)) (n' x))) e
        = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n' x A * jac34 ι x B e := by
      have hl : (∑ i : Fin 4, jac34 ι x i e * (∑ j : Fin 4, g (ι x) i j * n' x j))
          = ∑ j : Fin 4, ∑ i : Fin 4, g (ι x) j i * (n' x j * jac34 ι x i e) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [metric_symm hs hx j i]
        ring
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hl]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hcon]
    simpa using hnorm' e
  have hexp := vec_eq_frame_sum hs ι n x hx himm hnorm hunit (n' x)
  rw [horth] at hexp
  have hz1 : Matrix.mulVec (ginv3 (inducedMetric g ι) x) (0 : Fin 3 → ℝ) = 0 := by simp
  have hz2 : Matrix.mulVec (jac34 ι x) (0 : Fin 3 → ℝ) = 0 := by simp
  rw [hz1, hz2] at hexp
  set c : ℝ := -(dotProduct (n x) (Matrix.mulVec (g (ι x)) (n' x))) with hc
  have hrep : n' x = c • n x := by
    rw [hc]
    simpa using hexp
  refine ⟨c, ?_, hrep⟩
  have hnn : gip g (ι x) (n' x) (n' x) = c * c * gip g (ι x) (n x) (n x) := by
    rw [hrep, gip_smul, gip_smul_right]
    ring
  rw [hunit, hunit'] at hnn
  linarith

/-! ## The cofactor frame and a smooth normal

`Development.induced` supplies a unit normal only pointwise, so the second fundamental form it
determines has, in general, no derivative.  A normal that is smooth in the chart is built here
from the frame by a cofactor: for fixed Jacobian columns the determinant of the augmented frame
is a linear functional of its last column, and its coefficient vector, raised with the metric,
is orthogonal to every Jacobian column.
-/

/-- The frame of the immersion with a further vector in its last column. -/
noncomputable def frameAug (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A B => if h : (B : ℕ) < 3 then jac34 ι x A ⟨B, h⟩ else v A

/-- The last column of the augmented frame is the extra vector. -/
lemma frameAug_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    frameAug ι x v A (Fin.last 3) = v A := by
  simp [frameAug]

/-- The first three columns of the augmented frame are the Jacobian columns. -/
lemma frameAug_castSucc (ι : Coords3 → Coords) (x : Coords3) (v : Coords)
    (A : Fin 4) (j : Fin 3) :
    frameAug ι x v A (Fin.castSucc j) = jac34 ι x A j := by
  simp [frameAug]

/-- The column map that drops the last column of the frame. -/
lemma succAbove_last_eq (j : Fin 3) :
    (Fin.last 3 : Fin 4).succAbove j = Fin.castSucc j :=
  Fin.succAbove_of_castSucc_lt _ _ (by
    show (Fin.castSucc j : Fin 4) < (Fin.last 3 : Fin 4)
    exact j.isLt)

/-- Deleting the last column makes the frame independent of the extra vector. -/
lemma frameAug_submatrix_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    (frameAug ι x v).submatrix A.succAbove (Fin.last 3).succAbove
      = (frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove := by
  ext i j
  simp only [Matrix.submatrix_apply, succAbove_last_eq, frameAug_castSucc]

/-- The `A`-th cofactor of the augmented frame: the signed determinant of the frame with its
`A`-th row and its last column deleted. -/
noncomputable def cofactor (ι : Coords3 → Coords) (x : Coords3) (A : Fin 4) : ℝ :=
  (-1) ^ ((A : ℕ) + 3) *
    Matrix.det ((frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove)

/-- The determinant of the augmented frame is the cofactor vector applied to the last column. -/
theorem det_frameAug_eq_sum (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix.det (frameAug ι x v) = ∑ A : Fin 4, cofactor ι x A * v A := by
  rw [Matrix.det_succ_column _ (Fin.last 3)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [frameAug_last, frameAug_submatrix_last, cofactor,
    show ((A : ℕ) + ((Fin.last 3 : Fin 4) : ℕ)) = (A : ℕ) + 3 from rfl]
  ring

/-- The cofactor vector of the frame, raised with the ambient metric. -/
noncomputable def cofNormal (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) : Coords :=
  Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A)

/-- The ambient inner product of two vectors, computed through the metric matrix. -/
lemma gip_eq_mulVec {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (m v : Coords) :
    gip g (ι x) m v = ∑ b : Fin 4, Matrix.mulVec (g (ι x)) m b * v b := by
  have h1 : ∀ b : Fin 4, (∑ a : Fin 4, g (ι x) a b * m a)
      = Matrix.mulVec (g (ι x)) m b := by
    intro b
    rw [show Matrix.mulVec (g (ι x)) m b = ∑ a : Fin 4, g (ι x) b a * m a from rfl]
    exact Finset.sum_congr rfl fun a _ => by rw [metric_symm hs hx a b]
  rw [gip]
  calc ∑ a : Fin 4, ∑ b : Fin 4, g (ι x) a b * m a * v b
      = ∑ b : Fin 4, (∑ a : Fin 4, g (ι x) a b * m a) * v b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
    _ = ∑ b : Fin 4, Matrix.mulVec (g (ι x)) m b * v b :=
        Finset.sum_congr rfl fun b _ => by rw [h1 b]

/-- The raised cofactor vector represents the cofactor functional: its ambient inner products
are the cofactor coefficients. -/
lemma gip_cofNormal {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (v : Coords) :
    gip g (ι x) (cofNormal g ι x) v = ∑ A : Fin 4, cofactor ι x A * v A := by
  have hunit : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hmul : Matrix.mulVec (g (ι x))
        (Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A)) = fun A => cofactor ι x A := by
    rw [Matrix.mulVec_mulVec, ginv, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [gip_eq_mulVec hs ι x hx]
  rw [show cofNormal g ι x = Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A) from rfl,
    hmul]

/-- Pulling a constant multiple of the second index out of a double sum. -/
lemma sum_mul_const_right {f : Fin 4 → Fin 4 → ℝ} (c : ℝ) (u : Fin 4 → ℝ) :
    (∑ A : Fin 4, ∑ B : Fin 4, f A B * (c * u B))
      = c * ∑ A : Fin 4, ∑ B : Fin 4, f A B * u B := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

/-- The second fundamental form is linear in the normal.  This is where the development's
pointwise normal enters: replacing `n` by `c • n` rescales the second fundamental form. -/
lemma secondFundForm_smul (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (c : ℝ) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι (fun y => c • n y) x a b = c * secondFundForm g ι n x a b := by
  simp only [secondFundForm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_mul_const_right c (fun B => n x B)]
  ring

/-- The raised cofactor vector is orthogonal to every Jacobian column. -/
lemma cofNormal_orth {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a : Fin 3) :
    gip g (ι x) (cofNormal g ι x) (fun A => jac34 ι x A a) = 0 := by
  rw [gip_cofNormal hs ι x hx]
  rw [← det_frameAug_eq_sum]
  refine Matrix.det_zero_of_column_eq (i := Fin.castSucc a) (j := Fin.last 3) ?_ ?_
  · intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · intro k
    rw [frameAug_castSucc, frameAug_last]

end WeakCosmicCensorship

/-! ## Pairings that the Gauss assembly consumes

`gauss_relation` gives the pairing of `connD` against a Jacobian column; the Gauss identity
contracts two `connD`'s instead.  Both are recorded here in the shape the assembly uses.
-/

namespace WeakCosmicCensorship

/-- The ambient inner product of a covariant derivative of the Jacobian with a Jacobian column
is the induced Christoffel symbol contracted with the induced metric. -/
lemma connD_gip_jac {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * jac34 ι x B d
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d := by
  simpa only [mul_assoc] using gauss_relation hs ι n x hx hι himm hnorm hunit a b d


/-- The verifier-facing root theorem: the contracted Gauss relation. -/
theorem _root_.solution {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b d : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (connD g ι a b A x * jac34 ι x B d)
      = ∑ c : Fin 3, christoffel3 (inducedMetric g ι) c a b x * inducedMetric g ι x c d :=
  gauss_relation hs ι n x hx hι himm hnorm hunit a b d


end WeakCosmicCensorship
