-- Prove2me | solution 1 for WeakCosmicCensorship.gauss_codazzi_constraints_smooth
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-10T06:47:12.70867+00:00
-- url     : https://prove2.me/submissions/24983f4c-4b8b-4cf9-9165-d7fa0254a947

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
import Definitions.hex_b4.hex_23.Def_wcc_connD
import Definitions.hex_e7.hex_42.Def_WCC_SmoothDevelopment

open Set Filter Topology StrongCosmicCensorship
open scoped Matrix

namespace WeakCosmicCensorship

/-- The determinant of a matrix field is differentiable where its entries are. -/
lemma det_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply]
  fun_prop (disch := assumption)

/-- A component of the adjugate of a matrix field is differentiable where its entries are. -/
lemma adjugate_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (i j : n) :
    DifferentiableAt ℝ (fun y => (M y).adjugate i j) x := by
  have h : ∀ k l, DifferentiableAt ℝ
      (fun y => ((M y).updateRow j (Pi.single i 1)) k l) x := by
    intro k l
    by_cases hk : k = j
    · subst hk
      simp only [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
      · simp [Pi.single_eq_of_ne hl]
    · simp only [Matrix.updateRow_ne hk]
      exact hM k l
  simpa [Matrix.adjugate_apply] using det_differentiableAt h

/-- A component of the inverse of a matrix field is differentiable where its entries are and its
determinant does not vanish. -/
lemma matrix_inv_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℝ} {x : E}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (hdet : (M x).det ≠ 0)
    (a b : n) : DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x := by
  have hdet' : DifferentiableAt ℝ (fun y => (M y).det) x := det_differentiableAt hM
  have hinv : DifferentiableAt ℝ (fun y => ((M y).det)⁻¹) x := hdet'.inv hdet
  have hadj : DifferentiableAt ℝ (fun y => (M y).adjugate a b) x :=
    adjugate_differentiableAt hM a b
  have h : DifferentiableAt ℝ (fun y => ((M y).det)⁻¹ * (M y).adjugate a b) x :=
    hinv.mul hadj
  simpa [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul] using h

/- inlined from `Gravitation.WeakCosmicCensorship.InitialData` -/
section


open scoped Matrix
open Set


/-- The symbol of the first kind of a three-dimensional metric: the chart Christoffel symbol
contracted with the metric itself. -/
noncomputable def firstKind3 (h : Field3) (x : Coords3) (p q r : Fin 3) : ℝ :=
  ∑ e : Fin 3, christoffel3 h e p q x * h x e r

/-- The chart Christoffel symbol of a metric field that is symmetric at every point is symmetric
in its two lower indices. -/
lemma christoffel3_symm {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h) (a b c : Fin 3) :
    christoffel3 h a b c x = christoffel3 h a c b x := by
  simp only [christoffel3]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd3 b (fun z => h z d c) x = pd3 b (fun z => h z c d) x := by
    rw [funext (fun z => hsym z d c)]
  have h2 : pd3 c (fun z => h z b d) x = pd3 c (fun z => h z d b) x := by
    rw [funext (fun z => hsym z b d)]
  have h3 : pd3 d (fun z => h z b c) x = pd3 d (fun z => h z c b) x := by
    rw [funext (fun z => hsym z b c)]
  rw [h1, h2, h3]
  ring

/-- The symbol of the first kind is symmetric in its first two indices. -/
lemma firstKind3_symm {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h) (p q r : Fin 3) :
    firstKind3 h x p q r = firstKind3 h x q p r := by
  simp only [firstKind3]
  exact Finset.sum_congr rfl fun e _ => by rw [christoffel3_symm hsym e p q]

/-- The quadratic part of the Riemann tensor, lowered with the metric, with that metric absorbed
into the symbol of the first kind. -/
private lemma firstKind3_quad_term {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h)
    (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * (∑ f : Fin 3,
        christoffel3 h e c f x * christoffel3 h f d b x)
      = ∑ e : Fin 3, firstKind3 h x e c a * christoffel3 h e b d x := by
  have h1 : ∀ e : Fin 3, h x a e * (∑ f : Fin 3,
        christoffel3 h e c f x * christoffel3 h f d b x)
      = ∑ f : Fin 3, (christoffel3 h e c f x * h x e a) * christoffel3 h f d b x := by
    intro e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hsym x a e]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin 3, (∑ e : Fin 3, (christoffel3 h e c f x * h x e a)
        * christoffel3 h f d b x)
      = firstKind3 h x c f a * christoffel3 h f d b x := by
    intro f
    rw [← Finset.sum_mul]
    rfl
  simp only [h2]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [firstKind3_symm hsym c f a, christoffel3_symm hsym f d b]

/-- The Riemann tensor of a symmetric three-dimensional metric, lowered with that metric and
expanded in symbols of the first kind:
`∑ h_ae R^e{}_{bcd} = ∑ h_ae (∂_c Γ^e{}_{bd} - ∂_d Γ^e{}_{bc}) + Γ_eca Γ^e{}_{bd} - Γ_eda Γ^e{}_{bc}`.
This is the intrinsic half of the Gauss equation: the derivative part is the lowering of the
`∂Γ` part of the Riemann tensor, and the quadratic part is collected with the metric absorbed into
the symbol of the first kind. -/
lemma sum_riemann3_mul_metric_eq_firstKind3 {h : Field3} {x : Coords3} (hsym : IsSymmetric3 h)
    (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * riemann3 h e b c d x
      = ∑ e : Fin 3,
          h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + ∑ e : Fin 3, firstKind3 h x e c a * christoffel3 h e b d x
        - ∑ e : Fin 3, firstKind3 h x e d a * christoffel3 h e b c x := by
  have hd1 : ∀ e : Fin 3,
      pd3 c (christoffel3 h e d b) x = pd3 c (christoffel3 h e b d) x := by
    intro e
    have hfun : christoffel3 h e d b = christoffel3 h e b d := by
      funext y
      exact christoffel3_symm hsym e d b
    rw [hfun]
  have hd2 : ∀ e : Fin 3,
      pd3 d (christoffel3 h e c b) x = pd3 d (christoffel3 h e b c) x := by
    intro e
    have hfun : christoffel3 h e c b = christoffel3 h e b c := by
      funext y
      exact christoffel3_symm hsym e c b
    rw [hfun]
  have hexp : ∀ e : Fin 3, h x a e * riemann3 h e b c d x
      = h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + h x a e * (∑ f : Fin 3, christoffel3 h e c f x * christoffel3 h f d b x)
        - h x a e * (∑ f : Fin 3, christoffel3 h e d f x * christoffel3 h f c b x) := by
    intro e
    rw [riemann3, hd1 e, hd2 e]
    ring
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [firstKind3_quad_term hsym a b c d, firstKind3_quad_term hsym a b d c]

/-- The intrinsic term of the lowered Gauss equation, expanded into its derivative and quadratic
parts: the induced metric contracts the `(1,3)` curvature of the slice.  This is the shape in which
the assembly of the Gauss identity consumes `riemann3`. -/
lemma sum_metric_mul_riemann3 (h : Field3) (x : Coords3) (a b c d : Fin 3) :
    (∑ e : Fin 3, h x a e * riemann3 h e b c d x)
      = (∑ e : Fin 3, h x a e *
            (pd3 c (christoffel3 h e d b) x - pd3 d (christoffel3 h e c b) x))
        + (∑ e : Fin 3, h x a e *
            (∑ k : Fin 3, christoffel3 h e c k x * christoffel3 h k d b x))
        - (∑ e : Fin 3, h x a e *
            (∑ k : Fin 3, christoffel3 h e d k x * christoffel3 h k c b x)) := by
  simp only [riemann3, Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

end

/- inlined from `Gravitation.WeakCosmicCensorship.Spacetime` -/
section


open scoped Matrix
open Set StrongCosmicCensorship


/-- The second fundamental form is minus the normal projection of the covariant derivative of the
Jacobian. -/
lemma secondFundForm_eq_connD (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connD g ι a b A x * n x B := rfl

/-- The second fundamental form is minus the ambient inner product of the covariant derivative of
the Jacobian with the unit normal. -/
lemma secondFundForm_eq_neg_gip (g : MetricField) (ι : Coords3 → Coords)
    (n : Coords3 → Coords) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι n x a b
      = -gip g (ι x) (fun A => connD g ι a b A x) (n x) := by
  rw [secondFundForm_eq_connD]
  simp only [gip]

end

/- inlined from `Gravitation.WeakCosmicCensorship.ChartCalculus` -/
section


open Set Filter Topology
open Set StrongCosmicCensorship

/-! ## A. Mixed chart derivatives commute in four dimensions

The four-dimensional analogue of `pd3_pd3_comm`, needed for the `∂Γ` expansion of the Riemann
tensor: the chart partial derivatives of a `C^2` scalar field commute. -/

/-- Mixed chart partial derivatives of a `C^2` scalar field commute. -/
lemma pd_pd_comm (a b : Fin 4) (f : Coords → ℝ) (x : Coords)
    (hf : ContDiffAt ℝ 2 f x) :
    pd a (fun y => pd b f y) x = pd b (fun y => pd a f y) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir a) x)
  simp only [pd, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir a) (dir b)

/-- Mixed chart partial derivatives of a `C^2` scalar field on the slice commute. -/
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

/-! ## B. The chart derivative of sums and products

The linearity and product rules for the chart derivatives of both charts, stated on the pointwise
sum and product of scalar fields, together with the germ congruence that lets a derivative be
computed from an identity that holds only near the point.

### B.1. Four dimensions

-/

/-- The chart derivative depends only on the values of the field on a neighbourhood of the point. -/
lemma pd_congr_nhds (a : Fin 4) (f g : Coords → ℝ) (x : Coords) (hfg : f =ᶠ[𝓝 x] g) :
    pd a f x = pd a g x := by
  simp only [pd]
  rw [hfg.fderiv_eq]

/-- The four-dimensional chart derivative of a sum of two differentiable fields. -/
lemma pd_add (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd a (fun y => f y + g y) x = pd a f x + pd a g x := by
  have hEq : (fun y => f y + g y) = (f + g : Coords → ℝ) := rfl
  simp only [pd, hEq, fderiv_add hf hg]
  simp

/-- The four-dimensional chart derivative of a difference of two differentiable fields. -/
lemma pd_sub (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd a (fun y => f y - g y) x = pd a f x - pd a g x := by
  have hEq : (fun y => f y - g y) = (f - g : Coords → ℝ) := rfl
  simp only [pd, hEq, fderiv_sub hf hg]
  simp

/-- The four-dimensional chart derivative of a finite sum of differentiable fields. -/
lemma pd_sum {ι : Type*} [Fintype ι] (a : Fin 4) (f : ι → Coords → ℝ) (x : Coords)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pd a (fun y => ∑ i, f i y) x = ∑ i, pd a (f i) x := by
  have h := HasFDerivAt.sum (u := Finset.univ) fun i _ => (hf i).hasFDerivAt
  have hEq : (fun y => ∑ i, f i y) = (∑ i, f i) := by funext y; simp
  simp only [pd, hEq, h.fderiv]
  simp

/-- The four-dimensional chart derivative of a product of two differentiable fields. -/
lemma pd_mul (a : Fin 4) (f g : Coords → ℝ) (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd a (fun y => f y * g y) x = pd a f x * g x + f x * pd a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords → ℝ) := rfl
  simp only [pd, hEq, fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

/-- The three-dimensional chart derivative of a product of two differentiable fields. -/
lemma pd3_mul (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y * g y) x = pd3 a f x * g x + f x * pd3 a g x := by
  have hEq : (fun y => f y * g y) = (f * g : Coords3 → ℝ) := rfl
  simp only [pd3, hEq, fderiv_mul hf hg]
  simp [smul_eq_mul]
  ring

/-- The four-dimensional chain rule for the chart derivative. -/
lemma pd_comp (a : Fin 4) (φ : Coords → ℝ) (F : Coords → Coords) (x : Coords)
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pd a (fun y => φ (F y)) x = ∑ A : Fin 4, pd A φ (F x) * jac F x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (F y)) = φ ∘ F := rfl
  have hderiv : HasFDerivAt (φ ∘ F) ((fderiv ℝ φ (F x)).comp (fderiv ℝ F x)) x :=
    hφ.hasFDerivAt.comp x hF.hasFDerivAt
  have h1 : pd a (fun y => φ (F y)) x
      = fderiv ℝ φ (F x) (fderiv ℝ F x (dir a)) := by
    rw [hfun]
    simp only [pd, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (F x) v = ∑ A : Fin 4, v A * pd A φ (F x) := by
    intro v
    show (fderiv ℝ φ (F x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (F x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ F x (dir a)) A = jac F x A a from by
    simp [jac, pd, fderiv_apply hF A]]
  ring

/-- The Jacobian of a composition is the product of the Jacobians. -/
lemma jac_comp (F G : Coords → Coords) (x : Coords)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jac (F ∘ G) x = jac F (G x) * jac G x := by
  ext a b
  simp only [jac, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply]
  have hFcoord : DifferentiableAt ℝ (fun y => F y a) (G x) :=
    (differentiableAt_apply (𝕜 := ℝ) (i := a) (f := F (G x))).comp (G x) hF
  rw [pd_comp b (fun y => F y a) G x hFcoord hG]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [jac]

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

end

/- inlined from `Gravitation.WeakCosmicCensorship.MetricCompatibility` -/
section


open scoped Matrix Topology
open Filter Set StrongCosmicCensorship

/-! ## A. Metric compatibility of the chart connection on the slice

The three-dimensional statements, for `h` and `christoffel3`, are what antisymmetry of `riemann3`
in its first pair and the pair-exchange symmetry need; the four-dimensional ones, in section B, are
the same identities for `g` and `christoffel`, and they are what the `∂Γ` expansion of the
four-dimensional Riemann tensor needs.  The proofs are the same, with the invertibility and
symmetry of the metric supplied explicitly instead of by `IsSpacetime`. -/

variable {h : Field3} {x : Coords3}

lemma ginv3_symm (_hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a)
    (d e : Fin 3) : ginv3 h x d e = ginv3 h x e d := by
  have hT : (h x)ᵀ = h x := by
    ext a b
    exact hsym b a
  calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
    _ = ((h x)ᵀ)⁻¹ d e := by rw [hT]
    _ = (((h x)⁻¹)ᵀ) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((h x)⁻¹) e d := rfl
    _ = ginv3 h x e d := rfl

lemma sum_ginv3_mul_metric (hdet : IsUnit (h x).det) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (h x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_ginv3_mul_metric' (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (d c : Fin 3) :
    ∑ e : Fin 3, ginv3 h x e d * h x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv3_mul_metric hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv3_symm hdet hsym e d]

/-- The metric-dual of the three-dimensional Christoffel symbol is the symbol of the first kind. -/
lemma sum_christoffel3_mul_metric (hdet : IsUnit (h x).det)
    (hsym : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
  have hsum : ∀ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv3_mul_metric' hdet hsym d c
  calc ∑ e : Fin 3, christoffel3 h e a b x * h x e c
      = ∑ e : Fin 3, ∑ d : Fin 3, ((1 / 2 : ℝ) * ginv3 h x e d *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x)) * h x e c := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [christoffel3, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ e : Fin 3, ∑ d : Fin 3, ginv3 h x e d * h x e c *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e c) *
          (pd3 a (fun z => h z d b) x + pd3 b (fun z => h z a d) x
            - pd3 d (fun z => h z a b) x) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (pd3 a (fun z => h z c b) x + pd3 b (fun z => h z a c) x
          - pd3 c (fun z => h z a b) x) := by
        simp only [hsum]
        simp

/-- Metric compatibility of the three-dimensional chart connection: the derivative of a component
of `h` is the Christoffel symbol contracted with `h`. -/
lemma pd3_metric_eq_christoffel3 (hdet : IsUnit (h x).det)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  have hbc : pd3 a (fun z => h z c b) x = pd3 a (fun z => h z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 3, christoffel3 h e a c x * h x b e
      = ∑ e : Fin 3, christoffel3 h e a c x * h x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [sum_christoffel3_mul_metric hdet (fun a b => hsym x a b) a b c, h2,
    sum_christoffel3_mul_metric hdet (fun a b => hsym x a b) a c b, hbc]
  ring

/-! ## B. Metric compatibility of the four-dimensional chart connection

The same three identities for the four-dimensional chart: the inverse relation, the symbol of the
first kind, and metric compatibility.  With the symmetry of `g` assumed as a function of the point
they hold for every `x`, and they are what the expansion of `riemann` in second derivatives of `g`
consumes. -/

variable {g : MetricField} {x : Coords}

lemma ginv_symm (_hdet : IsUnit (g x).det) (hsym : ∀ a b : Fin 4, g x a b = g x b a)
    (d e : Fin 4) : ginv g x d e = ginv g x e d := by
  have hT : (g x)ᵀ = g x := by
    ext a b
    exact hsym b a
  calc ginv g x d e = ((g x)⁻¹) d e := rfl
    _ = ((g x)ᵀ)⁻¹ d e := by rw [hT]
    _ = (((g x)⁻¹)ᵀ) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((g x)⁻¹) e d := rfl
    _ = ginv g x e d := rfl

lemma sum_ginv_mul_metric (hdet : IsUnit (g x).det) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (g x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_ginv_mul_metric' (hdet : IsUnit (g x).det)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x e d * g x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv_mul_metric hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm hdet hsym e d]

/-- The metric-dual of the four-dimensional Christoffel symbol is the symbol of the first kind. -/
lemma sum_christoffel_mul_metric (hdet : IsUnit (g x).det)
    (hsym : ∀ a b : Fin 4, g x a b = g x b a) (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv_mul_metric' hdet hsym d c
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

/-- The four-dimensional Christoffel symbol is symmetric in its lower two indices whenever the
metric is symmetric as a function of the point. -/
lemma christoffel_symm (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (k i j : Fin 4) :
    christoffel g k i j x = christoffel g k j i x := by
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd i (fun z => g z d j) x = pd i (fun z => g z j d) x := by
    congr 1
    funext z
    exact hsym z d j
  have h2 : pd j (fun z => g z i d) x = pd j (fun z => g z d i) x := by
    congr 1
    funext z
    exact hsym z i d
  have h3 : pd d (fun z => g z i j) x = pd d (fun z => g z j i) x := by
    congr 1
    funext z
    exact hsym z i j
  rw [h1, h2, h3]
  ring

/-- Metric compatibility of the four-dimensional chart connection: the derivative of a component
of `g` is the Christoffel symbol contracted with `g`. -/
lemma pd_metric_eq_christoffel (hdet : IsUnit (g x).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [sum_christoffel_mul_metric hdet (fun a b => hsym x a b) a b c, h2,
    sum_christoffel_mul_metric hdet (fun a b => hsym x a b) a c b, hbc]
  ring

/-- The inverse relation at every point makes the metric invertible there.  The hypothesis
`∑_a ginv g y a m * g y a j = δ_mj` says that `(ginv g y)ᵀ * g y = 1`, so `det (ginv g y)` times
`det (g y)` is one and `det (g y)` is nonzero. -/
lemma isUnit_det_of_inverse (g : MetricField)
    (hinv : ∀ y : Coords, ∀ m j : Fin 4,
      ∑ a : Fin 4, ginv g y a m * g y a j = if m = j then 1 else 0) (y : Coords) :
    IsUnit (g y).det := by
  have hmul : Matrix.transpose (ginv g y) * g y = 1 := by
    ext m j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using hinv y m j
  have hdet : (Matrix.transpose (ginv g y)).det * (g y).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, mul_zero] at hdet
  exact one_ne_zero hdet.symm

/-- Metric compatibility as an identity of functions on a neighbourhood: the derivative of a
component of the metric equals its Christoffel contraction at every point, so the two functions
agree near `x`. -/
lemma pd_metric_eq_christoffel_nhds (g : MetricField) (x : Coords)
    (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (q α σ : Fin 4) :
    (fun y => pd q (fun z => g z α σ) y) =ᶠ[𝓝 x]
      fun y => (∑ β, christoffel g β q α y * g y β σ) + ∑ β, christoffel g β q σ y * g y α β :=
  Eventually.of_forall fun y => pd_metric_eq_christoffel (g := g) (x := y) (hdet y) hsym q α σ

end

/- inlined from `Gravitation.WeakCosmicCensorship.GaussFormula` -/
section


open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix


/-! ## A. Symmetry on the spacetime region -/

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

/-- The chart Christoffel symbol of a spacetime is symmetric in its lower pair at every point
of the spacetime region. -/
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

/-- The covariant derivative of the Jacobian is symmetric in the two slice directions. -/
lemma connD_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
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

/-- A Lorentzian matrix is invertible. -/
lemma isLorentzianMatrix_isUnit_det {A : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentzianMatrix A) :
    IsUnit A.det := by
  obtain ⟨P, hP, rfl⟩ := h
  have hd : (Matrix.transpose P * minkowskiMatrix * P).det
      = P.det * P.det * minkowskiMatrix.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hm : minkowskiMatrix.det ≠ 0 := by
    rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    rintro i -
    by_cases h : i = 0 <;> simp [h]
  rw [hd]
  exact (hP.mul hP).mul (isUnit_iff_ne_zero.2 hm)

/-! ## B. Metric compatibility along the slice -/

/-- Metric compatibility of the four-dimensional chart connection at a point of an open
spacetime region, with symmetry only where the metric is a spacetime metric. -/
lemma pd_metric_eq_christoffel_local {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    {x : Coords} (hx : x ∈ U) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    refine pd_congr_nhds a _ _ x ?_
    filter_upwards [hU] with z hz
    exact metric_symm hs hz c b
  have hdet : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [metric_symm hs hx b e]
  rw [sum_christoffel_mul_metric hdet (fun p q => metric_symm hs hx p q) a b c, h2,
    sum_christoffel_mul_metric hdet (fun p q => metric_symm hs hx p q) a c b, hbc]
  ring

/-- The chart derivative along the slice of the ambient metric, written with the ambient
Christoffel symbol. -/
lemma pd3_metric_eq_christoffel {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x)
    (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp (φ := fun z => g z a b) (ι := ι) (hφ := hdiff a b) (hι := hι)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel_local hs hx E a b]

end

/- inlined from `Gravitation.WeakCosmicCensorship.MetricInverse` -/
section


open Set Filter
open scoped Matrix Topology

/-! ## A. Nonvanishing of the determinant near a point -/

/-- The determinant of the metric stays nonzero near a point where it is nonzero. -/
lemma eventually_det_ne_zero (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (h y).det ≠ 0 := by
  have hdetd : DifferentiableAt ℝ (fun y : Coords3 => (h y).det) x :=
    det_differentiableAt (M := h) hgD
  exact hdetd.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hdet)

/-- Near a point of nonvanishing determinant the inverse metric contracts with the metric to the
identity. -/
lemma eventually_ginv3_mul (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (i j : Fin 3) :
    ∀ᶠ y in 𝓝 x, ∑ k : Fin 3, ginv3 h y i k * h y k j = if i = j then 1 else 0 := by
  filter_upwards [eventually_det_ne_zero h hgD hdet] with y hy
  have hy' : IsUnit (h y).det := isUnit_iff_ne_zero.mpr hy
  have h' := Matrix.nonsing_inv_mul (h y) hy'
  have hij := congrFun (congrFun h' i) j
  simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hij

/-! ## B. Differentiability of the inverse metric -/

/-- A component of the inverse metric is differentiable where the metric is entrywise
differentiable and its determinant is nonzero. -/
lemma ginv3_differentiableAt (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a b : Fin 3) :
    DifferentiableAt ℝ (fun y => ginv3 h y a b) x := by
  simpa [ginv3] using matrix_inv_differentiableAt (M := h) hgD hdet a b

/-! ## C. The derivative of the inverse metric -/

/-- The chart derivative of the inverse metric: differentiating `h⁻¹ h = 1` and solving for the
derivative of `h⁻¹` gives `∂_a (h⁻¹)^{ib} = -∑_{j,k} (h⁻¹)^{ik} (∂_a h_{kj}) (h⁻¹)^{jb}`. -/
lemma pd3_ginv3 (h : Field3) {x : Coords3}
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (a i b : Fin 3) :
    pd3 a (fun y => ginv3 h y i b) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
  have hgiD : ∀ i k, DifferentiableAt ℝ (fun y => ginv3 h y i k) x :=
    fun i k => ginv3_differentiableAt h hgD hdet i k
  -- the right inverse at the point
  have hInvR : ∀ k j, ∑ e : Fin 3, h x k e * ginv3 h x e j = if k = j then 1 else 0 := by
    intro k j
    have hx' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hdet
    have h' := Matrix.mul_nonsing_inv (h x) hx'
    have hkj := congrFun (congrFun h' k) j
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hkj
  -- derivative of a component of the identity `h⁻¹ h = 1` in the row `i`, column `j`
  have hderiv : ∀ j : Fin 3,
      (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x = 0 := by
    intro j
    have hconst : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x = 0 := by
      have hev : (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j)
          =ᶠ[𝓝 x] fun _ => if i = j then 1 else 0 :=
        eventually_ginv3_mul h hgD hdet i j
      rw [pd3, hev.fderiv_eq]
      simp
    have hexp : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
        = (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          + ∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x := by
      have hsum : pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := by
        simp only [pd3]
        rw [fderiv_fun_sum (u := Finset.univ)
          (A := fun k y => ginv3 h y i k * h y k j)
          (fun k _ => (hgiD i k).mul (hgD k j)), sum_apply]
      calc pd3 a (fun y => ∑ k : Fin 3, ginv3 h y i k * h y k j) x
          = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k * h y k j) x := hsum
        _ = ∑ k : Fin 3, (pd3 a (fun y => ginv3 h y i k) x * h x k j
              + ginv3 h x i k * pd3 a (fun y => h y k j) x) :=
            Finset.sum_congr rfl fun k _ => pd3_mul a _ _ x (hgiD i k) (hgD k j)
        _ = _ := Finset.sum_add_distrib
    rw [← hexp, hconst]
  -- contract with the inverse metric: the row `i` of `h⁻¹` appears
  have hmain : (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
        * (∑ j : Fin 3, h x k j * ginv3 h x j b))
      + ∑ k : Fin 3, ginv3 h x i k * (∑ j : Fin 3, pd3 a (fun y => h y k j) x
        * ginv3 h x j b) = 0 := by
    have hzero : (∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
          * ginv3 h x j b)
        + ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
          * ginv3 h x j b = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← add_mul, hderiv j, zero_mul]
    have h1 : ∑ j : Fin 3, (∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x * h x k j)
        * ginv3 h x j b
        = ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
          * (∑ j : Fin 3, h x k j * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 : ∑ j : Fin 3, (∑ k : Fin 3, ginv3 h x i k * pd3 a (fun y => h y k j) x)
        * ginv3 h x j b
        = ∑ k : Fin 3, ginv3 h x i k
          * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [← h1, ← h2]
    exact hzero
  -- the coefficient of `∂ h⁻¹` is `δ`, and the goal sum is the second term
  have hcoef : ∑ k : Fin 3, pd3 a (fun y => ginv3 h y i k) x
      * (∑ j : Fin 3, h x k j * ginv3 h x j b) = pd3 a (fun y => ginv3 h y i b) x := by
    simp only [hInvR]
    simp
  rw [hcoef] at hmain
  have hgoal : ∑ k : Fin 3, ginv3 h x i k
      * (∑ j : Fin 3, pd3 a (fun y => h y k j) x * ginv3 h x j b)
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x i k * pd3 a (fun y => h y k j) x * ginv3 h x j b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hgoal] at hmain
  linarith [hmain]

/-! ## D. Metric compatibility of the inverse metric

Contracting `∂ h⁻¹ = - h⁻¹ (∂ h) h⁻¹` with the metric compatibility of `h` and using that the metric
and its inverse contract to the identity turns the derivative of the inverse metric into two
Christoffel symbols.  This is `∇ g⁻¹ = 0` in components, and it is what cancels the Christoffel terms
of the covariant derivative when the trace of a tensor is differentiated.
-/


/-- Metric compatibility of the inverse slice metric. -/
lemma pd3_ginv3_christoffel (h : Field3) {x : Coords3}
    (hh : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x) (hdet : (h x).det ≠ 0)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a c b : Fin 3) :
    pd3 b (fun y => ginv3 h y a c) x
      = -(∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x)
        - ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
  -- the right inverse, needed to contract the metric with the inverse metric
  have hInvR : ∀ e c : Fin 3, ∑ j : Fin 3, h x e j * ginv3 h x j c = if e = c then 1 else 0 := by
    intro e c
    have hx' : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hdet
    have h' := Matrix.mul_nonsing_inv (h x) hx'
    have := congrFun (congrFun h' e) c
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using this
  have hInvL : ∀ c k : Fin 3, ∑ a : Fin 3, ginv3 h x a k * h x a c = if k = c then 1 else 0 := by
    intro c k
    have hsymx : ∀ a b : Fin 3, h x a b = h x b a := hsym x
    have h' := sum_ginv3_mul_metric' (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet) hsymx k c
    simpa using h'
  have hInvL' : ∀ a e : Fin 3, ∑ k : Fin 3, ginv3 h x a k * h x k e = if a = e then 1 else 0 := by
    intro a e
    have hsymg : ∀ d a : Fin 3, ginv3 h x d a = ginv3 h x a d :=
      fun d a => ginv3_symm (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet) (hsym x) d a
    rw [← hInvL e a]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hsymg d a]
  have hderiv : pd3 b (fun y => ginv3 h y a c) x
      = -∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c :=
    pd3_ginv3 h hh hdet b a c
  have hcompat : ∀ k j : Fin 3, pd3 b (fun y => h y k j) x
      = (∑ e : Fin 3, christoffel3 h e b k x * h x e j)
        + ∑ e : Fin 3, christoffel3 h e b j x * h x k e :=
    fun k j => pd3_metric_eq_christoffel3 (h := h) (x := x) (isUnit_iff_ne_zero.mpr hdet)
      hsym b k j
  rw [hderiv]
  -- expand the metric derivative and split the two Christoffel sums
  have hexp : ∑ j : Fin 3, ∑ k : Fin 3,
        ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c
      = (∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x)
        + ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
    have h1 : ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
        = ∑ k : Fin 3, ginv3 h x a k * christoffel3 h c b k x := by
      have : ∀ k : Fin 3, ∑ j : Fin 3,
            ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
          = ginv3 h x a k * christoffel3 h c b k x := by
        intro k
        calc ∑ j : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c
            = ∑ j : Fin 3, ∑ e : Fin 3,
                ginv3 h x a k * christoffel3 h e b k x * (h x e j * ginv3 h x j c) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ e : Fin 3, ginv3 h x a k * christoffel3 h e b k x
                * (∑ j : Fin 3, h x e j * ginv3 h x j c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.mul_sum]
          _ = ginv3 h x a k * christoffel3 h c b k x := by
                simp only [hInvR]
                simp
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => this k
    -- the second sum
    have h2 : ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
        = ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c := by
      have : ∀ j : Fin 3, ∑ k : Fin 3,
            ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
          = christoffel3 h a b j x * ginv3 h x j c := by
        intro j
        calc ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c
            = ∑ k : Fin 3, ∑ e : Fin 3,
                ginv3 h x a k * h x k e * (christoffel3 h e b j x * ginv3 h x j c) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ e : Fin 3, (∑ k : Fin 3, ginv3 h x a k * h x k e)
                * (christoffel3 h e b j x * ginv3 h x j c) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.sum_mul]
          _ = christoffel3 h a b j x * ginv3 h x j c := by
                simp only [hInvL']
                simp
      exact Finset.sum_congr rfl fun j _ => this j
    calc ∑ j : Fin 3, ∑ k : Fin 3,
          ginv3 h x a k * pd3 b (fun y => h y k j) x * ginv3 h x j c
        = ∑ j : Fin 3, ∑ k : Fin 3,
            ginv3 h x a k * ((∑ e : Fin 3, christoffel3 h e b k x * h x e j)
              + ∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [hcompat k j]
      _ = (∑ j : Fin 3, ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b k x * h x e j) * ginv3 h x j c)
            + ∑ j : Fin 3, ∑ k : Fin 3,
              ginv3 h x a k * (∑ e : Fin 3, christoffel3 h e b j x * h x k e) * ginv3 h x j c := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_add, add_mul]
      _ = _ := by rw [h1, h2]
  rw [hexp]
  ring

end

/- inlined from `Gravitation.WeakCosmicCensorship.TraceDerivative` -/
section


open Set StrongCosmicCensorship

/-! ## A. The derivative of a sum -/

/-- The chart derivative of a sum of functions over the three indices. -/
lemma pd3_sum (b : Fin 3) (f : Fin 3 → Coords3 → ℝ) (x : Coords3)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    pd3 b (fun y => ∑ i : Fin 3, f i y) x = ∑ i : Fin 3, pd3 b (f i) x := by
  have hd : HasFDerivAt (fun y => ∑ i : Fin 3, f i y) (∑ i : Fin 3, fderiv ℝ (f i) x) x := by
    simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hf i).hasFDerivAt
  rw [pd3, hd.fderiv]
  simp [sum_apply, pd3]

/-! ## B. The derivative of the trace -/

/-- The chart derivative of the trace of a two-tensor is the trace of its covariant derivative.
The metric must be symmetric as a field near the point; the tensor need not be symmetric. -/
lemma trace_derivative3 (h k : Field3) (x : Coords3)
    (hh : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => h y a c) x)
    (hk : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => k y a c) x)
    (hdet : (h x).det ≠ 0) (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a)
    (b : Fin 3) :
    pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x := by
  have hgD : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a c) x :=
    fun a c => ginv3_differentiableAt h hh hdet a c
  have hsumD : ∀ a : Fin 3, DifferentiableAt ℝ
      (fun y => ∑ c : Fin 3, ginv3 h y a c * k y a c) x := by
    intro a
    have h := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun c y => ginv3 h y a c * k y a c)
      (A' := fun c => fderiv ℝ (fun y => ginv3 h y a c * k y a c) x)
      fun c _ => ((hgD a c).mul (hk a c)).hasFDerivAt
    exact h.differentiableAt
  -- differentiate the trace term by term
  have hstep : pd3 b (fun y => tr3 h k y) x
      = ∑ a : Fin 3, ∑ c : Fin 3,
          (pd3 b (fun y => ginv3 h y a c) x * k x a c
            + ginv3 h x a c * pd3 b (fun y => k y a c) x) := by
    simp only [tr3]
    rw [pd3_sum b (fun a y => ∑ c : Fin 3, ginv3 h y a c * k y a c) x hsumD]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd3_sum b (fun c y => ginv3 h y a c * k y a c) x
      (fun c => (hgD a c).mul (hk a c))]
    exact Finset.sum_congr rfl fun c _ => pd3_mul b _ _ x (hgD a c) (hk a c)
  -- the derivative of the inverse metric, through the Christoffel symbols
  have hginv : ∀ a c : Fin 3, pd3 b (fun y => ginv3 h y a c) x
      = -(∑ kk : Fin 3, ginv3 h x a kk * christoffel3 h c b kk x)
        - ∑ j : Fin 3, christoffel3 h a b j x * ginv3 h x j c :=
    fun a c => pd3_ginv3_christoffel h hh hdet hsym a c b
  rw [hstep]
  -- the remaining identity is a relabelling of the summation indices
  simp only [hginv, covDeriv3, Fin.sum_univ_three]
  ring

end

/- inlined from `Gravitation.WeakCosmicCensorship.PullbackCurvature` -/
section


open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix


lemma sum_rotate4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

lemma sum6_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
      f A B E F D C)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          f A B C D E F := by
  rfl

def swap4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  invFun x := (x.2.2.1, x.2.2.2, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c d a b := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv swap4 _ _ (by intro x; rfl)

def perm4 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun x := (x.2.2.1, x.2.2.2, x.2.1, x.1)
  invFun x := (x.2.2.2, x.2.2.1, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_perm (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c d b a := by
  simp only [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp perm4 _).symm

lemma sum_comm_inner {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

lemma sum_comm_34 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
        = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, f a b c d e := sum_comm_inner f
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]

lemma sum_comm_234 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
      = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e)
        = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, f a b c d e := sum_comm_34 f
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]

lemma pd3_const (a : Fin 3) (c : ℝ) (x : Coords3) : pd3 a (fun _ => c) x = 0 := by
  simp [pd3]

lemma pd3_add (a : Fin 3) (f g : Coords3 → ℝ) (x : Coords3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd3 a (fun y => f y + g y) x = pd3 a f x + pd3 a g x := by
  have hfun : (fun y => f y + g y) = f + g := rfl
  simp only [hfun, pd3, fderiv_add hf hg, add_apply]

lemma pd3_sum_finset {ι : Type*} {s : Finset ι} (a : Fin 3) (F : ι → Coords3 → ℝ) (x : Coords3)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd3 a (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd3 a (F i) x := by
  have hfun : (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    funext y
    simp
  rw [hfun, pd3, fderiv_sum hF]
  simp [pd3]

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
  rw [pd3_sum_finset (a := c) (F := fun A y => ∑ B : Fin 4, g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun A _ => hsum A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := c) (F := fun B y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b)
    (x := x) (hF := fun B _ => hterm A B)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * jac34 ι y A a) (g := fun y => jac34 ι y B b)
    (hf := (hcomp A B).mul (hj A a)) (hg := hj B b)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => jac34 ι y A a)
    (hf := hcomp A B) (hg := hj A a)]
  rw [pd3_comp (φ := fun z => g z A B) (ι := ι) (hφ := hg A B) (hι := hι)]
  ring

lemma pd_congr {a : Fin 4} {f f' : Coords → ℝ} {x : Coords} (h : f =ᶠ[𝓝 x] f') :
    pd a f x = pd a f' x := by
  simp only [pd]
  rw [h.fderiv_eq]

lemma christoffel_symm_spacetime {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) {x : Coords}
    (hx : x ∈ U) (a b c : Fin 4) : christoffel g a b c x = christoffel g a c b x := by
  have hU : U ∈ 𝓝 x := hs.isOpen.mem_nhds hx
  have e : ∀ p q : Fin 4, (fun y => g y p q) =ᶠ[𝓝 x] (fun y => g y q p) :=
    fun p q => Filter.eventually_of_mem hU fun y hy => metric_symm hs hy p q
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr (a := b) (e d c), pd_congr (a := c) (e b d), pd_congr (a := d) (e b c)]
  ring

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
    rw [christoffel_symm_spacetime hs hx A D C]
    ring
  simp only [secondFundForm, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_jac34_comm a b ι A x hι, hS A]

lemma inducedMetric_symm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (a b : Fin 3) :
    inducedMetric g ι x a b = inducedMetric g ι x b a := by
  simp only [inducedMetric, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring



variable {G : Matrix (Fin 4) (Fin 4) ℝ} {J : Matrix (Fin 4) (Fin 3) ℝ} {n : Fin 4 → ℝ}
  {h : Matrix (Fin 3) (Fin 3) ℝ}

lemma minkowskiMatrix_det_ne_zero : minkowskiMatrix.det ≠ 0 := by
  rw [minkowskiMatrix, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  rintro i -
  by_cases h : i = 0 <;> simp [h]

noncomputable def frameMap (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) :
    ((Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := Matrix.mulVec J x.1 + x.2 • n
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
    abel
  map_smul' c x := by
    simp [Matrix.mulVec_smul, smul_add, smul_smul]

lemma frameMap_apply (J : Matrix (Fin 4) (Fin 3) ℝ) (n : Fin 4 → ℝ) (c : Fin 3 → ℝ) (β : ℝ) :
    frameMap J n (c, β) = Matrix.mulVec J c + β • n := rfl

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

lemma inducedMetric_isUnit_det (hG : IsUnit G.det) (hsym : Matrix.transpose G = G)
    (hJ : Function.Injective (Matrix.mulVec J))
    (hnorm : Matrix.mulVec (Matrix.transpose J * G) n = 0)
    (hunit : dotProduct n (Matrix.mulVec G n) = -1)
    (hh : h = Matrix.transpose J * G * J) : IsUnit h.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : Matrix.mulVec h (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.1 (mulVec_eq_zero_of_induced hG hsym hJ hnorm hunit hh h0)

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




variable {U : Set Coords} {g : MetricField}

lemma gip_eq_dotProduct (g : MetricField) (x : Coords) (u v : Coords) :
    gip g x u v = dotProduct u (Matrix.mulVec (g x) v) := by
  simp only [gip, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

lemma inducedMetric_eq_mul (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) :
    inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x := by
  ext a b
  simp only [inducedMetric, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_assoc, mul_comm]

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




variable {U : Set Coords} {g : MetricField}

lemma ginv_symm_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d e : Fin 4) :
    ginv g x d e = ginv g x e d := by
  have hsym : Matrix.transpose (g x) = g x := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have ht : Matrix.transpose (ginv g x) = ginv g x := by
    rw [ginv, Matrix.transpose_nonsing_inv, hsym]
  have hde := congrFun (congrFun ht d) e
  simpa [Matrix.transpose_apply] using hde.symm

lemma sum_ginv_mul_metric_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have hG : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have h := Matrix.nonsing_inv_mul (g x) hG
  have hdc := congrFun (congrFun h d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_christoffel_mul_metric_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
    (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := by
    intro d
    rw [← sum_ginv_mul_metric_spacetime hs hx d c]
    exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm_spacetime hs hx e d]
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

lemma pd_metric_eq_christoffel_spacetime (hs : IsSpacetime U g) {x : Coords} (hx : x ∈ U)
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
  rw [sum_christoffel_mul_metric_spacetime hs hx a b c, h2, sum_christoffel_mul_metric_spacetime hs hx a c b,
    hbc]
  ring

lemma pd3_metric_eq_christoffel_spacetime (hs : IsSpacetime U g) (ι : Coords3 → Coords) (x : Coords3)
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (a b : Fin 4) (c : Fin 3) :
    pd3 c (fun y => g (ι y) a b) x
      = ∑ E : Fin 4, (∑ F : Fin 4, christoffel g F E a (ι x) * g (ι x) F b
          + ∑ F : Fin 4, christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c := by
  have hdiff : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  rw [pd3_comp (φ := fun z => g z a b) (ι := ι) (hφ := hdiff a b) (hι := hι)]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd_metric_eq_christoffel_spacetime hs hx E a b]




variable {U : Set Coords} {g : MetricField}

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

/-- A chart derivative is differentiable where the function is twice continuously
differentiable. -/
lemma pd3_differentiableAt_of_contDiffAt {f : Coords3 → ℝ} {x : Coords3} (a : Fin 3)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pd3 a f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by simp)
  simpa [pd3] using h2.clm_apply (differentiableAt_const (dir3 a))

/-- The slice Christoffel symbol is differentiable where the metric is entrywise twice
continuously differentiable and its determinant does not vanish at the point.  This is what the
derivative half of the Gauss bridge needs and what its `ContDiffAt 2` hypothesis does not supply
by itself: `∂h` differentiable is second differentiability of the metric. -/
lemma christoffel3_differentiableAt (h : Field3) {x : Coords3} (a b c : Fin 3)
    (hh : ∀ p q : Fin 3, ContDiffAt ℝ 2 (fun y => h y p q) x) (hdet : (h x).det ≠ 0) :
    DifferentiableAt ℝ (christoffel3 h a b c) x := by
  have hgD : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => h y p q) x :=
    fun p q => (hh p q).differentiableAt (by simp)
  have hpd : ∀ (e p q : Fin 3), DifferentiableAt ℝ (fun y => pd3 e (fun z => h z p q) y) x :=
    fun e p q => pd3_differentiableAt_of_contDiffAt e (hh p q)
  have hT : ∀ d : Fin 3, DifferentiableAt ℝ
      (fun y => pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y) x :=
    fun d => ((hpd b d c).add (hpd c b d)).sub (hpd d b c)
  have hterm : ∀ d : Fin 3, DifferentiableAt ℝ
      (fun y => ginv3 h y a d * (pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y)) x :=
    fun d => (ginv3_differentiableAt h hgD hdet a d).mul (hT d)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y)) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun d y => ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y)) (fun d _ => hterm d)
    have hfun : (fun y : Coords3 => ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y))
        = ∑ d : Fin 3, fun y => ginv3 h y a d * (pd3 b (fun z => h z d c) y
        + pd3 c (fun z => h z b d) y - pd3 d (fun z => h z b c) y) := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : christoffel3 h a b c = fun y => (1 / 2 : ℝ) *
      ∑ d : Fin 3, ginv3 h y a d * (pd3 b (fun z => h z d c) y + pd3 c (fun z => h z b d) y
        - pd3 d (fun z => h z b c) y) := rfl
  rw [hshow]
  exact hsum.const_mul (1 / 2 : ℝ)

/-- A Jacobian column is twice continuously differentiable where the immersion is three times
continuously differentiable. -/
lemma jac34_contDiffAt {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 3 ι x)
    (A : Fin 4) (a : Fin 3) : ContDiffAt ℝ 2 (fun y => jac34 ι y A a) x := by
  have hf : ContDiffAt ℝ 3 (fun z : Coords3 => ι z A) x := by
    have hproj : ContDiff ℝ 3 (fun v : Coords => v A) :=
      ContinuousLinearMap.contDiff (ContinuousLinearMap.proj A : Coords →L[ℝ] ℝ)
    simpa [Function.comp_def] using hproj.contDiffAt.comp x hι
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ (fun z : Coords3 => ι z A)) x :=
    hf.fderiv_right (m := 2) (by norm_num)
  simpa [jac34, pd3] using h1.clm_apply contDiffAt_const

/-- The induced metric of a slice is twice continuously differentiable where the immersion is
three times continuously differentiable and the ambient metric is smooth.  This is the `C²`
regularity of `h` that `christoffel3_differentiableAt` consumes, and the reason the Gauss target
is published at `ContDiffAt 3` rather than at `ContDiffAt 2`. -/
lemma inducedMetric_contDiffAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (a b : Fin 3) : ContDiffAt ℝ 2 (fun y => inducedMetric g ι y a b) x := by
  have hg : ∀ A B : Fin 4, ContDiffAt ℝ 2 (fun z => g z A B) (ι x) :=
    fun A B => ((hs.smooth A B).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hcomp : ∀ A B : Fin 4, ContDiffAt ℝ 2 (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hι2
  have hj : ∀ (A : Fin 4) (c : Fin 3), ContDiffAt ℝ 2 (fun y => jac34 ι y A c) x :=
    fun A c => jac34_contDiffAt hι A c
  have hterm : ∀ A B : Fin 4, ContDiffAt ℝ 2
      (fun y => g (ι y) A B * jac34 ι y A a * jac34 ι y B b) x :=
    fun A B => ((hcomp A B).mul (hj A a)).mul (hj B b)
  simp only [inducedMetric, Matrix.of_apply]
  exact ContDiffAt.sum (fun A _ => ContDiffAt.sum (fun B _ => hterm A B))

/-- The slice Christoffel symbols of a `C³` slice are differentiable at every point where the
induced metric is invertible.  This is exactly the hypothesis `pd3_christoffel3` takes, so the
`∂Γ` expansion of the Gauss identity is now available at the target's own regularity. -/
lemma christoffel3_inducedMetric_differentiableAt {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hdet : (inducedMetric g ι x).det ≠ 0) (a b c : Fin 3) :
    DifferentiableAt ℝ (christoffel3 (inducedMetric g ι) a b c) x :=
  christoffel3_differentiableAt (h := inducedMetric g ι) (x := x) a b c
    (fun p q => inducedMetric_contDiffAt hs hx hι p q) hdet

/-- A chart derivative along a four-dimensional coordinate direction is differentiable where the
function is twice continuously differentiable. -/
lemma pd_differentiableAt_of_contDiffAt {f : Coords → ℝ} {x : Coords} (a : Fin 4)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => pd a f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by simp)
  simpa [pd] using h2.clm_apply (differentiableAt_const (dir a))

/-- A component of the inverse metric is differentiable where the metric is entrywise
differentiable and its determinant does not vanish at the point. -/
lemma ginv_differentiableAt (g : MetricField) {x : Coords}
    (hg : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x) (hdet : (g x).det ≠ 0)
    (a b : Fin 4) : DifferentiableAt ℝ (fun y => ginv g y a b) x := by
  simpa [ginv] using matrix_inv_differentiableAt (M := g) hg hdet a b

/-- The chart Christoffel symbol is differentiable where the metric is entrywise twice
continuously differentiable and its determinant does not vanish. -/
lemma christoffel_differentiableAt (g : MetricField) {x : Coords}
    (hh : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g z a b) x) (hdet : (g x).det ≠ 0)
    (a b c : Fin 4) : DifferentiableAt ℝ (christoffel g a b c) x := by
  have hgD : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x :=
    fun p q => (hh p q).differentiableAt (by simp)
  have hpd : ∀ (e p q : Fin 4), DifferentiableAt ℝ (fun y => pd e (fun z => g z p q) y) x :=
    fun e p q => pd_differentiableAt_of_contDiffAt e (hh p q)
  have hT : ∀ d : Fin 4, DifferentiableAt ℝ
      (fun y => pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y) x :=
    fun d => ((hpd b d c).add (hpd c b d)).sub (hpd d b c)
  have hterm : ∀ d : Fin 4, DifferentiableAt ℝ
      (fun y => ginv g y a d * (pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y)) x :=
    fun d => (ginv_differentiableAt g hgD hdet a d).mul (hT d)
  have hsum : DifferentiableAt ℝ
      (fun y => ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y)) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun d y => ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y)) (fun d _ => hterm d)
    have hfun : (fun y : Coords => ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y))
        = ∑ d : Fin 4, fun y => ginv g y a d * (pd b (fun z => g z d c) y
        + pd c (fun z => g z b d) y - pd d (fun z => g z b c) y) := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : christoffel g a b c = fun y => (1 / 2 : ℝ) *
      ∑ d : Fin 4, ginv g y a d * (pd b (fun z => g z d c) y + pd c (fun z => g z b d) y
        - pd d (fun z => g z b c) y) := rfl
  rw [hshow]
  exact hsum.const_mul (1 / 2 : ℝ)

/-- The chart Christoffel symbol composed with the immersion is differentiable where the immersion
is differentiable, the metric is smooth on the spacetime and the metric at the point is invertible. -/
lemma christoffel_comp_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x)
    (hdet : (g (ι x)).det ≠ 0) (a b c : Fin 4) :
    DifferentiableAt ℝ (fun y => christoffel g a b c (ι y)) x :=
  (christoffel_differentiableAt g
    (fun p q => ((hs.smooth p q).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    hdet a b c).comp x hι

/-- The covariant derivative of a Jacobian column along the slice is differentiable where the
immersion is `C³`, the metric is smooth on the spacetime and its value at the point is invertible. -/
lemma connD_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a b : Fin 3) (A : Fin 4) :
    DifferentiableAt ℝ (fun y => connD g ι a b A y) x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hjac : ∀ (C : Fin 4) (c : Fin 3), DifferentiableAt ℝ (fun y => jac34 ι y C c) x :=
    fun C c => jac34_differentiableAt hι2 C c
  have hpd3 : DifferentiableAt ℝ (fun y => pd3 a (fun z => jac34 ι z A b) y) x :=
    pd3_differentiableAt_of_contDiffAt a (jac34_contDiffAt hι A b)
  have hG : ∀ C D : Fin 4, DifferentiableAt ℝ (fun y => christoffel g A C D (ι y)) x :=
    fun C D => christoffel_comp_differentiableAt hs hx (hι2.differentiableAt (by norm_num)) hdet A C D
  have hterm : ∀ C D : Fin 4, DifferentiableAt ℝ
      (fun y => christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) x :=
    fun C D => ((hG C D).mul (hjac C a)).mul (hjac D b)
  have houter : DifferentiableAt ℝ
      (fun y => ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun C y => ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b) (fun C _ => by
        have hinner := DifferentiableAt.sum (u := Finset.univ)
          (A := fun D y => christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
          (fun D _ => hterm C D)
        have hfun : (fun y : Coords3 => ∑ D : Fin 4,
            christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
            = ∑ D : Fin 4, fun y =>
              christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := by
          funext y
          simp
        rw [hfun]
        exact hinner)
    have hfun : (fun y : Coords3 => ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b)
        = ∑ C : Fin 4, fun y => ∑ D : Fin 4,
          christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : connD g ι a b A = fun y => pd3 a (fun z => jac34 ι z A b) y
      + ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g A C D (ι y) * jac34 ι y C a * jac34 ι y D b := rfl
  rw [hshow]
  exact hpd3.add houter

/-- The second fundamental form is differentiable where the immersion is `C³`, the metric is smooth
on the spacetime, its value at the point is invertible and the normal field is differentiable. -/
lemma secondFundForm_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (hdet : (g (ι x)).det ≠ 0) (a b : Fin 3) :
    DifferentiableAt ℝ (fun y => secondFundForm g ι n y a b) x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hg0 : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) :=
    fun A B => ((hs.smooth A B).differentiableOn (by simp)).differentiableAt
      (hs.isOpen.mem_nhds hx)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg0 A B).comp x (hι2.differentiableAt (by norm_num))
  have hconn : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => connD g ι a b A y) x :=
    fun A => connD_differentiableAt hs hx hι hdet a b A
  have hterm : ∀ A B : Fin 4, DifferentiableAt ℝ
      (fun y => g (ι y) A B * connD g ι a b A y * n y B) x :=
    fun A B => ((hg A B).mul (hconn A)).mul (hn B)
  have houter : DifferentiableAt ℝ
      (fun y => ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * connD g ι a b A y * n y B) x := by
    have hsumAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun A y => ∑ B : Fin 4, g (ι y) A B * connD g ι a b A y * n y B) (fun A _ => by
        have hinner := DifferentiableAt.sum (u := Finset.univ)
          (A := fun B y => g (ι y) A B * connD g ι a b A y * n y B)
          (fun B _ => hterm A B)
        have hfun : (fun y : Coords3 => ∑ B : Fin 4, g (ι y) A B * connD g ι a b A y * n y B)
            = ∑ B : Fin 4, fun y => g (ι y) A B * connD g ι a b A y * n y B := by
          funext y
          simp
        rw [hfun]
        exact hinner)
    have hfun : (fun y : Coords3 => ∑ A : Fin 4, ∑ B : Fin 4,
        g (ι y) A B * connD g ι a b A y * n y B)
        = ∑ A : Fin 4, fun y => ∑ B : Fin 4,
          g (ι y) A B * connD g ι a b A y * n y B := by
      funext y
      simp
    rw [hfun]
    exact hsumAll
  have hshow : (fun y => secondFundForm g ι n y a b)
      = fun y => -∑ A : Fin 4, ∑ B : Fin 4,
        g (ι y) A B * connD g ι a b A y * n y B := rfl
  rw [hshow]
  exact houter.neg

noncomputable def Wmat (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun F A => ∑ E : Fin 4, christoffel g F E A (ι x) * jac34 ι x E c

lemma pd3_metric_matrix (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3}
    (hx : ι x ∈ U) (hι : DifferentiableAt ℝ ι x) (c : Fin 3) :
    Matrix.of (fun A B => pd3 c (fun y => g (ι y) A B) x)
      = Matrix.transpose (Wmat g ι c x) * g (ι x) + g (ι x) * Wmat g ι c x := by
  ext A B
  simp only [Matrix.of_apply]
  rw [pd3_metric_eq_christoffel_spacetime hs ι x hx hι A B c]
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

lemma sum_mul_jac34 (ι : Coords3 → Coords) (x : Coords3) (Y : Matrix (Fin 4) (Fin 4) ℝ)
    (a b : Fin 3) :
    ∑ A : Fin 4, ∑ B : Fin 4, Y A B * jac34 ι x A a * jac34 ι x B b
      = (Matrix.transpose (jac34 ι x) * Y * jac34 ι x) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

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

/-- The chart derivative of a slice Christoffel symbol, by the product rule: the derivative of the
inverse metric times the three metric derivatives, plus the inverse metric times the derivative of
those three, with the second derivative of the metric left unevaluated.  This is the expansion the
derivative half of the Gauss bridge consumes.  It needs the slice Christoffel symbols to be
differentiable at `x`, which the identity's own hypotheses do not supply: `ContDiffAt 2` of the
immersion makes the induced metric `C¹` only, so `∂h` can have a kink at `x`, and then both `pd3`
terms of `riemann3` are Lean's junk value `0` (see `scripts/checks/check_gauss_lowered_c3.py`). -/
lemma pd3_christoffel3 (h : Field3) (x : Coords3) (a d b c : Fin 3)
    (hgi : ∀ e : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a e) x)
    (hT : ∀ e : Fin 3, DifferentiableAt ℝ (fun y =>
      pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y) x) :
    pd3 c (christoffel3 h a d b) x
      = (1 / 2 : ℝ) * ∑ e : Fin 3,
          (pd3 c (fun y => ginv3 h y a e) x *
              (pd3 d (fun z => h z e b) x + pd3 b (fun z => h z d e) x
                - pd3 e (fun z => h z d b) x)
            + ginv3 h x a e *
              pd3 c (fun y => pd3 d (fun z => h z e b) y
                + pd3 b (fun z => h z d e) y - pd3 e (fun z => h z d b) y) x) := by
  have hT' : ∀ e : Fin 3, DifferentiableAt ℝ (fun y => ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x :=
    fun e => (hgi e).mul (hT e)
  have hsum : DifferentiableAt ℝ (fun y => ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x := by
    have hAll := DifferentiableAt.sum (u := Finset.univ)
      (A := fun e y => ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (fun e _ => hT' e)
    have hfun : (fun y : Coords3 => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y))
        = ∑ e : Fin 3, fun y => ginv3 h y a e *
          (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
            - pd3 e (fun z => h z d b) y) := by
      funext y
      simp
    rw [hfun]
    exact hAll
  have hchain : pd3 c (fun y => (1 / 2 : ℝ) * ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x
      = (1 / 2 : ℝ) * pd3 c (fun y => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) x := by
    rw [pd3_mul (f := fun _ : Coords3 => (1 / 2 : ℝ))
      (g := fun y => ∑ e : Fin 3, ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (hf := differentiableAt_const _) (hg := hsum)]
    have hc : pd3 c (fun _ : Coords3 => (1 / 2 : ℝ)) x = 0 := by
      simpa using pd3_const (a := c) (c := (1 / 2 : ℝ)) (x := x)
    rw [hc, zero_mul, zero_add]
  have hstep : pd3 c (fun y => ∑ e : Fin 3, ginv3 h y a e *
      (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y)) x
      = ∑ e : Fin 3,
          (pd3 c (fun y => ginv3 h y a e) x *
              (pd3 d (fun z => h z e b) x + pd3 b (fun z => h z d e) x
                - pd3 e (fun z => h z d b) x)
            + ginv3 h x a e *
              pd3 c (fun y => pd3 d (fun z => h z e b) y
                + pd3 b (fun z => h z d e) y - pd3 e (fun z => h z d b) y) x) := by
    rw [pd3_sum_finset (a := c)
      (F := fun e y => ginv3 h y a e *
        (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
          - pd3 e (fun z => h z d b) y)) (x := x) (hF := fun e _ => hT' e)]
    exact Finset.sum_congr rfl fun e _ => pd3_mul c _ _ x (hgi e) (hT e)
  have hdef : christoffel3 h a d b = fun y => (1 / 2 : ℝ) * ∑ e : Fin 3,
      ginv3 h y a e * (pd3 d (fun z => h z e b) y + pd3 b (fun z => h z d e) y
        - pd3 e (fun z => h z d b) y) := rfl
  rw [hdef, hchain, hstep]

lemma connD_symm_spacetime (hs : IsSpacetime U g) {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x) (a b : Fin 3) (A : Fin 4) :
    connD g ι a b A x = connD g ι b a A x := by
  simp only [connD]
  rw [pd3_jac34_comm a b ι A x hι]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [christoffel_symm_spacetime hs hx A D C]
  ring

lemma sum_metric_swap (hs : IsSpacetime U g) (ι : Coords3 → Coords) {x : Coords3}
    (hx : ι x ∈ U) (f j : Fin 4 → ℝ) :
    ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (f A * j B)
      = ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (j A * f B) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [metric_symm hs hx B A]
  ring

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
    fun A => connD_symm_spacetime hs hx hι b a A
  have hs2 : ∀ A : Fin 4, connD g ι d a A x = connD g ι a d A x :=
    fun A => connD_symm_spacetime hs hx hι d a A
  have hs3 : ∀ A : Fin 4, connD g ι d b A x = connD g ι b d A x :=
    fun A => connD_symm_spacetime hs hx hι d b A
  simp only [hs1, hs2, hs3, mul_add, Finset.sum_add_distrib]
  rw [sum_metric_swap hs ι hx (fun A => connD g ι a d A x) (fun B => jac34 ι x B b)]
  ring

lemma pd3_congr {a : Fin 3} {f f' : Coords3 → ℝ} {x : Coords3} (h : f =ᶠ[𝓝 x] f') :
    pd3 a f x = pd3 a f' x := by
  simp only [pd3]
  rw [h.fderiv_eq]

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

lemma gip_smul (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x (c • u) v = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma gip_smul_right (g : MetricField) (x : Coords) (c : ℝ) (u v : Coords) :
    gip g x u (c • v) = c * gip g x u v := by
  simp only [gip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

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

noncomputable def frameAug (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A B => if h : (B : ℕ) < 3 then jac34 ι x A ⟨B, h⟩ else v A

lemma frameAug_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    frameAug ι x v A (Fin.last 3) = v A := by
  simp [frameAug]

lemma frameAug_castSucc (ι : Coords3 → Coords) (x : Coords3) (v : Coords)
    (A : Fin 4) (j : Fin 3) :
    frameAug ι x v A (Fin.castSucc j) = jac34 ι x A j := by
  simp [frameAug]

lemma succAbove_last_eq (j : Fin 3) :
    (Fin.last 3 : Fin 4).succAbove j = Fin.castSucc j :=
  Fin.succAbove_of_castSucc_lt _ _ (by
    show (Fin.castSucc j : Fin 4) < (Fin.last 3 : Fin 4)
    exact j.isLt)

lemma frameAug_submatrix_last (ι : Coords3 → Coords) (x : Coords3) (v : Coords) (A : Fin 4) :
    (frameAug ι x v).submatrix A.succAbove (Fin.last 3).succAbove
      = (frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove := by
  ext i j
  simp only [Matrix.submatrix_apply, succAbove_last_eq, frameAug_castSucc]

noncomputable def cofactor (ι : Coords3 → Coords) (x : Coords3) (A : Fin 4) : ℝ :=
  (-1) ^ ((A : ℕ) + 3) *
    Matrix.det ((frameAug ι x 0).submatrix A.succAbove (Fin.last 3).succAbove)

theorem det_frameAug_eq_sum (ι : Coords3 → Coords) (x : Coords3) (v : Coords) :
    Matrix.det (frameAug ι x v) = ∑ A : Fin 4, cofactor ι x A * v A := by
  rw [Matrix.det_succ_column _ (Fin.last 3)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [frameAug_last, frameAug_submatrix_last, cofactor,
    show ((A : ℕ) + ((Fin.last 3 : Fin 4) : ℕ)) = (A : ℕ) + 3 from rfl]
  ring

noncomputable def cofNormal (g : MetricField) (ι : Coords3 → Coords) (x : Coords3) : Coords :=
  Matrix.mulVec (ginv g (ι x)) (fun A => cofactor ι x A)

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

lemma sum_mul_const_right {f : Fin 4 → Fin 4 → ℝ} (c : ℝ) (u : Fin 4 → ℝ) :
    (∑ A : Fin 4, ∑ B : Fin 4, f A B * (c * u B))
      = c * ∑ A : Fin 4, ∑ B : Fin 4, f A B * u B := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

lemma secondFundForm_smul (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (c : ℝ) (x : Coords3) (a b : Fin 3) :
    secondFundForm g ι (fun y => c • n y) x a b = c * secondFundForm g ι n x a b := by
  simp only [secondFundForm, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_mul_const_right c (fun B => n x B)]
  ring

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

lemma riemann_derivative_contraction_component {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (_hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (E : Fin 4) (b c d : Fin 3) :
    (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (pd C (christoffel g E D B) (ι x) -
        pd D (christoffel g E C B) (ι x))
        * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = (∑ B : Fin 4, ∑ D : Fin 4,
          jac34 ι x B b * jac34 ι x D d *
            pd3 c (fun y => christoffel g E D B (ι y)) x)
        - (∑ B : Fin 4, ∑ C : Fin 4,
            jac34 ι x B b * jac34 ι x C c *
              pd3 d (fun y => christoffel g E C B (ι y)) x) := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have hswap : (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        pd C (christoffel g E D B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = ∑ B : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
            pd C (christoffel g E D B) (ι x) * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d := by
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun D _ => ?_
    have hfac : (∑ C : Fin 4,
        pd C (christoffel g E D B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = jac34 ι x B b * jac34 ι x D d *
            (∑ C : Fin 4,
              pd C (christoffel g E D B) (ι x) * jac34 ι x C c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => by ring
    rw [hfac, (pd3_comp c (christoffel g E D B) ι x (hΓ E D B) hιd).symm]
  · have hswap : (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        pd D (christoffel g E C B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            pd D (christoffel g E C B) (ι x) * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d := rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfac : (∑ D : Fin 4,
        pd D (christoffel g E C B) (ι x) * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = jac34 ι x B b * jac34 ι x C c *
            (∑ D : Fin 4,
              pd D (christoffel g E C B) (ι x) * jac34 ι x D d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hfac, (pd3_comp d (christoffel g E C B) ι x (hΓ E C B) hιd).symm]

lemma riemann_derivative_contraction {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)) := by
  have hcomp := riemann_derivative_contraction_component (g := g) (ι := ι) (x := x)
    hx hι hΓ
  have hL : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ e : Fin 4,
          g (ι x) A e * jac34 ι x A a *
            (∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
              (pd C (christoffel g e D B) (ι x) -
                pd D (christoffel g e C B) (ι x))
                * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d) := by
    simp only [Finset.sum_mul]
    rw [sum_comm_234 (fun A B C D e =>
      (g (ι x) A e *
        (pd C (christoffel g e D B) (ι x) -
          pd D (christoffel g e C B) (ι x)))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)]
    refine Finset.sum_congr rfl fun A _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun C _ => ?_
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [hL]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hcomp e b c d]

lemma connD_sub_pd3 {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (_hx : ι x ∈ U) (_hι : ContDiffAt ℝ 2 ι x)
    (c a : Fin 3) (A : Fin 4) :
    connD g ι c a A x - pd3 c (fun y => jac34 ι y A a) x
      = (Wmat g ι c x * jac34 ι x) A a := by
  rw [connD_unfold]
  ring

lemma quadratic_rhs_matrix {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ E : Fin 4,
      g (ι x) A E * jac34 ι x A a *
        ((∑ F : Fin 4,
            Wmat g ι c x E F *
              (connD g ι d b F x - pd3 d (fun y => jac34 ι y F b) x))
          - (∑ F : Fin 4,
              Wmat g ι d x E F *
                (connD g ι c b F x - pd3 c (fun y => jac34 ι y F b) x))))
      = (Matrix.transpose (jac34 ι x) * g (ι x) *
          ((Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x) *
            jac34 ι x)) a b := by
  have h1 : ∀ F : Fin 4,
      connD g ι d b F x - pd3 d (fun y => jac34 ι y F b) x
        = (Wmat g ι d x * jac34 ι x) F b :=
    fun F => connD_sub_pd3 hx hι d b F
  have h2 : ∀ F : Fin 4,
      connD g ι c b F x - pd3 c (fun y => jac34 ι y F b) x
        = (Wmat g ι c x * jac34 ι x) F b :=
    fun F => connD_sub_pd3 hx hι c b F
  simp only [h1, h2]
  have hWc : ∀ E : Fin 4,
      (∑ F : Fin 4, Wmat g ι c x E F *
        (Wmat g ι d x * jac34 ι x) F b)
        = (Wmat g ι c x * (Wmat g ι d x * jac34 ι x)) E b :=
    fun E => (Matrix.mul_apply).symm
  have hWd : ∀ E : Fin 4,
      (∑ F : Fin 4, Wmat g ι d x E F *
        (Wmat g ι c x * jac34 ι x) F b)
        = (Wmat g ι d x * (Wmat g ι c x * jac34 ι x)) E b :=
    fun E => (Matrix.mul_apply).symm
  simp only [hWc, hWd]
  rw [← Matrix.mul_assoc (Wmat g ι c x) (Wmat g ι d x) (jac34 ι x)]
  rw [← Matrix.mul_assoc (Wmat g ι d x) (Wmat g ι c x) (jac34 ι x)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← sum_connD_second ι x (Wmat g ι c x * Wmat g ι d x) (g (ι x)) a b]
  rw [← sum_connD_second ι x (Wmat g ι d x * Wmat g ι c x) (g (ι x)) a b]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]

lemma sum3_rot (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c := by
  have h1 : (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, f a b c :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  exact h1.trans Finset.sum_comm

lemma sum_jac_christoffel {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (c d : Fin 3) (e B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
      = (Wmat g ι c x * Wmat g ι d x) e B := by
  calc (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
        (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
      = ∑ C : Fin 4, ∑ D : Fin 4, ∑ f : Fin 4,
          jac34 ι x C c * jac34 ι x D d *
            (christoffel g e C f (ι x) * christoffel g f D B (ι x)) :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by
          rw [Finset.mul_sum]
    _ = ∑ f : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          jac34 ι x C c * jac34 ι x D d *
            (christoffel g e C f (ι x) * christoffel g f D B (ι x)) :=
        sum3_rot (fun C D f => jac34 ι x C c * jac34 ι x D d *
          (christoffel g e C f (ι x) * christoffel g f D B (ι x)))
    _ = ∑ f : Fin 4,
          (∑ C : Fin 4, christoffel g e C f (ι x) * jac34 ι x C c) *
            (∑ D : Fin 4, christoffel g f D B (ι x) * jac34 ι x D d) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring
    _ = ∑ f : Fin 4, Wmat g ι c x e f * Wmat g ι d x f B := by
        simp only [Wmat, Matrix.of_apply]
    _ = (Wmat g ι c x * Wmat g ι d x) e B := (Matrix.mul_apply).symm

lemma sum2_swap (f : Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, f a b) = ∑ a : Fin 4, ∑ b : Fin 4, f b a := by
  rw [Finset.sum_comm]

lemma sum_jac_christoffel_sub {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (c d : Fin 3) (e B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
       (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x))))
      = (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x) e B := by
  have hsplit : (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
      ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
       (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x))))
      = (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
          (∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)))
        - ∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
          (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h2 : (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
        (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
      = (Wmat g ι d x * Wmat g ι c x) e B := by
    rw [sum2_swap (fun C D => jac34 ι x C c * jac34 ι x D d *
      (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))]
    rw [← sum_jac_christoffel (c := d) (d := c) (e := e) (B := B)]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring
  rw [hsplit, Matrix.sub_apply, sum_jac_christoffel c d e B, h2]

lemma quadratic_lhs_entry {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (a b c d : Fin 3) (A B : Fin 4) :
    (∑ C : Fin 4, ∑ D : Fin 4, ∑ e : Fin 4,
      g (ι x) A e *
        ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
         (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
        * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = (g (ι x) * (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) A B
          * jac34 ι x A a * jac34 ι x B b := by
  rw [sum3_rot (fun C D e => g (ι x) A e *
        ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
         (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
        * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)]
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : (∑ C : Fin 4, ∑ D : Fin 4,
        g (ι x) A e *
          ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
           (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))
          * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d)
      = g (ι x) A e * jac34 ι x A a * jac34 ι x B b *
          (∑ C : Fin 4, ∑ D : Fin 4, jac34 ι x C c * jac34 ι x D d *
            ((∑ f : Fin 4, christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
             (∑ f : Fin 4, christoffel g e D f (ι x) * christoffel g f C B (ι x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  rw [h, sum_jac_christoffel_sub c d e B]
  ring

lemma quadratic_lhs_matrix {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (_hx : ι x ∈ U) (_hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        ((∑ f : Fin 4,
            christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
          (∑ f : Fin 4,
            christoffel g e D f (ι x) * christoffel g f C B (ι x))))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (Matrix.transpose (jac34 ι x) * (g (ι x) *
          (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) *
            jac34 ι x) a b := by
  rw [← sum_mul_jac34 ι x
    (g (ι x) * (Wmat g ι c x * Wmat g ι d x - Wmat g ι d x * Wmat g ι c x)) a b]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    quadratic_lhs_entry a b c d A B

lemma riemann_quadratic_contraction {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (∑ e : Fin 4, g (ι x) A e *
        ((∑ f : Fin 4,
            christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
          (∑ f : Fin 4,
            christoffel g e D f (ι x) * christoffel g f C B (ι x))))
        * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ F : Fin 4,
                Wmat g ι c x E F *
                  (connD g ι d b F x -
                    pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by
  rw [quadratic_lhs_matrix hx hι a b c d, quadratic_rhs_matrix hx hι a b c d]
  simp only [Matrix.mul_assoc]

lemma riemann_pullback_eq_connD_values {U : Set Coords} {g : MetricField}
    {ι : Coords3 → Coords} {x : Coords3} (_hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ E : Fin 4,
          g (ι x) A E * jac34 ι x A a *
            ((∑ B : Fin 4, ∑ D : Fin 4,
                jac34 ι x B b * jac34 ι x D d *
                  pd3 c (fun y => christoffel g E D B (ι y)) x)
              - (∑ B : Fin 4, ∑ C : Fin 4,
                  jac34 ι x B b * jac34 ι x C c *
                    pd3 d (fun y => christoffel g E C B (ι y)) x)
              + (∑ F : Fin 4,
                  Wmat g ι c x E F *
                    (connD g ι d b F x -
                      pd3 d (fun y => jac34 ι y F b) x))
              - (∑ F : Fin 4,
                  Wmat g ι d x E F *
                    (connD g ι c b F x -
                      pd3 c (fun y => jac34 ι y F b) x))) := by
  have hexp : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
      = (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          (∑ e : Fin 4, g (ι x) A e *
            (pd C (christoffel g e D B) (ι x) -
              pd D (christoffel g e C B) (ι x)))
            * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * jac34 ι x D d)
        + (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            (∑ e : Fin 4, g (ι x) A e *
              ((∑ f : Fin 4,
                  christoffel g e C f (ι x) * christoffel g f D B (ι x)) -
                (∑ f : Fin 4,
                  christoffel g e D f (ι x) * christoffel g f C B (ι x))))
              * jac34 ι x A a * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d) := by
    simp only [riemannLower, riemann, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, add_mul,
      sub_mul]
    ring
  rw [hexp, riemann_derivative_contraction hx hι hΓ a b c d,
    riemann_quadratic_contraction hx hι a b c d, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  ring

/-- One derivative slot of the chart curvature, contracted against its frame column, is the slice
derivative of the same Christoffel symbol: this is the chain rule `pd3_comp` with the frame factor
pulled out of the sum. -/
lemma sum_jac_mul_pd (ι : Coords3 → Coords) (x : Coords3)
    (hι : DifferentiableAt ℝ ι x) (φ : Coords → ℝ) (hφ : DifferentiableAt ℝ φ (ι x))
    (a : Fin 3) :
    (∑ A : Fin 4, jac34 ι x A a * pd A φ (ι x))
      = pd3 a (fun y => φ (ι y)) x := by
  rw [pd3_comp a φ ι x hφ hι]
  exact Finset.sum_congr rfl fun A _ => mul_comm _ _

/-- The two-leg pullback of the mixed chart curvature: contracting `riemann g E D A B` against the
frame columns `a` and `b` moves both derivative slots onto the slice, where the chain rule turns
`∂ Γ` into `pd3` of the Christoffel symbols composed with the immersion.  Only the quadratic part
keeps the ambient Christoffel symbols. -/
lemma riemann_pullback_two_legs (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (hι : DifferentiableAt ℝ ι x)
    (hΓ : ∀ A B C : Fin 4, DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (E D : Fin 4) (a b : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4,
      jac34 ι x A a * jac34 ι x B b * riemann g E D A B (ι x))
      = (∑ B : Fin 4, jac34 ι x B b *
            pd3 a (fun y => christoffel g E B D (ι y)) x)
        - (∑ A : Fin 4, jac34 ι x A a *
            pd3 b (fun y => christoffel g E A D (ι y)) x)
        + (∑ A : Fin 4, ∑ B : Fin 4, jac34 ι x A a * jac34 ι x B b *
            (∑ e : Fin 4, christoffel g E A e (ι x) * christoffel g e B D (ι x)))
        - (∑ A : Fin 4, ∑ B : Fin 4, jac34 ι x A a * jac34 ι x B b *
            (∑ e : Fin 4, christoffel g E B e (ι x) * christoffel g e A D (ι x))) := by
  -- the first derivative term, folded over `B`
  have hfirst :
      (∑ A : Fin 4, ∑ B : Fin 4,
        jac34 ι x A a * jac34 ι x B b * pd A (christoffel g E B D) (ι x))
        = ∑ B : Fin 4, jac34 ι x B b *
            pd3 a (fun y => christoffel g E B D (ι y)) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    calc (∑ A : Fin 4, jac34 ι x A a * jac34 ι x B b * pd A (christoffel g E B D) (ι x))
        = ∑ A : Fin 4,
            jac34 ι x B b * (jac34 ι x A a * pd A (christoffel g E B D) (ι x)) := by
          exact Finset.sum_congr rfl fun A _ => by ring
      _ = jac34 ι x B b *
            (∑ A : Fin 4, jac34 ι x A a * pd A (christoffel g E B D) (ι x)) := by
          rw [Finset.mul_sum]
      _ = jac34 ι x B b * pd3 a (fun y => christoffel g E B D (ι y)) x := by
          rw [sum_jac_mul_pd ι x hι (christoffel g E B D) (hΓ E B D) a]
  -- the second derivative term, folded over `A`
  have hsecond :
      (∑ A : Fin 4, ∑ B : Fin 4,
        jac34 ι x A a * jac34 ι x B b * pd B (christoffel g E A D) (ι x))
        = ∑ A : Fin 4, jac34 ι x A a *
            pd3 b (fun y => christoffel g E A D (ι y)) x := by
    refine Finset.sum_congr rfl fun A _ => ?_
    calc (∑ B : Fin 4, jac34 ι x A a * jac34 ι x B b * pd B (christoffel g E A D) (ι x))
        = ∑ B : Fin 4,
            jac34 ι x A a * (jac34 ι x B b * pd B (christoffel g E A D) (ι x)) := by
          exact Finset.sum_congr rfl fun B _ => by ring
      _ = jac34 ι x A a *
            (∑ B : Fin 4, jac34 ι x B b * pd B (christoffel g E A D) (ι x)) := by
          rw [Finset.mul_sum]
      _ = jac34 ι x A a * pd3 b (fun y => christoffel g E A D (ι y)) x := by
          rw [sum_jac_mul_pd ι x hι (christoffel g E A D) (hΓ E A D) b]
  simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hfirst, hsecond]

/-- The second covariant derivative of the frame along the slice: `∇_c ∇_d J_b`, the covariant
derivative of `connD` itself.  This is the object the commutator identity is stated with; both the
Codazzi equation and the second-order Gauss identity are consequences of that identity, which is why
neither can be assembled without it. -/
noncomputable def connDD (g : MetricField) (ι : Coords3 → Coords) (c d b : Fin 3) (A : Fin 4)
    (x : Coords3) : ℝ :=
  pd3 c (fun y => connD g ι d b A y) x
    + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x

/-- The second covariant derivative is the first one applied to the first: no new data enters, only
the chart derivative and the connection matrix. -/
lemma connDD_eq (g : MetricField) (ι : Coords3 → Coords) (c d b : Fin 3) (A : Fin 4)
    (x : Coords3) :
    connDD g ι c d b A x
      = pd3 c (fun y => connD g ι d b A y) x
        + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x := rfl

/-- The second covariant derivative expanded through the Gauss formula.  Since `connD` is the sum of
the slice Christoffel term and the second-fundamental-form term, its chart derivative splits into the
derivative of the first and the derivative of the second, and no second derivative of the immersion
appears.  The two derivatives are kept unevaluated here; `pd3_sum_christoffel_jac` and
`pd3_secondFundForm_normal` evaluate them. -/
lemma connDD_expand {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (himm : ∀ y : Coords3, ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι y) v ≠ 0)
    (hnorm : ∀ y : Coords3, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ y : Coords3, gip g (ι y) (n y) (n y) = -1)
    (hdet : (g (ι x)).det ≠ 0) (c d b : Fin 3) (A : Fin 4) :
    connDD g ι c d b A x
      = pd3 c (fun y => ∑ c' : Fin 3,
            christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x
        + pd3 c (fun y => secondFundForm g ι n y d b * n y A) x
        + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hhdet : (inducedMetric g ι x).det ≠ 0 :=
    (inducedMetric_isUnit_det_slice hs ι n x hx (himm x) (hnorm x) (hunit x)).ne_zero
  have hcont : ContinuousAt ι x := (hι.differentiableAt (by norm_num)).continuousAt
  have hu : ∀ᶠ y in 𝓝 x, ι y ∈ U := hcont.preimage_mem_nhds (hs.isOpen.mem_nhds hx)
  have hevC : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ι y :=
    (hι.eventually (by simp)).mono fun y hy => hy.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have heq : (fun y => connD g ι d b A y) =ᶠ[𝓝 x] fun y =>
      (∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
        + secondFundForm g ι n y d b * n y A := by
    filter_upwards [hu, hevC] with y hy hcy
    exact gauss_formula hs ι n y hy hcy (himm y) (hnorm y) (hunit y) d b A
  have hdiffΓ : ∀ c' : Fin 3,
      DifferentiableAt ℝ (fun y => christoffel3 (inducedMetric g ι) c' d b y) x :=
    fun c' => christoffel3_inducedMetric_differentiableAt hs hx hι hhdet c' d b
  have hdiffJ : ∀ c' : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A c') x :=
    fun c' => jac34_differentiableAt hι2 A c'
  have hdiffS : DifferentiableAt ℝ
      (fun y => ∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x := by
    have hall := DifferentiableAt.sum (u := Finset.univ)
      (A := fun c' y => christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
      (fun c' _ => (hdiffΓ c').mul (hdiffJ c'))
    have hfun : (fun y : Coords3 =>
        ∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
        = ∑ c' : Fin 3, fun y =>
          christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c' := rfl
    rw [hfun]
    exact hall
  have hdiffK : DifferentiableAt ℝ (fun y => secondFundForm g ι n y d b) x :=
    secondFundForm_differentiableAt hs hx hι hn hdet d b
  have hdiffN : DifferentiableAt ℝ (fun y => n y A) x := hn A
  rw [connDD_eq, pd3_congr heq]
  have h1 : pd3 c (fun y =>
      (∑ c' : Fin 3, christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
        + secondFundForm g ι n y d b * n y A) x
      = pd3 c (fun y => ∑ c' : Fin 3,
          christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x
        + pd3 c (fun y => secondFundForm g ι n y d b * n y A) x :=
    pd3_add (a := c)
      (f := fun y => ∑ c' : Fin 3,
        christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c')
      (g := fun y => secondFundForm g ι n y d b * n y A) x hdiffS (hdiffK.mul hdiffN)
  rw [h1]

/-- The product rule inside the slice sum: the derivative of `Γ³_{c'db} J^A_{c'}` acts once on the
symbol and once on the Jacobian. -/
lemma pd3_sum_christoffel_jac {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ y : Coords3, ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι y) v ≠ 0)
    (hnorm : ∀ y : Coords3, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ y : Coords3, gip g (ι y) (n y) (n y) = -1)
    (c d b : Fin 3) (A : Fin 4) :
    pd3 c (fun y => ∑ c' : Fin 3,
        christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') x
      = ∑ c' : Fin 3,
          (pd3 c (fun y => christoffel3 (inducedMetric g ι) c' d b y) x * jac34 ι x A c'
            + christoffel3 (inducedMetric g ι) c' d b x
              * pd3 c (fun y => jac34 ι y A c') x) := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hhdet : (inducedMetric g ι x).det ≠ 0 :=
    (inducedMetric_isUnit_det_slice hs ι n x hx (himm x) (hnorm x) (hunit x)).ne_zero
  have hdiffΓ : ∀ c' : Fin 3,
      DifferentiableAt ℝ (fun y => christoffel3 (inducedMetric g ι) c' d b y) x :=
    fun c' => christoffel3_inducedMetric_differentiableAt hs hx hι hhdet c' d b
  have hdiffJ : ∀ c' : Fin 3, DifferentiableAt ℝ (fun y => jac34 ι y A c') x :=
    fun c' => jac34_differentiableAt hι2 A c'
  rw [pd3_sum_finset (a := c)
    (F := fun c' y => christoffel3 (inducedMetric g ι) c' d b y * jac34 ι y A c') (x := x)
    (hF := fun c' _ => (hdiffΓ c').mul (hdiffJ c'))]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [pd3_mul (f := fun y => christoffel3 (inducedMetric g ι) c' d b y)
    (g := fun y => jac34 ι y A c') (hf := hdiffΓ c') (hg := hdiffJ c')]

/-- The product rule on the second-fundamental-form term: the derivative of `k_{db} n^A` acts once
on `k` and once on the normal. -/
lemma pd3_secondFundForm_normal {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (hdet : (g (ι x)).det ≠ 0) (c d b : Fin 3) (A : Fin 4) :
    pd3 c (fun y => secondFundForm g ι n y d b * n y A) x
      = pd3 c (fun y => secondFundForm g ι n y d b) x * n x A
        + secondFundForm g ι n x d b * pd3 c (fun y => n y A) x := by
  have hdiffK : DifferentiableAt ℝ (fun y => secondFundForm g ι n y d b) x :=
    secondFundForm_differentiableAt hs hx hι hn hdet d b
  have hdiffN : DifferentiableAt ℝ (fun y => n y A) x := hn A
  rw [pd3_mul (f := fun y => secondFundForm g ι n y d b) (g := fun y => n y A)
    (hf := hdiffK) (hg := hdiffN)]

/-- The second covariant derivative fully evaluated through the Gauss formula: the derivative acts on
the slice Christoffel symbols, the Jacobian, `k` and the normal, while the connection term is left as
it stands.  This is the shape the commutator identity cancels terms in. -/
lemma connDD_expand_two {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x)
    (himm : ∀ y : Coords3, ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι y) v ≠ 0)
    (hnorm : ∀ y : Coords3, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ y : Coords3, gip g (ι y) (n y) (n y) = -1)
    (hdet : (g (ι x)).det ≠ 0) (c d b : Fin 3) (A : Fin 4) :
    connDD g ι c d b A x
      = (∑ c' : Fin 3, (pd3 c (fun y => christoffel3 (inducedMetric g ι) c' d b y) x
            * jac34 ι x A c'
          + christoffel3 (inducedMetric g ι) c' d b x * pd3 c (fun y => jac34 ι y A c') x))
        + (pd3 c (fun y => secondFundForm g ι n y d b) x * n x A
          + secondFundForm g ι n x d b * pd3 c (fun y => n y A) x)
        + ∑ F : Fin 4, Wmat g ι c x A F * connD g ι d b F x := by
  rw [connDD_expand hs hx hι hn himm hnorm hunit hdet,
    pd3_sum_christoffel_jac hs hx hι himm hnorm hunit,
    pd3_secondFundForm_normal hs hx hι hn hdet]

/-! ## F. The curvature of the pulled-back connection

The second covariant derivative `connDD` is the ambient connection applied twice along the slice, so
its commutator is the pullback of the ambient Riemann tensor.  That identity is what both the Codazzi
equation and the `C³` Gauss identity are consequences of.  The computation is carried out here on the
matrices `Dmat` (the derivative of the Jacobian) and `dW` (the derivative of the connection matrix),
using that `connD` is `Dmat + Wmat * jac34`: the second derivatives of the immersion cancel between
the two orders because mixed chart derivatives commute, and what survives is the curvature matrix. -/

/-- The derivative of the Jacobian in the slice direction `c`, as a `4 × 3` matrix. -/
noncomputable def Dmat (_g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun A b => pd3 c (fun y => jac34 ι y A b) x

/-- The derivative of the connection matrix `Wmat g ι c` in the slice direction `a`. -/
noncomputable def dW (g : MetricField) (ι : Coords3 → Coords) (a c : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun A F => pd3 a (fun y => Wmat g ι c y A F) x

/-- The connection matrix of the slice is differentiable where the immersion is `C²`, the metric is
smooth and its value at the point is invertible. -/
lemma Wmat_differentiableAt {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hdet : (g (ι x)).det ≠ 0) (c : Fin 3) (A F : Fin 4) :
    DifferentiableAt ℝ (fun y => Wmat g ι c y A F) x := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hterm : ∀ E : Fin 4, DifferentiableAt ℝ
      (fun y => christoffel g A E F (ι y) * jac34 ι y E c) x :=
    fun E => (christoffel_comp_differentiableAt hs hx hιd hdet A E F).mul
      (jac34_differentiableAt hι E c)
  have hall := DifferentiableAt.sum (u := Finset.univ)
    (A := fun E y => christoffel g A E F (ι y) * jac34 ι y E c) (fun E _ => hterm E)
  have hfun : (fun y => Wmat g ι c y A F)
      = ∑ E : Fin 4, fun y => christoffel g A E F (ι y) * jac34 ι y E c := by
    funext y
    simp [Wmat, Matrix.of_apply]
  rw [hfun]
  exact hall

/-- `connD` in matrix form is `Dmat + Wmat * jac34`. -/
lemma connDMat_eq (g : MetricField) (ι : Coords3 → Coords) (c : Fin 3) (x : Coords3) :
    connDMat g ι c x = Dmat g ι c x + Wmat g ι c x * jac34 ι x := by
  ext A b
  simp only [connDMat, Dmat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, connD_unfold]

/-- The derivative of `connD` in matrix form: the derivative acts on the Jacobian derivative, on the
connection matrix and on the Jacobian.  This is the product rule `connD = Dmat + Wmat * jac34`. -/
lemma pd3_connDMat_eq {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a c : Fin 3) :
    (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 a (fun y => connD g ι c b A y) x)
      = (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 a (fun y => (Dmat g ι c y) A b) x)
        + dW g ι a c x * jac34 ι x + Wmat g ι c x * Dmat g ι a x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  ext A b
  simp only [Matrix.of_apply, Matrix.add_apply]
  have hcongr : (fun y => connD g ι c b A y)
      = fun y => (Dmat g ι c y) A b + (Wmat g ι c y * jac34 ι y) A b := by
    funext y
    simp only [Dmat, connD_unfold, Matrix.of_apply]
  have h1 : DifferentiableAt ℝ (fun y => (Dmat g ι c y) A b) x := by
    simpa [Dmat] using pd3_differentiableAt_of_contDiffAt c (jac34_contDiffAt hι A b)
  have h2 : DifferentiableAt ℝ (fun y => (Wmat g ι c y * jac34 ι y) A b) x := by
    have hsum := DifferentiableAt.sum (u := Finset.univ)
      (A := fun F y => Wmat g ι c y A F * jac34 ι y F b)
      (fun F _ => (Wmat_differentiableAt hs hx hι2 hdet c A F).mul
        (jac34_differentiableAt hι2 F b))
    have hfun : (fun y => (Wmat g ι c y * jac34 ι y) A b)
        = ∑ F : Fin 4, fun y => Wmat g ι c y A F * jac34 ι y F b := by
      funext y
      simp [Matrix.mul_apply]
    rwa [hfun]
  have hWJ : pd3 a (fun y => (Wmat g ι c y * jac34 ι y) A b) x
      = (dW g ι a c x * jac34 ι x) A b + (Wmat g ι c x * Dmat g ι a x) A b := by
    have hentry : (fun y => (Wmat g ι c y * jac34 ι y) A b)
        = fun y => ∑ F : Fin 4, Wmat g ι c y A F * jac34 ι y F b := by
      funext y
      simp [Matrix.mul_apply]
    have hdiff : ∀ F : Fin 4,
        DifferentiableAt ℝ (fun y => Wmat g ι c y A F * jac34 ι y F b) x :=
      fun F => (Wmat_differentiableAt hs hx hι2 hdet c A F).mul (jac34_differentiableAt hι2 F b)
    rw [hentry, pd3_sum_finset (a := a)
      (F := fun F y => Wmat g ι c y A F * jac34 ι y F b) (x := x) (hF := fun F _ => hdiff F)]
    rw [Finset.sum_congr rfl (fun F (_ : F ∈ (Finset.univ : Finset (Fin 4))) =>
      pd3_mul (a := a) (f := fun y => Wmat g ι c y A F) (g := fun y => jac34 ι y F b)
        (hf := Wmat_differentiableAt hs hx hι2 hdet c A F) (hg := jac34_differentiableAt hι2 F b))]
    rw [Finset.sum_add_distrib, Matrix.mul_apply, Matrix.mul_apply]
    simp only [dW, Dmat, Matrix.of_apply]
  rw [hcongr, pd3_add a _ _ x h1 h2, hWJ]
  ring

/-- The two orders of the derivative of the Jacobian derivative agree: mixed chart derivatives of a
`C²` field commute, and `∂_b ι` is `C²` because `ι` is `C³`. -/
lemma pd3_Dmat_comm {ι : Coords3 → Coords} {x : Coords3} (hι : ContDiffAt ℝ 3 ι x)
    (a d : Fin 3) :
    (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 a (fun y => (Dmat g ι d y) A b) x)
      = (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 d (fun y => (Dmat g ι a y) A b) x) := by
  ext A b
  simp only [Matrix.of_apply, Dmat]
  exact pd3_pd3_comm (a := a) (b := d) (f := fun z => jac34 ι z A b) x (jac34_contDiffAt hι A b)

/-- The curvature matrix of the pulled-back connection: the derivative of the connection matrix plus
its quadratic commutator. -/
noncomputable def curvW (g : MetricField) (ι : Coords3 → Coords) (a d : Fin 3) (x : Coords3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  dW g ι a d x - dW g ι d a x
    + (Wmat g ι a x * Wmat g ι d x - Wmat g ι d x * Wmat g ι a x)

/-- The commutator of the second covariant derivative is the curvature matrix times the Jacobian.
This is `(∇_a ∇_d J_b - ∇_d ∇_a J_b)` computed in the frame: the second derivatives of the immersion
cancel against each other, the two cross terms of the product rule cancel, and the derivative and
quadratic parts of the connection's curvature remain. -/
lemma connDD_sub_eq_curvW {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d : Fin 3) :
    (Matrix.of fun (A : Fin 4) (b : Fin 3) => connDD g ι a d b A x)
        - (Matrix.of fun (A : Fin 4) (b : Fin 3) => connDD g ι d a b A x)
      = curvW g ι a d x * jac34 ι x := by
  have hconn : ∀ p q : Fin 3,
      (Matrix.of fun (A : Fin 4) (b : Fin 3) => connDD g ι p q b A x)
        = (Matrix.of fun (A : Fin 4) (b : Fin 3) => pd3 p (fun y => connD g ι q b A y) x)
          + Wmat g ι p x * connDMat g ι q x := by
    intro p q
    ext A b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.of_apply, connDD_eq]
    rfl
  rw [hconn a d, hconn d a,
    pd3_connDMat_eq hs hx hι hdet a d, pd3_connDMat_eq hs hx hι hdet d a,
    connDMat_eq g ι d x, connDMat_eq g ι a x, pd3_Dmat_comm (g := g) hι a d, curvW]
  ext A b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  ring

/-- The commutator of the second covariant derivative, entrywise. -/
lemma connDD_sub_eq_curvW_apply {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {x : Coords3} (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d b : Fin 3) (A : Fin 4) :
    connDD g ι a d b A x - connDD g ι d a b A x = (curvW g ι a d x * jac34 ι x) A b := by
  have h := congrFun (congrFun (connDD_sub_eq_curvW hs hx hι hdet a d) A) b
  simpa [Matrix.sub_apply] using h

end

/- inlined from `Gravitation.WeakCosmicCensorship.Symmetry` -/
section


open Filter Set Topology StrongCosmicCensorship

/-! ## A. Antisymmetry of the chart Riemann tensor in its last two indices

`riemann g a b c d x` is `∂_c Γ^a_{db} - ∂_d Γ^a_{cb}` plus a pair of quadratic terms that
swaps with `c` and `d`, so exchanging `c` and `d` is manifestly a sign change and needs no
hypothesis.  Antisymmetry in the *first* two indices is a different matter: it is equivalent to
metric compatibility and needs the `∂Γ` expansion. -/

lemma riemann_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x = - riemann g a b d c x := by
  simp only [riemann]
  ring

lemma riemannLower_antisymm_last (g : MetricField) (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = - riemannLower g a b d c x := by
  simp only [riemannLower]
  calc ∑ e : Fin 4, g x a e * riemann g e b c d x
      = ∑ e : Fin 4, -(g x a e * riemann g e b d c x) :=
        Finset.sum_congr rfl fun e _ => by rw [riemann_antisymm_last, mul_neg]
    _ = - ∑ e : Fin 4, g x a e * riemann g e b d c x := by
        simp [Finset.sum_neg_distrib]

/-! ## B. The quadratic part of the double contraction

Contracting the quadratic term of the Gauss equation with the induced inverse metric gives
`(tr k)^2 - k·k`, which is the extrinsic part of `2G_nn`.  The identity is pure algebra in `k`,
using only that `k` and the induced inverse metric are symmetric; with three dimensions it can be
checked by expanding the sums into their nine-terms and closing by `ring`. -/

lemma contraction_quadratic (h k : Field3) (x : Coords3)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d * (k x a c * k x b d - k x a d * k x b c))
      = (tr3 h k x) ^ 2 - kNormSq3 h k x := by
  simp only [tr3, kNormSq3, Fin.sum_univ_three]
  simp only [hk 1 0, hk 2 0, hk 2 1, hg 1 0, hg 2 0, hg 2 1]
  ring

/-! ## C. Antisymmetry of the lowered Riemann tensor in its first pair

`R_{abcd} + R_{bacd} = 0` is not a formal identity: after unfolding, every `∂Γ` term is matched
against a quadratic term, and only metric compatibility makes them cancel.  The proof differentiates
metric compatibility once more, which produces the six-term expansion `pd_pd_g_expansion` of
`∂_p ∂_q g_{ασ}`, then compares the expansions for `(p, q) = (c, d)` and `(d, c)`, whose difference
vanishes because the mixed second derivatives of a `C^2` field commute.  The four `cubic_` lemmas are
the bookkeeping that brings the quadratic terms of that difference into the shape in which
`R_{abcd} + R_{bacd}` presents them, which is `riemannLower_add_expansion`. -/

/-- The second chart derivative of the metric, in component form: differentiating
`∂_q g_{ασ} = ∑_β Γ^β_{qα} g_{βσ} + ∑_β Γ^β_{qσ} g_{αβ}` with the product rule and using metric
compatibility on the remaining metric factors. -/
lemma pd_pd_g_expansion (g : MetricField) (x : Coords) (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (α σ p q : Fin 4) :
    pd p (fun y => pd q (fun z => g z α σ) y) x =
      (∑ β, pd p (christoffel g β q α) x * g x β σ)
        + (∑ β, pd p (christoffel g β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p β x * g x γ σ)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p σ x * g x β γ)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p α x * g x γ β)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p β x * g x α γ) := by
  have hgD : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt (by norm_num)
  rw [pd_congr_nhds p (fun y => pd q (fun z => g z α σ) y)
    (fun y => (∑ β, christoffel g β q α y * g y β σ)
      + ∑ β, christoffel g β q σ y * g y α β) x
    (pd_metric_eq_christoffel_nhds g x hdet hsym q α σ)]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q α y * g y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q σ y * g y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [pd_add p (fun y => ∑ β, christoffel g β q α y * g y β σ)
      (fun y => ∑ β, christoffel g β q σ y * g y α β) x h1 h2,
    pd_sum p (fun β y => christoffel g β q α y * g y β σ) x
      (fun β => (hΓD β q α).fun_mul (hgD β σ)),
    pd_sum p (fun β y => christoffel g β q σ y * g y α β) x
      (fun β => (hΓD β q σ).fun_mul (hgD α β))]
  have hβ : ∀ β : Fin 4, pd p (fun y => g y β σ) x =
      (∑ γ, christoffel g γ p β x * g x γ σ) + ∑ γ, christoffel g γ p σ x * g x β γ :=
    fun β => pd_metric_eq_christoffel (g := g) (x := x) (hdet x) hsym p β σ
  have hβ' : ∀ β : Fin 4, pd p (fun y => g y α β) x =
      (∑ γ, christoffel g γ p α x * g x γ β) + ∑ γ, christoffel g γ p β x * g x α γ :=
    fun β => pd_metric_eq_christoffel (g := g) (x := x) (hdet x) hsym p α β
  have hm1 : ∀ β : Fin 4, pd p (fun y => christoffel g β q α y * g y β σ) x =
      pd p (christoffel g β q α) x * g x β σ +
        christoffel g β q α x * ((∑ γ, christoffel g γ p β x * g x γ σ) +
          ∑ γ, christoffel g γ p σ x * g x β γ) := by
    intro β
    rw [pd_mul p (christoffel g β q α) (fun y => g y β σ) x (hΓD β q α) (hgD β σ), hβ β]
  have hm2 : ∀ β : Fin 4, pd p (fun y => christoffel g β q σ y * g y α β) x =
      pd p (christoffel g β q σ) x * g x α β +
        christoffel g β q σ x * ((∑ γ, christoffel g γ p α x * g x γ β) +
          ∑ γ, christoffel g γ p β x * g x α γ) := by
    intro β
    rw [pd_mul p (christoffel g β q σ) (fun y => g y α β) x (hΓD β q σ) (hgD α β), hβ' β]
  simp only [hm1, hm2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

private lemma cubic_cross_one (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d a x * christoffel g γ c b x * g x β γ) =
      (∑ β, ∑ γ, christoffel g β c b x * christoffel g γ d a x * g x γ β) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hg0 γ β]
  ring

private lemma cubic_cross_two (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (_hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d b x * christoffel g γ c a x * g x γ β) =
      (∑ β, ∑ γ, christoffel g β c a x * christoffel g γ d b x * g x β γ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

private lemma cubic_swap_one (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d a x * christoffel g γ c β x * g x γ b) =
      (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hg0 b β]
  ring

private lemma cubic_swap_two (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β c a x * christoffel g γ d β x * g x γ b) =
      (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hg0 b β]
  ring

private lemma cubic_swap_three (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (_hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β d b x * christoffel g γ c β x * g x a γ) =
      (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

private lemma cubic_swap_four (g : MetricField) (x : Coords) (a b c d : Fin 4)
    (_hg0 : ∀ u v : Fin 4, g x u v = g x v u) :
    (∑ β, ∑ γ, christoffel g β c b x * christoffel g γ d β x * g x a γ) =
      (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

/-- The commutator `∂_c ∂_d g_{ab} - ∂_d ∂_c g_{ab}` of the mixed second derivatives of the metric,
written out with the six-term expansion and the quadratic terms collected. -/
private lemma pd_pd_g_commutator_expansion (g : MetricField) (x : Coords)
    (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (a b c d : Fin 4) :
    pd c (fun y => pd d (fun z => g z a b) y) x -
        pd d (fun y => pd c (fun z => g z a b) y) x =
      (∑ β, pd c (christoffel g β d a) x * g x β b)
        + (∑ β, pd c (christoffel g β d b) x * g x a β)
        + (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x)
        + (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x)
        - (∑ β, pd d (christoffel g β c a) x * g x β b)
        - (∑ β, pd d (christoffel g β c b) x * g x a β)
        - (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x)
        - (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  have hg0 : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  rw [pd_pd_g_expansion g x hdet hsym hgC2 hΓD a b c d,
    pd_pd_g_expansion g x hdet hsym hgC2 hΓD a b d c,
    cubic_cross_one g x a b c d hg0, cubic_cross_two g x a b c d hg0,
    cubic_swap_one g x a b c d hg0, cubic_swap_two g x a b c d hg0,
    cubic_swap_three g x a b c d hg0, cubic_swap_four g x a b c d hg0]
  ring

/-- The sum `R_{abcd} + R_{bacd}` of the lowered Riemann tensor and its first-pair exchange, in the
shape in which the commutator of the mixed second derivatives of the metric presents it. -/
lemma riemannLower_add_expansion (g : MetricField) (x : Coords)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x =
      (∑ β, pd c (christoffel g β d a) x * g x β b)
        + (∑ β, pd c (christoffel g β d b) x * g x a β)
        + (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x)
        + (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x)
        - (∑ β, pd d (christoffel g β c a) x * g x β b)
        - (∑ β, pd d (christoffel g β c b) x * g x a β)
        - (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x)
        - (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  have hg0 : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  simp only [riemannLower, riemann, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have hs1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x b β * f β) = ∑ β, f β * g x β b := by
    intro f
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hg0 b β]
    ring
  have ha1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x a β * f β) = ∑ β, f β * g x a β := by
    intro f
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  simp_rw [hs1, ha1, ← Finset.mul_sum]
  ring

/-- **First-pair antisymmetry of the lowered Riemann tensor**: `R_{abcd} + R_{bacd} = 0` for a metric
that is symmetric as a function of the point, twice differentiable at `x`, whose inverse inverts it
at every point, and whose Christoffel symbols are differentiable at `x`. -/
theorem riemannLower_antisymm_first_c2 (g : MetricField) (x : Coords)
    (hsym : ∀ y : Coords, ∀ a b : Fin 4, g y a b = g y b a)
    (hinv : ∀ y : Coords, ∀ m j : Fin 4,
      ∑ a : Fin 4, ginv g y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x)
    (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  have hdet : ∀ y : Coords, IsUnit (g y).det := fun y => isUnit_det_of_inverse g hinv y
  have hcomm : pd c (fun y => pd d (fun z => g z a b) y) x -
      pd d (fun y => pd c (fun z => g z a b) y) x = 0 := by
    rw [pd_pd_comm c d (fun z => g z a b) x (hgC2 a b)]
    ring
  rw [pd_pd_g_commutator_expansion g x hdet hsym hgC2 hΓD a b c d] at hcomm
  rw [riemannLower_add_expansion g x hsym a b c d]
  exact hcomm

/-! ## D. The same identities from local hypotheses

Section C assumes the metric symmetric and invertible at every point, which is how a metric field is
used when it is a global object.  A spacetime, however, is only known on an open set `U`, and
`IsSpacetime U g` supplies symmetry and Lorentzian signature there and nothing outside it.  The
identities of section C are local in the point: the second derivative of the metric at `x` sees only
a neighbourhood of `x`, and the symmetry the argument uses can be taken on any open set containing
`x`.  The statements below make that explicit, with the hypotheses carried by an open set `V ∋ x`;
the proofs repeat those of section C, with `pd_congr_nhds` replacing the rewriting of a globally
equal integrand. -/

/-- Metric compatibility of the chart connection at a point, with the symmetry of the metric
assumed only on an open set containing it. -/
lemma pd_metric_eq_christoffel_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField} {x : Coords}
    (hxV : x ∈ V) (hsym : ∀ y ∈ V, ∀ a b : Fin 4, g y a b = g y b a)
    (hdet : IsUnit (g x).det) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x :=
    pd_congr_nhds a _ _ x
      (Filter.eventually_of_mem (hVo.mem_nhds hxV) fun z hz => hsym z hz c b)
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x hxV b e]
  rw [sum_christoffel_mul_metric hdet (fun a b => hsym x hxV a b) a b c, h2,
    sum_christoffel_mul_metric hdet (fun a b => hsym x hxV a b) a c b, hbc]
  ring

/-- Metric compatibility as an identity of functions on a neighbourhood, from hypotheses carried by
an open set. -/
lemma pd_metric_eq_christoffel_nhds_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField}
    {x : Coords} (hxV : x ∈ V) (hsym : ∀ y ∈ V, ∀ a b : Fin 4, g y a b = g y b a)
    (hdet : ∀ y ∈ V, IsUnit (g y).det) (q α σ : Fin 4) :
    (fun y => pd q (fun z => g z α σ) y) =ᶠ[𝓝 x]
      fun y => (∑ β, christoffel g β q α y * g y β σ) + ∑ β, christoffel g β q σ y * g y α β := by
  filter_upwards [hVo.mem_nhds hxV] with y hy
  exact pd_metric_eq_christoffel_at hVo hy hsym (hdet y hy) q α σ

/-- The second chart derivative of the metric in component form, from hypotheses carried by an open
set: metric compatibility near the point, symmetry of the metric there, and the differentiability at
the point that the two applications of the product rule need. -/
lemma pd_pd_g_expansion_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField} {x : Coords}
    (hxV : x ∈ V) (hdet : ∀ y ∈ V, IsUnit (g y).det)
    (hsym : ∀ y ∈ V, ∀ a b : Fin 4, g y a b = g y b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (α σ p q : Fin 4) :
    pd p (fun y => pd q (fun z => g z α σ) y) x =
      (∑ β, pd p (christoffel g β q α) x * g x β σ)
        + (∑ β, pd p (christoffel g β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p β x * g x γ σ)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p σ x * g x β γ)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p α x * g x γ β)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p β x * g x α γ) := by
  have hgD : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt (by norm_num)
  rw [pd_congr_nhds p (fun y => pd q (fun z => g z α σ) y)
    (fun y => (∑ β, christoffel g β q α y * g y β σ)
      + ∑ β, christoffel g β q σ y * g y α β) x
    (pd_metric_eq_christoffel_nhds_at hVo hxV hsym hdet q α σ)]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q α y * g y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q σ y * g y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [pd_add p (fun y => ∑ β, christoffel g β q α y * g y β σ)
      (fun y => ∑ β, christoffel g β q σ y * g y α β) x h1 h2,
    pd_sum p (fun β y => christoffel g β q α y * g y β σ) x
      (fun β => (hΓD β q α).fun_mul (hgD β σ)),
    pd_sum p (fun β y => christoffel g β q σ y * g y α β) x
      (fun β => (hΓD β q σ).fun_mul (hgD α β))]
  have hβ : ∀ β : Fin 4, pd p (fun y => g y β σ) x =
      (∑ γ, christoffel g γ p β x * g x γ σ) + ∑ γ, christoffel g γ p σ x * g x β γ :=
    fun β => pd_metric_eq_christoffel_at hVo hxV hsym (hdet x hxV) p β σ
  have hβ' : ∀ β : Fin 4, pd p (fun y => g y α β) x =
      (∑ γ, christoffel g γ p α x * g x γ β) + ∑ γ, christoffel g γ p β x * g x α γ :=
    fun β => pd_metric_eq_christoffel_at hVo hxV hsym (hdet x hxV) p α β
  have hm1 : ∀ β : Fin 4, pd p (fun y => christoffel g β q α y * g y β σ) x =
      pd p (christoffel g β q α) x * g x β σ +
        christoffel g β q α x * ((∑ γ, christoffel g γ p β x * g x γ σ) +
          ∑ γ, christoffel g γ p σ x * g x β γ) := by
    intro β
    rw [pd_mul p (christoffel g β q α) (fun y => g y β σ) x (hΓD β q α) (hgD β σ), hβ β]
  have hm2 : ∀ β : Fin 4, pd p (fun y => christoffel g β q σ y * g y α β) x =
      pd p (christoffel g β q σ) x * g x α β +
        christoffel g β q σ x * ((∑ γ, christoffel g γ p α x * g x γ β) +
          ∑ γ, christoffel g γ p β x * g x α γ) := by
    intro β
    rw [pd_mul p (christoffel g β q σ) (fun y => g y α β) x (hΓD β q σ) (hgD α β), hβ' β]
  simp only [hm1, hm2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- The commutator of the mixed second derivatives of the metric, in the component form the
first-pair antisymmetry consumes, from hypotheses carried by an open set. -/
private lemma pd_pd_g_commutator_expansion_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField}
    {x : Coords} (hxV : x ∈ V) (hdet : ∀ y ∈ V, IsUnit (g y).det)
    (hsym : ∀ y ∈ V, ∀ a b : Fin 4, g y a b = g y b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (a b c d : Fin 4) :
    pd c (fun y => pd d (fun z => g z a b) y) x -
        pd d (fun y => pd c (fun z => g z a b) y) x =
      (∑ β, pd c (christoffel g β d a) x * g x β b)
        + (∑ β, pd c (christoffel g β d b) x * g x a β)
        + (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x)
        + (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x)
        - (∑ β, pd d (christoffel g β c a) x * g x β b)
        - (∑ β, pd d (christoffel g β c b) x * g x a β)
        - (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x)
        - (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  have hg0 : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x hxV u v
  rw [pd_pd_g_expansion_at hVo hxV hdet hsym hgC2 hΓD a b c d,
    pd_pd_g_expansion_at hVo hxV hdet hsym hgC2 hΓD a b d c,
    cubic_cross_one g x a b c d hg0, cubic_cross_two g x a b c d hg0,
    cubic_swap_one g x a b c d hg0, cubic_swap_two g x a b c d hg0,
    cubic_swap_three g x a b c d hg0, cubic_swap_four g x a b c d hg0]
  ring

/-- `R_{abcd} + R_{bacd}` in the shape in which the commutator of the mixed second derivatives of
the metric presents it, from symmetry of the metric at the point only. -/
lemma riemannLower_add_expansion_at (g : MetricField) (x : Coords)
    (hsymx : ∀ u v : Fin 4, g x u v = g x v u) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x =
      (∑ β, pd c (christoffel g β d a) x * g x β b)
        + (∑ β, pd c (christoffel g β d b) x * g x a β)
        + (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x)
        + (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x)
        - (∑ β, pd d (christoffel g β c a) x * g x β b)
        - (∑ β, pd d (christoffel g β c b) x * g x a β)
        - (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x)
        - (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
  have hg0 : ∀ u v : Fin 4, g x u v = g x v u := hsymx
  simp only [riemannLower, riemann, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have hs1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x b β * f β) = ∑ β, f β * g x β b := by
    intro f
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hg0 b β]
    ring
  have ha1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x a β * f β) = ∑ β, f β * g x a β := by
    intro f
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  simp_rw [hs1, ha1, ← Finset.mul_sum]
  ring

/-- **First-pair antisymmetry of the lowered Riemann tensor at a point of an open set**: the metric
is symmetric and invertible on the open set, twice differentiable at the point, and its Christoffel
symbols are differentiable there. -/
lemma riemannLower_antisymm_first_c2_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField}
    {x : Coords} (hxV : x ∈ V)
    (hsym : ∀ y ∈ V, ∀ a b : Fin 4, g y a b = g y b a)
    (hdet : ∀ y ∈ V, IsUnit (g y).det)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  have hcomm : pd c (fun y => pd d (fun z => g z a b) y) x -
      pd d (fun y => pd c (fun z => g z a b) y) x = 0 := by
    rw [pd_pd_comm c d (fun z => g z a b) x (hgC2 a b)]
    ring
  rw [pd_pd_g_commutator_expansion_at hVo hxV hdet hsym hgC2 hΓD a b c d] at hcomm
  rw [riemannLower_add_expansion_at g x (fun u v => hsym x hxV u v) a b c d]
  exact hcomm

end

/- inlined from `Gravitation.WeakCosmicCensorship.Contraction` -/
section


open Set StrongCosmicCensorship

/-! ## A. The projector identity -/

/-- The inverse induced metric pushed forward along the frame is the ambient inverse metric plus
the normal projector.  Equivalently, the ambient inverse metric is the slice projector minus the
normal projector, which is the entrywise form of `inverse_eq_frame_decomposition`. -/
lemma sum_ginv3_jac_jac {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (A C : Fin 4) :
    ∑ a : Fin 3, ∑ c : Fin 3, ginv3 (inducedMetric g ι) x a c * jac34 ι x A a * jac34 ι x C c
      = ginv g (ι x) A C + n x A * n x C := by
  have hG : IsUnit (g (ι x)).det := isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)
  have hsym : Matrix.transpose (g (ι x)) = g (ι x) :=
    isLorentzianMatrix_symm (hs.lorentzian (ι x) hx)
  have hJ : Function.Injective (Matrix.mulVec (jac34 ι x)) := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have h0 := himm (u - v) hsub
    rw [Matrix.mulVec_sub, huv, sub_self] at h0
    exact h0 rfl
  have hnorm' := mulVec_transpose_mul_eq_zero hs ι n x hx hnorm
  have hunit' : dotProduct (n x) (Matrix.mulVec (g (ι x)) (n x)) = -1 := by
    rw [← gip_eq_dotProduct]
    exact hunit
  have hh : inducedMetric g ι x = Matrix.transpose (jac34 ι x) * g (ι x) * jac34 ι x :=
    inducedMetric_eq_mul g ι x
  have hhG : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det hG hsym hJ hnorm' hunit' hh
  have hdec := inverse_eq_frame_decomposition hsym hJ hnorm' hunit' hh hhG
  have hentry := congrFun (congrFun hdec A) C
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply] at hentry
  simp only [ginv, ginv3]
  rw [hentry]
  have hsum : (∑ a : Fin 3, ∑ c : Fin 3,
      (inducedMetric g ι x)⁻¹ a c * jac34 ι x A a * jac34 ι x C c)
      = ∑ j : Fin 3,
          (∑ i : Fin 3, jac34 ι x A i * (inducedMetric g ι x)⁻¹ i j) * jac34 ι x C j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

/-! ## B. The Ricci contraction -/

/-- Contracting the ambient Riemann tensor with the inverse metric in the first index of each pair
gives the Ricci tensor. -/
lemma sum_ginv_riemannLower {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (x : Coords) (hx : x ∈ U) (B D : Fin 4) :
    ∑ A : Fin 4, ∑ C : Fin 4, ginv g x A C * riemannLower g A B C D x
      = ricci g B D x := by
  have hG : IsUnit (g x).det := isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)
  have hsym : Matrix.transpose (g x) = g x := isLorentzianMatrix_symm (hs.lorentzian x hx)
  have hinv_symm : Matrix.transpose ((g x)⁻¹) = (g x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  have hdelta : ∀ C E : Fin 4, (∑ A : Fin 4, ginv g x A C * g x A E)
      = if C = E then 1 else 0 := by
    intro C E
    have h := Matrix.nonsing_inv_mul (g x) hG
    have hCE := congrFun (congrFun h C) E
    simp only [Matrix.mul_apply, Matrix.one_apply] at hCE
    rw [← hCE]
    exact Finset.sum_congr rfl fun A _ => by
      have hs' : ginv g x A C = ginv g x C A := by
        simp only [ginv]
        have := congrFun (congrFun hinv_symm A) C
        simpa using this.symm
      rw [hs']
      simp only [ginv]
  have hstep : ∀ A C : Fin 4, ginv g x A C * riemannLower g A B C D x
      = ∑ E : Fin 4, ginv g x A C * g x A E * riemann g E B C D x := by
    intro A C
    rw [riemannLower, Finset.mul_sum]
    exact Finset.sum_congr rfl fun E _ => by ring
  have hswap : ∀ C : Fin 4,
      (∑ A : Fin 4, ∑ E : Fin 4, ginv g x A C * g x A E * riemann g E B C D x)
        = ∑ E : Fin 4, (∑ A : Fin 4, ginv g x A C * g x A E) * riemann g E B C D x := by
    intro C
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun E _ => (Finset.sum_mul ..).symm
  have hcollapse : ∀ C : Fin 4,
      (∑ E : Fin 4, (if C = E then (1 : ℝ) else 0) * riemann g E B C D x)
        = riemann g C B C D x := by
    intro C
    have h1 : ∀ E : Fin 4, (if C = E then (1 : ℝ) else 0) * riemann g E B C D x
        = if E = C then riemann g E B C D x else 0 := by
      intro E
      by_cases hCE : C = E
      · subst hCE
        simp
      · have hCE' : ¬ E = C := fun hh => hCE hh.symm
        simp [hCE, hCE']
    simp only [h1]
    rw [Finset.sum_ite_eq']
    simp
  simp only [hstep]
  rw [Finset.sum_comm]
  simp only [hswap, hdelta, hcollapse]
  rfl

/-! ## C. Antisymmetry in the first pair -/

/-- Antisymmetry of the lowered Riemann tensor in its first pair, for a spacetime metric: the
differentiability hypotheses of `riemannLower_antisymm_first_c2_at` are supplied by the smoothness
of the metric on the open set. -/
lemma riemannLower_antisymm_first_at {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (x : Coords) (hx : x ∈ U) (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  refine riemannLower_antisymm_first_c2_at hs.isOpen hx ?_ ?_ ?_ ?_ a b c d
  · intro y hy u v
    have h := congrFun (congrFun (isLorentzianMatrix_symm (hs.lorentzian y hy)) u) v
    simpa using h.symm
  · intro y hy
    exact isLorentzianMatrix_isUnit_det (hs.lorentzian y hy)
  · intro a b
    exact ((hs.smooth a b).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  · intro k i j
    exact christoffel_differentiableAt g
      (fun a b => ((hs.smooth a b).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num))
      ((isLorentzianMatrix_isUnit_det (hs.lorentzian x hx)).ne_zero) k i j

/-- Contracting the ambient Riemann tensor with the normal in its first pair vanishes, by
antisymmetry. -/
lemma sum_riemannLower_normal_normal {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (x : Coords) (hx : x ∈ U) (n : Coords) (C D : Fin 4) :
    ∑ A : Fin 4, ∑ B : Fin 4, riemannLower g A B C D x * n A * n B = 0 := by
  have hanti : ∀ A B : Fin 4, riemannLower g A B C D x = - riemannLower g B A C D x := by
    intro A B
    have h := riemannLower_antisymm_first_at hs x hx A B C D
    linarith
  have hswap : (∑ A : Fin 4, ∑ B : Fin 4, riemannLower g A B C D x * n A * n B)
      = ∑ A : Fin 4, ∑ B : Fin 4, riemannLower g B A C D x * n B * n A := by
    rw [Finset.sum_comm]
  have hneg : (∑ A : Fin 4, ∑ B : Fin 4, riemannLower g B A C D x * n B * n A)
      = - (∑ A : Fin 4, ∑ B : Fin 4, riemannLower g A B C D x * n A * n B) := by
    have hterm : ∀ A B : Fin 4, riemannLower g B A C D x * n B * n A
        = - (riemannLower g A B C D x * n A * n B) := by
      intro A B
      rw [hanti B A]
      ring
    have h1 : (∑ A : Fin 4, ∑ B : Fin 4, riemannLower g B A C D x * n B * n A)
        = ∑ A : Fin 4, ∑ B : Fin 4, - (riemannLower g A B C D x * n A * n B) :=
      Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => hterm A B
    rw [h1]
    simp only [Finset.sum_neg_distrib]
  linarith

/-! ## D. The second contraction -/

/-- Contracting the ambient Riemann tensor with the inverse metric in the second index of each pair
also gives the Ricci tensor: the two contractions differ by the antisymmetries and the pair
exchange of the lowered tensor. -/
lemma sum_ginv_riemannLower_right {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (x : Coords) (hx : x ∈ U) (A C : Fin 4) :
    ∑ B : Fin 4, ∑ D : Fin 4, ginv g x B D * riemannLower g A B C D x
      = ricci g A C x := by
  have hA1 : ∀ a b c d : Fin 4, riemannLower g a b c d x = - riemannLower g b a c d x := by
    intro a b c d
    have h := riemannLower_antisymm_first_at hs x hx a b c d
    linarith
  have hstep : ∀ B D : Fin 4, riemannLower g A B C D x = riemannLower g B A D C x := by
    intro B D
    have h1 := hA1 A B C D
    have h2 := hA1 B A D C
    have h3 := riemannLower_antisymm_last g A B C D x
    linarith
  calc ∑ B : Fin 4, ∑ D : Fin 4, ginv g x B D * riemannLower g A B C D x
      = ∑ B : Fin 4, ∑ D : Fin 4, ginv g x B D * riemannLower g B A D C x := by
        exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => by rw [hstep B D]
    _ = ricci g A C x := sum_ginv_riemannLower hs x hx A C

/-- Contracting the ambient Riemann tensor with the normal in its last pair vanishes, by
antisymmetry. -/
lemma sum_riemannLower_normal_normal_last {g : MetricField} (x : Coords) (n : Coords)
    (A B : Fin 4) :
    ∑ C : Fin 4, ∑ D : Fin 4, riemannLower g A B C D x * n C * n D = 0 := by
  have hanti : ∀ C D : Fin 4, riemannLower g A B C D x = - riemannLower g A B D C x :=
    fun C D => riemannLower_antisymm_last g A B C D x
  have hswap : (∑ C : Fin 4, ∑ D : Fin 4, riemannLower g A B C D x * n C * n D)
      = ∑ C : Fin 4, ∑ D : Fin 4, riemannLower g A B D C x * n D * n C := by
    rw [Finset.sum_comm]
  have hneg : (∑ C : Fin 4, ∑ D : Fin 4, riemannLower g A B D C x * n D * n C)
      = - (∑ C : Fin 4, ∑ D : Fin 4, riemannLower g A B C D x * n C * n D) := by
    have hterm : ∀ C D : Fin 4, riemannLower g A B D C x * n D * n C
        = - (riemannLower g A B C D x * n C * n D) := by
      intro C D
      rw [hanti D C]
      ring
    have h1 : (∑ C : Fin 4, ∑ D : Fin 4, riemannLower g A B D C x * n D * n C)
        = ∑ C : Fin 4, ∑ D : Fin 4, - (riemannLower g A B C D x * n C * n D) :=
      Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => hterm C D
    rw [h1]
    simp only [Finset.sum_neg_distrib]
  linarith

/-! ## E. Reindexing blocks of sums

The constraint assembly contracts a block of four frame indices against a block of four ambient
indices, so it needs to commute those blocks.  These are the general reindexings, stated once. -/

/-- Move one index past a block of four. -/
lemma sum_comm_four {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (f : α → β → β → β → β → γ) :
    (∑ a, ∑ A, ∑ B, ∑ C, ∑ D, f a A B C D) = ∑ A, ∑ B, ∑ C, ∑ D, ∑ a, f a A B C D := by
  calc (∑ a, ∑ A, ∑ B, ∑ C, ∑ D, f a A B C D)
      = ∑ A, ∑ a, ∑ B, ∑ C, ∑ D, f a A B C D := Finset.sum_comm
    _ = ∑ A, ∑ B, ∑ a, ∑ C, ∑ D, f a A B C D := by
        refine Finset.sum_congr rfl fun A _ => ?_
        exact Finset.sum_comm
    _ = ∑ A, ∑ B, ∑ C, ∑ a, ∑ D, f a A B C D := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
        exact Finset.sum_comm
    _ = ∑ A, ∑ B, ∑ C, ∑ D, ∑ a, f a A B C D := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
          Finset.sum_congr rfl fun C _ => ?_
        exact Finset.sum_comm

/-- Commute a block of four indices past another block of four. -/
lemma sum_comm_four_four {α β : Type*} [Fintype α] [Fintype β]
    (f : α → α → α → α → β → β → β → β → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ A, ∑ B, ∑ C, ∑ D, f a b c d A B C D)
      = ∑ A, ∑ B, ∑ C, ∑ D, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d A B C D := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ A, ∑ B, ∑ C, ∑ D, f a b c d A B C D)
      = ∑ a, ∑ b, ∑ c, ∑ A, ∑ B, ∑ C, ∑ D, ∑ d, f a b c d A B C D := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        exact sum_comm_four (fun d A B C D => f a b c d A B C D)
    _ = ∑ a, ∑ b, ∑ A, ∑ B, ∑ C, ∑ D, ∑ c, ∑ d, f a b c d A B C D := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact sum_comm_four (fun c A B C D => ∑ d, f a b c d A B C D)
    _ = ∑ a, ∑ A, ∑ B, ∑ C, ∑ D, ∑ b, ∑ c, ∑ d, f a b c d A B C D := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sum_comm_four (fun b A B C D => ∑ c, ∑ d, f a b c d A B C D)
    _ = ∑ A, ∑ B, ∑ C, ∑ D, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d A B C D :=
        sum_comm_four (fun a A B C D => ∑ b, ∑ c, ∑ d, f a b c d A B C D)

/-- Commute a block of two indices past another block of two. -/
lemma sum_comm_two_two {α γ : Type*} [Fintype α] [AddCommMonoid γ]
    (f : α → α → α → α → γ) :
    (∑ a, ∑ b, ∑ A, ∑ B, f a b A B) = ∑ A, ∑ B, ∑ a, ∑ b, f a b A B := by
  calc (∑ a, ∑ b, ∑ A, ∑ B, f a b A B)
      = ∑ a, ∑ A, ∑ b, ∑ B, f a b A B := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ A, ∑ a, ∑ b, ∑ B, f a b A B := by rw [Finset.sum_comm]
    _ = ∑ A, ∑ a, ∑ B, ∑ b, f a b A B := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ A, ∑ B, ∑ a, ∑ b, f a b A B := by
        refine Finset.sum_congr rfl fun A _ => ?_
        exact Finset.sum_comm

/-- Regroup a four-fold sum so that the first and third index form the outer pair. -/
lemma sum_interleave {α γ : Type*} [Fintype α] [AddCommMonoid γ]
    (f : α → α → α → α → γ) :
    (∑ A, ∑ B, ∑ C, ∑ D, f A B C D) = ∑ B, ∑ D, ∑ A, ∑ C, f A B C D := by
  calc (∑ A, ∑ B, ∑ C, ∑ D, f A B C D)
      = ∑ A, ∑ C, ∑ B, ∑ D, f A B C D := by
        refine Finset.sum_congr rfl fun A _ => ?_
        exact Finset.sum_comm
    _ = ∑ B, ∑ D, ∑ A, ∑ C, f A B C D :=
        sum_comm_two_two (fun a c b d => f a b c d)

/-- Move a block of two indices past a block of four. -/
lemma sum_comm_two_four {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (f : α → α → β → β → β → β → γ) :
    (∑ a, ∑ c, ∑ A, ∑ B, ∑ C, ∑ D, f a c A B C D)
      = ∑ A, ∑ B, ∑ C, ∑ D, ∑ a, ∑ c, f a c A B C D := by
  calc (∑ a, ∑ c, ∑ A, ∑ B, ∑ C, ∑ D, f a c A B C D)
      = ∑ a, ∑ A, ∑ B, ∑ C, ∑ D, ∑ c, f a c A B C D := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sum_comm_four (fun c A B C D => f a c A B C D)
    _ = ∑ A, ∑ B, ∑ C, ∑ D, ∑ a, ∑ c, f a c A B C D :=
        sum_comm_four (fun a A B C D => ∑ c, f a c A B C D)

/-- A four-fold sum of a product of a function of the first and third index, a function of the
second and fourth, and a constant factors into the product of the two double sums. -/
lemma sum_four_factor {α : Type*} [Fintype α] (f g : α → α → ℝ) (X : ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a c * g b d * X)
      = (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) * X := by
  have hY : (∑ b, ∑ d, g b d) * X = ∑ b, ∑ d, g b d * X := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have hinner : ∀ a c : α, f a c * (∑ b, ∑ d, g b d * X)
      = ∑ b, ∑ d, f a c * g b d * X := by
    intro a c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hsum : (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d * X)
      = ∑ a, ∑ c, f a c * (∑ b, ∑ d, g b d * X) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a c * g b d * X)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a c * g b d * X := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ a, ∑ c, f a c * (∑ b, ∑ d, g b d * X) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => (hinner a c).symm
    _ = (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d * X) := hsum.symm
    _ = (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) * X := by
        rw [← hY]
        ring

/-! ## F. The Hamiltonian contraction

Doubly contracting the ambient curvature with the projector `P^{AC} = g^{AC} + n^A n^C` splits into
four terms.  Two of them carry the normal in an antisymmetric pair and vanish, and the other two
are `R` and `2 Ric(n,n)`, so the whole contraction is the trace of the Einstein tensor along the
normal, which is zero in vacuum. -/

/-- The doubly contracted ambient curvature vanishes in vacuum. -/
lemma ambient_hamiltonian_zero {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (hvac : IsVacuum U g) (x : Coords) (hx : x ∈ U) (n : Coords) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      (ginv g x A C + n A * n C) * (ginv g x B D + n B * n D)
        * riemannLower g A B C D x) = 0 := by
  set R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun A B C D => riemannLower g A B C D x with hR
  set P : Fin 4 → Fin 4 → ℝ := fun A C => ginv g x A C + n A * n C with hP
  have hric : ∀ B D : Fin 4, (∑ A, ∑ C, R A B C D * ginv g x A C) = ricci g B D x := by
    intro B D
    rw [show (∑ A, ∑ C, R A B C D * ginv g x A C)
        = ∑ A, ∑ C, ginv g x A C * R A B C D from
      Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring]
    simp only [hR]
    exact sum_ginv_riemannLower hs x hx B D
  have hric2 : ∀ A C : Fin 4, (∑ B, ∑ D, ginv g x B D * R A B C D) = ricci g A C x := by
    intro A C
    simp only [hR]
    exact sum_ginv_riemannLower_right hs x hx A C
  have hexp : ∀ A B C D : Fin 4, P A C * P B D * R A B C D
      = R A B C D * ginv g x A C * ginv g x B D
        + R A B C D * ginv g x A C * n B * n D
        + R A B C D * n A * n C * ginv g x B D
        + R A B C D * n A * n C * n B * n D := by
    intro A B C D
    simp only [hP]
    ring
  have hT1 : (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * ginv g x A C * ginv g x B D) = 0 := by
    rw [sum_interleave (fun A B C D => R A B C D * ginv g x A C * ginv g x B D)]
    rw [show (∑ B, ∑ D, ∑ A, ∑ C, R A B C D * ginv g x A C * ginv g x B D)
        = ∑ B, ∑ D, ginv g x B D * (∑ A, ∑ C, R A B C D * ginv g x A C) from by
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring]
    refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun D _ => ?_
    rw [hric B D, hvac x hx B D, mul_zero]
  have hT2 : (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * ginv g x A C * n B * n D) = 0 := by
    rw [sum_interleave (fun A B C D => R A B C D * ginv g x A C * n B * n D)]
    rw [show (∑ B, ∑ D, ∑ A, ∑ C, R A B C D * ginv g x A C * n B * n D)
        = ∑ B, ∑ D, n B * n D * (∑ A, ∑ C, R A B C D * ginv g x A C) from by
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring]
    refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun D _ => ?_
    rw [hric B D, hvac x hx B D, mul_zero]
  have hT3 : (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * n A * n C * ginv g x B D) = 0 := by
    rw [sum_interleave (fun A B C D => R A B C D * n A * n C * ginv g x B D)]
    rw [show (∑ B, ∑ D, ∑ A, ∑ C, R A B C D * n A * n C * ginv g x B D)
        = ∑ B, ∑ D, ginv g x B D * (∑ A, ∑ C, R A B C D * n A * n C) from by
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring]
    rw [show (∑ B, ∑ D, ginv g x B D * (∑ A, ∑ C, R A B C D * n A * n C))
        = ∑ B, ∑ D, ∑ A, ∑ C, ginv g x B D * (R A B C D * n A * n C) from by
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
      simp only [Finset.mul_sum]]
    rw [sum_comm_two_two (fun b d a c => ginv g x b d * (R a b c d * n a * n c))]
    rw [show (∑ A, ∑ C, ∑ B, ∑ D, ginv g x B D * (R A B C D * n A * n C))
        = ∑ A, ∑ C, n A * n C * (∑ B, ∑ D, ginv g x B D * R A B C D) from by
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => by ring]
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun C _ => ?_
    rw [hric2 A C, hvac x hx A C, mul_zero]
  have hT4 : (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * n A * n C * n B * n D) = 0 := by
    rw [show (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * n A * n C * n B * n D)
        = ∑ A, ∑ B, n A * n B * (∑ C, ∑ D, R A B C D * n C * n D) from by
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring]
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
    have hz : (∑ C, ∑ D, R A B C D * n C * n D) = 0 := by
      simp only [hR]
      exact sum_riemannLower_normal_normal_last x n A B
    rw [hz, mul_zero]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => hexp A B C D]
  simp only [Finset.sum_add_distrib, hT1, hT2, hT3, hT4, add_zero]

/-! ## G. The momentum contraction

Tracing the ambient curvature with the inverse induced metric on the first and third slot and with
the normal on the fourth splits the projector into the inverse metric and the normal projector.
The metric part gives the Ricci contraction with the normal, which vanishes in vacuum, and the
normal part carries two normals on the antisymmetric last pair, so it vanishes too. -/

/-- The ambient curvature contracted with the inverse induced metric in the first and third slot
and with the normal in the fourth vanishes in vacuum. -/
lemma vacuum_momentum_contraction {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (hvac : IsVacuum U g) (ι n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (b : Fin 3)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ e : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B e = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 (inducedMetric g ι) x a c *
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * n x D)) = 0 := by
  set R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun A B C D => riemannLower g A B C D (ι x) with hR
  set J : Fin 4 → Fin 3 → ℝ := fun A a => jac34 ι x A a with hJ
  have hpush : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 (inducedMetric g ι) x a c *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          R A B C D * J A a * J B b * J C c * n x D))
      = ∑ a : Fin 3, ∑ c : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          ginv3 (inducedMetric g ι) x a c * (R A B C D * J A a * J B b * J C c * n x D) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.mul_sum]
  have hswap : (∑ a : Fin 3, ∑ c : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          ginv3 (inducedMetric g ι) x a c * (R A B C D * J A a * J B b * J C c * n x D))
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          ∑ a : Fin 3, ∑ c : Fin 3,
            ginv3 (inducedMetric g ι) x a c * (R A B C D * J A a * J B b * J C c * n x D) :=
    sum_comm_two_four (fun a c A B C D =>
      ginv3 (inducedMetric g ι) x a c * (R A B C D * J A a * J B b * J C c * n x D))
  have hfac : ∀ A B C D : Fin 4,
      (∑ a : Fin 3, ∑ c : Fin 3,
            ginv3 (inducedMetric g ι) x a c * (R A B C D * J A a * J B b * J C c * n x D))
        = (∑ a : Fin 3, ∑ c : Fin 3, ginv3 (inducedMetric g ι) x a c * J A a * J C c)
          * (R A B C D * J B b * n x D) := by
    intro A B C D
    rw [show (∑ a : Fin 3, ∑ c : Fin 3,
            ginv3 (inducedMetric g ι) x a c * (R A B C D * J A a * J B b * J C c * n x D))
        = ∑ a : Fin 3, ∑ c : Fin 3,
            (ginv3 (inducedMetric g ι) x a c * J A a * J C c) * (R A B C D * J B b * n x D) from
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring]
    simp only [Finset.sum_mul]
  have hproj : ∀ A C : Fin 4,
      (∑ a : Fin 3, ∑ c : Fin 3, ginv3 (inducedMetric g ι) x a c * J A a * J C c)
        = ginv g (ι x) A C + n x A * n x C := by
    intro A C
    exact sum_ginv3_jac_jac hs ι n x hx himm hnorm hunit A C
  have hT1 : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      R A B C D * ginv g (ι x) A C * J B b * n x D) = 0 := by
    rw [sum_interleave (fun A B C D => R A B C D * ginv g (ι x) A C * J B b * n x D)]
    rw [show (∑ B, ∑ D, ∑ A, ∑ C, R A B C D * ginv g (ι x) A C * J B b * n x D)
        = ∑ B, ∑ D, (J B b * n x D) * (∑ A, ∑ C, R A B C D * ginv g (ι x) A C) from by
      refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring]
    refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun D _ => ?_
    have hric : (∑ A, ∑ C, R A B C D * ginv g (ι x) A C) = ricci g B D (ι x) := by
      rw [show (∑ A, ∑ C, R A B C D * ginv g (ι x) A C)
          = ∑ A, ∑ C, ginv g (ι x) A C * R A B C D from
        Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring]
      simp only [hR]
      exact sum_ginv_riemannLower hs (ι x) hx B D
    rw [hric, hvac (ι x) hx B D, mul_zero]
  have hT2 : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      R A B C D * n x A * n x C * J B b * n x D) = 0 := by
    rw [show (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * n x A * n x C * J B b * n x D)
        = ∑ A, ∑ B, n x A * J B b * (∑ C, ∑ D, R A B C D * n x C * n x D) from by
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by ring]
    refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
    have hz : (∑ C, ∑ D, R A B C D * n x C * n x D) = 0 := by
      simp only [hR]
      exact sum_riemannLower_normal_normal_last (ι x) (n x) A B
    rw [hz, mul_zero]
  rw [hpush, hswap]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => hfac A B C D]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by
      rw [hproj A C]]
  rw [show (∑ A, ∑ B, ∑ C, ∑ D,
        (ginv g (ι x) A C + n x A * n x C) * (R A B C D * J B b * n x D))
      = (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * ginv g (ι x) A C * J B b * n x D)
        + (∑ A, ∑ B, ∑ C, ∑ D, R A B C D * n x A * n x C * J B b * n x D) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D _ => by ring]
  rw [hT1, hT2, add_zero]

/-- The doubly contracted ambient curvature in frame components vanishes in vacuum: pushing the
frame sums out, commuting the two blocks, factoring and applying the projector turns it into
`ambient_hamiltonian_zero`. -/
lemma vacuum_hamiltonian_contraction {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (hvac : IsVacuum U g) (ι n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ e : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B e = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * jac34 ι x D d)) = 0 := by
  set R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun A B C D => riemannLower g A B C D (ι x) with hR
  set J : Fin 4 → Fin 3 → ℝ := fun A a => jac34 ι x A a with hJ
  have hpush : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
          (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            R A B C D * J A a * J B b * J C c * J D d))
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
              (R A B C D * J A a * J B b * J C c * J D d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.mul_sum]
  have hswap : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
              (R A B C D * J A a * J B b * J C c * J D d))
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
              (R A B C D * J A a * J B b * J C c * J D d) :=
    sum_comm_four_four (fun a b c d A B C D =>
      ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
        (R A B C D * J A a * J B b * J C c * J D d))
  have hfac : ∀ A B C D : Fin 4,
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
              (R A B C D * J A a * J B b * J C c * J D d))
        = (∑ a : Fin 3, ∑ c : Fin 3, ginv3 (inducedMetric g ι) x a c * J A a * J C c)
          * (∑ b : Fin 3, ∑ d : Fin 3, ginv3 (inducedMetric g ι) x b d * J B b * J D d)
          * R A B C D := by
    intro A B C D
    rw [show (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            ginv3 (inducedMetric g ι) x a c * ginv3 (inducedMetric g ι) x b d *
              (R A B C D * J A a * J B b * J C c * J D d))
        = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            (ginv3 (inducedMetric g ι) x a c * J A a * J C c)
              * (ginv3 (inducedMetric g ι) x b d * J B b * J D d) * R A B C D from
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring]
    exact sum_four_factor _ _ _
  have hproj : ∀ A C : Fin 4,
      (∑ a : Fin 3, ∑ c : Fin 3, ginv3 (inducedMetric g ι) x a c * J A a * J C c)
        = ginv g (ι x) A C + n x A * n x C := by
    intro A C
    exact sum_ginv3_jac_jac hs ι n x hx himm hnorm hunit A C
  rw [hpush, hswap]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => hfac A B C D]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => by
      rw [hproj A C, hproj B D]]
  exact ambient_hamiltonian_zero hs hvac (ι x) hx (n x)

end

/- inlined from `Gravitation.WeakCosmicCensorship.GaussQuadratic` -/
section


open Set
open StrongCosmicCensorship
open scoped Matrix


/-! ## A. Bilinearity and symmetry of the pairing -/

/-- The ambient pairing is additive in its first argument. -/
lemma gip_add_left (g : MetricField) (x : Coords) (u v w : Coords) :
    gip g x (u + v) w = gip g x u w + gip g x v w := by
  simp only [gip, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- The ambient pairing is additive in its second argument. -/
lemma gip_add_right (g : MetricField) (x : Coords) (u v w : Coords) :
    gip g x u (v + w) = gip g x u v + gip g x u w := by
  simp only [gip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The ambient pairing is homogeneous in its first argument. -/
lemma gip_smul_left (g : MetricField) (x : Coords) (u : ℝ) (v w : Coords) :
    gip g x (fun A => u * v A) w = u * gip g x v w := by
  simp only [gip, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

/-- The ambient pairing is symmetric, because the metric is. -/
lemma gip_comm {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g) (x : Coords)
    (hx : x ∈ U) (u v : Coords) : gip g x u v = gip g x v u := by
  simp only [gip]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [metric_symm hs hx a b]
  ring

/-! ## B. The normal is orthogonal to the frame -/

/-- The unit normal is `g`-orthogonal to every Jacobian column. -/
lemma gip_normal_jac {U : Set Coords} {g : MetricField} (_hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (_hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) (b : Fin 3) :
    gip g (ι x) (n x) (fun A => jac34 ι x A b) = 0 := by
  simpa only [gip] using hnorm b

/-! ## C. Pairing with a vector in the span of the frame -/

/-- Pairing a vector with a vector in the span of the frame, as a sum over the frame columns. -/
lemma gip_mulVec_right {U : Set Coords} {g : MetricField} (_hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (_hx : ι x ∈ U) (u : Coords) (Y : Fin 3 → ℝ) :
    gip g (ι x) u ((jac34 ι x).mulVec Y)
      = ∑ e : Fin 3, Y e * gip g (ι x) u (fun A => jac34 ι x A e) := by
  simp only [gip, Matrix.mulVec, dotProduct, Finset.mul_sum]
  set F : Fin 4 → Fin 4 → Fin 3 → ℝ := fun a b e => g (ι x) a b * u a * (jac34 ι x b e * Y e)
    with hF
  set G : Fin 3 → Fin 4 → Fin 4 → ℝ := fun e a b => Y e * (g (ι x) a b * u a * jac34 ι x b e)
    with hG
  calc (∑ a, ∑ b, ∑ e, F a b e)
      = ∑ b, ∑ a, ∑ e, F a b e := Finset.sum_comm
    _ = ∑ b, ∑ e, ∑ a, F a b e := by
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ a, F a b e := Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, F a b e := by
          exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, G e a b := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => ?_
          simp only [hF, hG]
          ring

/-- Two frame columns pair to the induced metric. -/
lemma gip_jac_cols {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (f e : Fin 3) :
    gip g (ι x) (fun A => jac34 ι x A f) (fun A => jac34 ι x A e)
      = inducedMetric g ι x e f := by
  simp only [gip, inducedMetric, Matrix.of_apply]
  set F : Fin 4 → Fin 4 → ℝ := fun a b => g (ι x) a b * jac34 ι x a f * jac34 ι x b e with hF
  set G : Fin 4 → Fin 4 → ℝ := fun a b => g (ι x) a b * jac34 ι x a e * jac34 ι x b f with hG
  calc (∑ a, ∑ b, F a b)
      = ∑ b, ∑ a, F a b := Finset.sum_comm (f := fun x y => F x y)
    _ = ∑ a, ∑ b, G a b := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [hF, hG]
          rw [metric_symm hs hx y x]
          ring

/-- Pairing a vector in the span of the frame with one frame column. -/
lemma gip_jac_mulVec_col {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (X : Fin 3 → ℝ) (f : Fin 3) :
    gip g (ι x) ((jac34 ι x).mulVec X) (fun A => jac34 ι x A f)
      = ∑ e : Fin 3, X e * inducedMetric g ι x e f := by
  rw [gip_comm hs (ι x) hx, gip_mulVec_right hs ι x hx]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [gip_jac_cols hs ι x hx f e]

/-- The pairing of two vectors in the span of the frame is the induced metric contracted on the
coefficients. -/
lemma gip_jac_jac {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U) (X Y : Fin 3 → ℝ) :
    gip g (ι x) ((jac34 ι x).mulVec X) ((jac34 ι x).mulVec Y)
      = ∑ e : Fin 3, ∑ f : Fin 3, X e * inducedMetric g ι x e f * Y f := by
  rw [gip_mulVec_right hs ι x hx]
  simp only [gip_jac_mulVec_col hs ι x hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- The unit normal is orthogonal to every vector in the span of the frame. -/
lemma gip_normal_jac_vec {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0) (Y : Fin 3 → ℝ) :
    gip g (ι x) (n x) ((jac34 ι x).mulVec Y) = 0 := by
  rw [gip_mulVec_right hs ι x hx]
  exact Finset.sum_eq_zero fun e _ => by rw [gip_normal_jac hs ι n x hx hnorm e, mul_zero]

/-! ## D. The quadratic identity -/

/-- The quadratic content of the Gauss equation in frame form: the ambient pairing of two
covariant derivatives of the frame is the slice pairing of the two induced Christoffel columns
minus the product of the two second fundamental form entries.

Nothing is differentiated here, so `ContDiffAt ℝ 2` of the embedding suffices, which is what the
Gauss-curvature target assumes. -/
lemma gip_connD_connD {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 2 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (c a d b : Fin 3) :
    gip g (ι x) (fun A => connD g ι c a A x) (fun B => connD g ι d b B x)
      = (∑ e : Fin 3, ∑ f : Fin 3, christoffel3 (inducedMetric g ι) e c a x *
            inducedMetric g ι x e f * christoffel3 (inducedMetric g ι) f d b x)
        - secondFundForm g ι n x c a * secondFundForm g ι n x d b := by
  set X : Fin 3 → ℝ := fun e => christoffel3 (inducedMetric g ι) e c a x with hX
  set Y : Fin 3 → ℝ := fun f => christoffel3 (inducedMetric g ι) f d b x with hY
  set k1 : ℝ := secondFundForm g ι n x c a with hk1
  set k2 : ℝ := secondFundForm g ι n x d b with hk2
  have hv : (fun A => connD g ι c a A x) = (jac34 ι x).mulVec X + k1 • (n x) := by
    funext A
    have hmv : ((jac34 ι x).mulVec X) A = ∑ e : Fin 3, X e * jac34 ι x A e := by
      simp only [Matrix.mulVec]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    have hsl : (k1 • (n x)) A = k1 * n x A := rfl
    rw [Pi.add_apply, hmv, hsl, hk1, hX]
    exact gauss_formula hs ι n x hx hι himm hnorm hunit c a A
  have hw : (fun B => connD g ι d b B x) = (jac34 ι x).mulVec Y + k2 • (n x) := by
    funext B
    have hmv : ((jac34 ι x).mulVec Y) B = ∑ f : Fin 3, Y f * jac34 ι x B f := by
      simp only [Matrix.mulVec]
      exact Finset.sum_congr rfl fun f _ => mul_comm _ _
    have hsl : (k2 • (n x)) B = k2 * n x B := rfl
    rw [Pi.add_apply, hmv, hsl, hk2, hY]
    exact gauss_formula hs ι n x hx hι himm hnorm hunit d b B
  have hcross1 : gip g (ι x) ((jac34 ι x).mulVec X) (n x) = 0 := by
    rw [gip_comm hs (ι x) hx, gip_mulVec_right hs ι x hx]
    exact Finset.sum_eq_zero fun e _ => by
      rw [gip_normal_jac hs ι n x hx hnorm e, mul_zero]
  have hcross2 : gip g (ι x) (n x) ((jac34 ι x).mulVec Y) = 0 := by
    rw [gip_mulVec_right hs ι x hx]
    exact Finset.sum_eq_zero fun f _ => by
      rw [gip_normal_jac hs ι n x hx hnorm f, mul_zero]
  have hjj : gip g (ι x) ((jac34 ι x).mulVec X) ((jac34 ι x).mulVec Y)
      = ∑ e : Fin 3, ∑ f : Fin 3, X e * inducedMetric g ι x e f * Y f := by
    rw [gip_mulVec_right hs ι x hx]
    set F : Fin 3 → Fin 3 → ℝ := fun f e => Y f * (X e * inducedMetric g ι x e f) with hF
    set G : Fin 3 → Fin 3 → ℝ := fun e f => X e * inducedMetric g ι x e f * Y f with hG
    calc (∑ f, Y f * gip g (ι x) ((jac34 ι x).mulVec X) (fun A => jac34 ι x A f))
        = ∑ f, ∑ e, F f e := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [gip_jac_mulVec_col hs ι x hx X f, Finset.mul_sum]
      _ = ∑ e, ∑ f, F f e := Finset.sum_comm (f := fun x y => F x y)
      _ = ∑ e, ∑ f, G e f := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [hF, hG]
          ring
  rw [hv, hw, gip_add_left, gip_add_right, gip_add_right,
    gip_smul, gip_smul, gip_smul_right, gip_smul_right]
  rw [hjj, hcross1, hcross2, hunit, hX, hY]
  ring

end

/- inlined from `Gravitation.WeakCosmicCensorship.Bianchi` -/
section


open Filter Set Topology StrongCosmicCensorship

/-! ## A. The algebraic Bianchi identity

The first Bianchi identity `R^a_{bcd} + R^a_{cdb} + R^a_{dbc} = 0` is algebraic: after unfolding,
both the six derivative terms and the six quadratic terms telescope once the Christoffel symbol is
known to be symmetric in its lower pair.  No case split on the index values is needed; supplying the
three derivative identities and the three sum identities explicitly is enough for `ring` to close. -/

lemma riemann_bianchi (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) (x : Coords) :
    riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by
  have p1 : pd c (fun y => christoffel g a d b y) x
      = pd c (fun y => christoffel g a b d y) x := by
    congr 1
    funext y
    exact hΓ y a d b
  have p2 : pd d (fun y => christoffel g a c b y) x
      = pd d (fun y => christoffel g a b c y) x := by
    congr 1
    funext y
    exact hΓ y a c b
  have p3 : pd b (fun y => christoffel g a d c y) x
      = pd b (fun y => christoffel g a c d y) x := by
    congr 1
    funext y
    exact hΓ y a d c
  have e1 : (∑ e : Fin 4, christoffel g a c e x * christoffel g e d b x)
      = ∑ e : Fin 4, christoffel g a c e x * christoffel g e b d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x e d b]
  have e2 : (∑ e : Fin 4, christoffel g a d e x * christoffel g e c b x)
      = ∑ e : Fin 4, christoffel g a d e x * christoffel g e b c x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x e c b]
  have e3 : (∑ e : Fin 4, christoffel g a b e x * christoffel g e d c x)
      = ∑ e : Fin 4, christoffel g a b e x * christoffel g e c d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x e d c]
  simp only [riemann, p1, p2, p3, e1, e2, e3]
  ring

/-! ## B. The identity from local hypotheses

A spacetime is only known on an open set, so the symmetry of the Christoffel symbol that the
identity needs is available there and not outside it.  The identity is local in the point: the two
instances of `pd` see only a neighbourhood of `x`, and `pd_congr_nhds` replaces the rewriting of a
globally equal integrand. -/

/-- The algebraic Bianchi identity at a point, from symmetry of the Christoffel symbol on an open
set containing it. -/
lemma riemann_bianchi_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField} {x : Coords}
    (hxV : x ∈ V)
    (hΓ : ∀ y ∈ V, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) :
    riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by
  have hV : V ∈ 𝓝 x := hVo.mem_nhds hxV
  have p1 : pd c (fun y => christoffel g a d b y) x
      = pd c (fun y => christoffel g a b d y) x :=
    pd_congr_nhds c _ _ x (Filter.eventually_of_mem hV fun y hy => hΓ y hy a d b)
  have p2 : pd d (fun y => christoffel g a c b y) x
      = pd d (fun y => christoffel g a b c y) x :=
    pd_congr_nhds d _ _ x (Filter.eventually_of_mem hV fun y hy => hΓ y hy a c b)
  have p3 : pd b (fun y => christoffel g a d c y) x
      = pd b (fun y => christoffel g a c d y) x :=
    pd_congr_nhds b _ _ x (Filter.eventually_of_mem hV fun y hy => hΓ y hy a d c)
  have e1 : (∑ e : Fin 4, christoffel g a c e x * christoffel g e d b x)
      = ∑ e : Fin 4, christoffel g a c e x * christoffel g e b d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x hxV e d b]
  have e2 : (∑ e : Fin 4, christoffel g a d e x * christoffel g e c b x)
      = ∑ e : Fin 4, christoffel g a d e x * christoffel g e b c x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x hxV e c b]
  have e3 : (∑ e : Fin 4, christoffel g a b e x * christoffel g e d c x)
      = ∑ e : Fin 4, christoffel g a b e x * christoffel g e c d x :=
    Finset.sum_congr rfl fun e _ => by rw [hΓ x hxV e d c]
  simp only [riemann, p1, p2, p3, e1, e2, e3]
  ring

end

/- inlined from `Gravitation.WeakCosmicCensorship.PairExchange` -/
section


open Set StrongCosmicCensorship

/-! ## A. Pair exchange from the two antisymmetries and the Bianchi identity

An algebraic curvature tensor - a tensor antisymmetric in both pairs and satisfying the first
(algebraic) Bianchi identity - is symmetric under exchanging its two pairs.  The proof is linear
algebra: every needed index permutation is an instance of one of the three hypotheses, and the
goal is a linear combination of them. -/

lemma pair_exchange (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hA1 : ∀ a b c d, R a b c d = -R b a c d)
    (hA2 : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R a c d b + R a d b c = 0)
    (a b c d : Fin 4) : R a b c d = R c d a b := by
  have b0 := hB a b c d
  have b1 := hB a b d c
  have b2 := hB a c b d
  have b3 := hB a c d b
  have b4 := hB a d b c
  have b5 := hB a d c b
  have b6 := hB b a c d
  have b7 := hB b a d c
  have b8 := hB b c a d
  have b9 := hB b c d a
  have b10 := hB b d a c
  have b11 := hB b d c a
  have b12 := hB c a b d
  have b13 := hB c a d b
  have b14 := hB c b a d
  have b15 := hB c b d a
  have b16 := hB c d a b
  have b17 := hB c d b a
  have b18 := hB d a b c
  have b19 := hB d a c b
  have b20 := hB d b a c
  have b21 := hB d b c a
  have b22 := hB d c a b
  have b23 := hB d c b a
  have A1_0 := hA1 a b c d
  have A1_1 := hA1 a b d c
  have A1_2 := hA1 a c b d
  have A1_3 := hA1 a c d b
  have A1_4 := hA1 a d b c
  have A1_5 := hA1 a d c b
  have A1_6 := hA1 b a c d
  have A1_7 := hA1 b a d c
  have A1_8 := hA1 b c a d
  have A1_9 := hA1 b c d a
  have A1_10 := hA1 b d a c
  have A1_11 := hA1 b d c a
  have A1_12 := hA1 c a b d
  have A1_13 := hA1 c a d b
  have A1_14 := hA1 c b a d
  have A1_15 := hA1 c b d a
  have A1_16 := hA1 c d a b
  have A1_17 := hA1 c d b a
  have A1_18 := hA1 d a b c
  have A1_19 := hA1 d a c b
  have A1_20 := hA1 d b a c
  have A1_21 := hA1 d b c a
  have A1_22 := hA1 d c a b
  have A1_23 := hA1 d c b a
  have A2_0 := hA2 a b c d
  have A2_1 := hA2 a b d c
  have A2_2 := hA2 a c b d
  have A2_3 := hA2 a c d b
  have A2_4 := hA2 a d b c
  have A2_5 := hA2 a d c b
  have A2_6 := hA2 b a c d
  have A2_7 := hA2 b a d c
  have A2_8 := hA2 b c a d
  have A2_9 := hA2 b c d a
  have A2_10 := hA2 b d a c
  have A2_11 := hA2 b d c a
  have A2_12 := hA2 c a b d
  have A2_13 := hA2 c a d b
  have A2_14 := hA2 c b a d
  have A2_15 := hA2 c b d a
  have A2_16 := hA2 c d a b
  have A2_17 := hA2 c d b a
  have A2_18 := hA2 d a b c
  have A2_19 := hA2 d a c b
  have A2_20 := hA2 d b a c
  have A2_21 := hA2 d b c a
  have A2_22 := hA2 d c a b
  have A2_23 := hA2 d c b a
  linarith

end

/- inlined from `Gravitation.WeakCosmicCensorship.PairChart` -/
section


open Set StrongCosmicCensorship

/-! ## A. Pair exchange for the chart curvature

`pair_exchange` is a statement about any tensor that is antisymmetric in each pair and satisfies the
Bianchi identity.  For the chart curvature the last-pair antisymmetry is proved
(`riemannLower_antisymm_last`), and the Bianchi identity transfers from `riemann` to `riemannLower`
by linearity.  The only remaining input is antisymmetry in the first pair, which is exactly the
step that needs metric compatibility. -/

lemma riemannLower_bianchi (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x + riemannLower g a c d b x + riemannLower g a d b c x = 0 := by
  simp only [riemannLower, Fin.sum_univ_four]
  have h0 := riemann_bianchi g hΓ 0 b c d x
  have h1 := riemann_bianchi g hΓ 1 b c d x
  have h2 := riemann_bianchi g hΓ 2 b c d x
  have h3 := riemann_bianchi g hΓ 3 b c d x
  linear_combination (g x a 0) * h0 + (g x a 1) * h1 + (g x a 2) * h2 + (g x a 3) * h3

/-- Pair exchange for the chart curvature, with antisymmetry in the first pair as the only
hypothesis beyond the metric's Christoffel symmetry. -/
lemma riemannLower_pair_exchange (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, ∀ x : Coords,
      riemannLower g a b c d x = - riemannLower g b a c d x)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = riemannLower g c d a b x :=
  pair_exchange (fun a b c d => riemannLower g a b c d x) (fun a b c d => hA1 a b c d x)
    (fun a b c d => riemannLower_antisymm_last g a b c d x)
    (fun a b c d => riemannLower_bianchi g hΓ a b c d x) a b c d

/-! ## B. The same identities from local hypotheses

A spacetime is only known on an open set, so the Christoffel symmetry that these two statements need
is available there and not outside it.  Both are local in the point: the lowered Bianchi identity
needs the symmetry only near the point (the four instances of `riemann_bianchi` it combines are at
the point), and pair exchange then follows from the combinatorial lemma as before. -/

/-- The lowered Bianchi identity at a point, from symmetry of the Christoffel symbol on an open set
containing it. -/
lemma riemannLower_bianchi_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField} {x : Coords}
    (hxV : x ∈ V)
    (hΓ : ∀ y ∈ V, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g a c d b x + riemannLower g a d b c x = 0 := by
  simp only [riemannLower, Fin.sum_univ_four]
  have h0 := riemann_bianchi_at hVo hxV hΓ 0 b c d
  have h1 := riemann_bianchi_at hVo hxV hΓ 1 b c d
  have h2 := riemann_bianchi_at hVo hxV hΓ 2 b c d
  have h3 := riemann_bianchi_at hVo hxV hΓ 3 b c d
  linear_combination (g x a 0) * h0 + (g x a 1) * h1 + (g x a 2) * h2 + (g x a 3) * h3

/-- Pair exchange for the chart curvature at a point, from symmetry of the Christoffel symbol on an
open set containing the point, with antisymmetry in the first pair at the point as the only other
hypothesis. -/
lemma riemannLower_pair_exchange_at {V : Set Coords} (hVo : IsOpen V) {g : MetricField}
    {x : Coords} (hxV : x ∈ V)
    (hΓ : ∀ y ∈ V, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, riemannLower g a b c d x = - riemannLower g b a c d x)
    (a b c d : Fin 4) :
    riemannLower g a b c d x = riemannLower g c d a b x :=
  pair_exchange (fun a b c d => riemannLower g a b c d x) hA1
    (fun a b c d => riemannLower_antisymm_last g a b c d x)
    (fun a b c d => riemannLower_bianchi_at hVo hxV hΓ a b c d) a b c d

end

/- inlined from `Gravitation.WeakCosmicCensorship.Weingarten` -/
section


open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix


variable {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {n : Coords3 → Coords}
  {x : Coords3}

/-- The chart derivative of `gip g (ι ·) u v` along the slice, expanded: the derivative of the
metric composed with the immersion, plus the derivative of each vector. -/
lemma pd3_gip_expand (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x) (c : Fin 3) :
    pd3 c (fun y => gip g (ι y) (n y) (n y)) x
      = (∑ A : Fin 4, ∑ B : Fin 4,
          pd3 c (fun y => g (ι y) A B) x * n x A * n x B)
        + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
            (pd3 c (fun y => n y A) x * n x B + n x A * pd3 c (fun y => n y B) x) := by
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hιd
  have hdir : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => n y A) x := fun A =>
    (differentiableAt_apply (𝕜 := ℝ) (i := A) (f := n x)).comp x hn
  have hfun : (fun y => gip g (ι y) (n y) (n y))
      = fun y => ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * n y B := by
    funext y
    rfl
  rw [hfun]
  have hinner : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * n y B) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * n y A * n y B)
      (fun B _ => ((hcomp A B).mul (hdir A)).mul (hdir B))
    have heq : (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * n y B)
        = ∑ B : Fin 4, fun y => g (ι y) A B * n y A * n y B := by
      funext y
      simp
    rw [heq]
    exact h
  rw [pd3_sum_finset (a := c)
    (F := fun A y => ∑ B : Fin 4, g (ι y) A B * n y A * n y B) (x := x)
    (hF := fun A _ => hinner A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := c)
    (F := fun B y => g (ι y) A B * n y A * n y B) (x := x)
    (hF := fun B _ => ((hcomp A B).mul (hdir A)).mul (hdir B))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * n y A) (g := fun y => n y B)
    (hf := (hcomp A B).mul (hdir A)) (hg := hdir B)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => n y A)
    (hf := hcomp A B) (hg := hdir A)]
  ring

/-- The chart derivative of `g(n, J_b)` along the slice, expanded: the derivative of the metric
composed with the immersion, the derivative of the normal, and the derivative of the frame. -/
lemma pd3_gip_jac_expand (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x) (b c : Fin 3) :
    pd3 c (fun y => ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b) x
      = (∑ A : Fin 4, ∑ B : Fin 4,
          pd3 c (fun y => g (ι y) A B) x * n x A * jac34 ι x B b)
        + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
            (pd3 c (fun y => n y A) x * jac34 ι x B b
              + n x A * pd3 c (fun y => jac34 ι y B b) x) := by
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun z => g z A B) (ι x) := fun A B =>
    ((hs.smooth A B).differentiableOn (by simp)).differentiableAt (hs.isOpen.mem_nhds hx)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hcomp : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (hg A B).comp x hιd
  have hdir : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => n y A) x := fun A =>
    (differentiableAt_apply (𝕜 := ℝ) (i := A) (f := n x)).comp x hn
  have hjac : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => jac34 ι y B b) x := fun B =>
    jac34_differentiableAt hι B b
  have hinner : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b) x := by
    intro A
    have h := DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * n y A * jac34 ι y B b)
      (fun B _ => ((hcomp A B).mul (hdir A)).mul (hjac B))
    have heq : (fun y => ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b)
        = ∑ B : Fin 4, fun y => g (ι y) A B * n y A * jac34 ι y B b := by
      funext y
      simp
    rw [heq]
    exact h
  rw [pd3_sum_finset (a := c)
    (F := fun A y => ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b) (x := x)
    (hF := fun A _ => hinner A)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := c)
    (F := fun B y => g (ι y) A B * n y A * jac34 ι y B b) (x := x)
    (hF := fun B _ => ((hcomp A B).mul (hdir A)).mul (hjac B))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * n y A) (g := fun y => jac34 ι y B b)
    (hf := (hcomp A B).mul (hdir A)) (hg := hjac B)]
  rw [pd3_mul (f := fun y => g (ι y) A B) (g := fun y => n y A)
    (hf := hcomp A B) (hg := hdir A)]
  ring

/-- The same derivative, when the normal is orthogonal to the frame: the derivative of
`g(n, J_b) = 0` vanishes. -/
lemma pd3_gip_jac_eq_zero (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b = 0) (b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4,
        pd3 c (fun y => g (ι y) A B) x * n x A * jac34 ι x B b)
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => n y A) x * jac34 ι x B b
            + n x A * pd3 c (fun y => jac34 ι y B b) x) = 0 := by
  rw [← pd3_gip_jac_expand hs hx hι hn b c]
  refine (pd3_congr (x := x) ?_).trans (pd3_const c 0 x)
  filter_upwards [hnorm] with y hy
  exact hy b

/-- The same derivative, when the vector field is a unit timelike normal: the derivative of
`g(n, n) = -1` vanishes. -/
lemma pd3_gip_normal_eq_zero (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hnorm : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4,
        pd3 c (fun y => g (ι y) A B) x * n x A * n x B)
      + ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (pd3 c (fun y => n y A) x * n x B + n x A * pd3 c (fun y => n y B) x) = 0 := by
  rw [← pd3_gip_expand hs hx hι hn c, pd3_congr (x := x) hnorm]
  exact pd3_const c (-1) x

/-- Metric compatibility in the slice frame: contracting the derivative of the metric composed with
the immersion with two vectors splits into the two Christoffel contractions, one for each slot.

With `u = n` and `v = J_b` the two sums are exactly the Christoffel parts of `⟨∇_c n, J_b⟩` and
`⟨n, ∇_c J_b⟩`, which is what turns the derivative of `g(n, J_b) = 0` into the Weingarten equation. -/
lemma pd3_metric_gip_split (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (u v : Fin 4 → ℝ) (c : Fin 3) :
    (∑ a : Fin 4, ∑ b : Fin 4, pd3 c (fun y => g (ι y) a b) x * u a * v b)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          (christoffel g F E a (ι x) * g (ι x) F b
            + christoffel g F E b (ι x) * g (ι x) a F) * jac34 ι x E c * u a * v b := by
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pd3_metric_eq_christoffel_spacetime hs ι x hx hιd a b c]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]

/-- Reindexing a fourfold sum over `Fin 4`: exchanging the outermost and the innermost position. -/
lemma sum4_outer_inner (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        exact Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := Finset.sum_comm

/-- Reindexing a fourfold sum over `Fin 4`: exchanging the second and the fourth position. -/
lemma sum4_second_fourth (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        exact Finset.sum_comm

/-- The covariant derivative of the normal along the slice, `(∇_c n)^A`. -/
noncomputable def connDN (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (c : Fin 3) (A : Fin 4) (x : Coords3) : ℝ :=
  pd3 c (fun y => n y A) x
    + ∑ C : Fin 4, ∑ D : Fin 4, christoffel g A C D (ι x) * jac34 ι x C c * n x D

/-- The Weingarten relation: the tangential components of the covariant derivative of the normal
are the second fundamental form, `⟨∇_c n, J_b⟩ = K_{cb}`. -/
lemma gip_connDN_jac (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b = 0) (b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * jac34 ι x B b)
      = secondFundForm g ι n x c b := by
  -- the three pieces of the derivative of `g(n, J_b)` along the slice
  set P : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    pd3 c (fun y => g (ι y) A B) x * n x A * jac34 ι x B b with hP
  set Q : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * pd3 c (fun y => n y A) x * jac34 ι x B b with hQ
  set R : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * n x A * pd3 c (fun y => jac34 ι y B b) x with hR
  -- the two pieces of the Christoffel contraction of the metric
  set part1 : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E a (ι x) * g (ι x) F d * jac34 ι x E c * n x a * jac34 ι x d b with hpart1
  set part2 : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * jac34 ι x d b with hpart2
  -- the Christoffel part of the goal's left side, summed outwards
  set T1 : ℝ := ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
    g (ι x) A B * christoffel g A C D (ι x) * jac34 ι x C c * n x D * jac34 ι x B b with hT1
  -- the derivative of `g(n, J_b)` vanishes, since the normal is orthogonal to the frame
  have hzero : P + Q + R = 0 := by
    have h := pd3_gip_jac_eq_zero hs hx hι hn hnorm b c
    have hsplit : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => n y A) x * jac34 ι x B b
          + n x A * pd3 c (fun y => jac34 ι y B b) x)) = Q + R := by
      rw [hQ, hR]
      simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
    rw [hP]
    linarith [h, hsplit]
  -- metric compatibility splits `P` into the two Christoffel contractions
  have hPsplit : P = part1 + part2 := by
    rw [hP, hpart1, hpart2,
      pd3_metric_gip_split (hs := hs) (hx := hx) (hι := hι) (u := fun A => n x A)
        (v := fun B => jac34 ι x B b) (c := c)]
    simp only [add_mul, Finset.sum_add_distrib]
  -- the same two pieces, read as the Christoffel part of `⟨∇n, J_b⟩`
  have hT1part1 : T1 = part1 := by
    rw [hT1, hpart1, sum4_outer_inner]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    ring
  -- the first term of `R` is `-K`, the second is `part2`
  have hK : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * connD g ι c b B x)
      = - secondFundForm g ι n x c b := by
    rw [secondFundForm_eq_connD, neg_neg]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  have hRpart2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A *
        (∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g B C D (ι x) * jac34 ι x C c * jac34 ι x D b)) = part2 := by
    rw [hpart2]
    simp only [Finset.mul_sum]
    rw [sum4_second_fourth]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    ring
  have hpd : ∀ B : Fin 4, pd3 c (fun y => jac34 ι y B b) x
      = connD g ι c b B x - ∑ C : Fin 4, ∑ D : Fin 4,
          christoffel g B C D (ι x) * jac34 ι x C c * jac34 ι x D b := by
    intro B
    simp only [connD]
    ring
  have hR2 : R = - secondFundForm g ι n x c b - part2 := by
    rw [hR, ← hK, ← hRpart2]
    simp only [hpd, mul_sub, Finset.sum_sub_distrib]
  -- the goal's left side is `Q + T1`
  have hgoal : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * jac34 ι x B b)
      = Q + T1 := by
    rw [hQ, hT1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [connDN, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hgoal]
  linarith [hzero, hPsplit, hT1part1, hR2]

/-- The normal component of the covariant derivative of the normal vanishes, `⟨∇_c n, n⟩ = 0`:
the derivative of the normalisation `g(n, n) = -1`. -/
lemma gip_connDN_normal (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (hunit : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * n x B) = 0 := by
  set Pn : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    pd3 c (fun y => g (ι y) A B) x * n x A * n x B with hPn
  set Qn : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * pd3 c (fun y => n y A) x * n x B with hQn
  set R2 : ℝ := ∑ A : Fin 4, ∑ B : Fin 4,
    g (ι x) A B * n x A * pd3 c (fun y => n y B) x with hR2
  set part1n : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E a (ι x) * g (ι x) F d * jac34 ι x E c * n x a * n x d with hp1
  set part2n : ℝ := ∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
    christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * n x d with hp2
  set T1n : ℝ := ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
    g (ι x) A B * christoffel g A C D (ι x) * jac34 ι x C c * n x D * n x B with hT1n
  -- the derivative of `g(n, n)` vanishes
  have hzero : Pn + Qn + R2 = 0 := by
    have h := pd3_gip_normal_eq_zero hs hx hι hn hunit c
    have hsplit : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        (pd3 c (fun y => n y A) x * n x B + n x A * pd3 c (fun y => n y B) x)) = Qn + R2 := by
      rw [hQn, hR2]
      simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
    rw [hPn]
    linarith [h, hsplit]
  -- the two halves of the derivative of the normal agree
  have hR2eq : R2 = Qn := by
    rw [hR2, hQn]
    have hswap : (∑ A : Fin 4, ∑ B : Fin 4,
          g (ι x) A B * n x A * pd3 c (fun y => n y B) x)
        = ∑ B : Fin 4, ∑ A : Fin 4,
          g (ι x) A B * n x A * pd3 c (fun y => n y B) x := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  -- metric compatibility splits `Pn` into the two Christoffel contractions
  have hPsplit : Pn = part1n + part2n := by
    rw [hPn, hp1, hp2,
      pd3_metric_gip_split (hs := hs) (hx := hx) (hι := hι) (u := fun A => n x A)
        (v := fun B => n x B) (c := c)]
    simp only [add_mul, Finset.sum_add_distrib]
  -- with both slots equal to the normal, the two contractions are the same
  have hpart2eq : part2n = part1n := by
    rw [hp2, hp1]
    have hswap : (∑ a : Fin 4, ∑ d : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * n x d)
        = ∑ d : Fin 4, ∑ a : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
          christoffel g F E d (ι x) * g (ι x) a F * jac34 ι x E c * n x a * n x d :=
      Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    rw [metric_symm hs hx v F]
    ring
  -- the Christoffel part of the goal is the first contraction
  have hT1part1 : T1n = part1n := by
    rw [hT1n, hp1, sum4_outer_inner]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    ring
  have hgoal : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * connDN g ι n c A x * n x B)
      = Qn + T1n := by
    rw [hQn, hT1n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [connDN, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hgoal]
  linarith [hzero, hPsplit, hpart2eq, hT1part1, hR2eq]

/-- The Weingarten equation in vector form: the covariant derivative of the normal is the second
fundamental form with its frame index raised,
`∇_c n = Σ_a (h⁻¹ K_c·)_a J_a`.

The frame decomposition writes any vector as its tangential part plus its normal part; the two
pairings proved above give the tangential coefficients `K_cb` and kill the normal one. -/
lemma connDN_eq_secondFundForm (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (c : Fin 3) :
    (fun A : Fin 4 => connDN g ι n c A x)
      = Matrix.mulVec (jac34 ι x) (fun a : Fin 3 =>
          ∑ b : Fin 3, ginv3 (inducedMetric g ι) x a b * secondFundForm g ι n x c b) := by
  have hnormFin : ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0 :=
    hnorm.self_of_nhds
  have hunitFin : gip g (ι x) (n x) (n x) = -1 := hunit.self_of_nhds
  have hw := vec_eq_frame_sum hs ι n x hx himm hnormFin hunitFin
    (fun A : Fin 4 => connDN g ι n c A x)
  -- the tangential coefficients of the covariant derivative of the normal
  have h1 : Matrix.mulVec (Matrix.transpose (jac34 ι x))
        (Matrix.mulVec (g (ι x)) (fun A : Fin 4 => connDN g ι n c A x))
      = fun b : Fin 3 => secondFundForm g ι n x c b := by
    funext b
    have hgip := gip_connDN_jac hs hx hι hn hnorm b c
    rw [← hgip]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  -- the normal coefficient vanishes
  have h2 : dotProduct (n x)
        (Matrix.mulVec (g (ι x)) (fun A : Fin 4 => connDN g ι n c A x)) = 0 := by
    have hnorm0 := gip_connDN_normal hs hx hι hn hunit c
    rw [← hnorm0]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [metric_symm hs hx v u]
    ring
  rw [hw, h1, h2]
  simp only [zero_smul, sub_zero]
  rfl

end

/- inlined from `Gravitation.WeakCosmicCensorship.GaussCodazzi` -/
section


open Set Filter Topology
open StrongCosmicCensorship
open scoped Matrix


/-! ## A. The derivative of the connection matrix -/

/-- The derivative of the connection matrix along a slice direction, expanded through the product
rule and the chain rule: the derivative acts on the ambient Christoffel symbol through the frame,
and on the frame column itself. -/
lemma dW_apply {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d : Fin 3) (A F : Fin 4) :
    dW g ι a d x A F
      = (∑ E : Fin 4,
          (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C a)
            * jac34 ι x E d)
        + ∑ E : Fin 4, christoffel g A E F (ι x) * pd3 a (fun y => jac34 ι y E d) x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hG : ∀ E : Fin 4, DifferentiableAt ℝ (fun y => christoffel g A E F (ι y)) x :=
    fun E => christoffel_comp_differentiableAt hs hx hιd hdet A E F
  have hJ : ∀ E : Fin 4, DifferentiableAt ℝ (fun y => jac34 ι y E d) x :=
    fun E => jac34_differentiableAt hι2 E d
  show pd3 a (fun y => Wmat g ι d y A F) x
      = (∑ E : Fin 4,
          (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C a)
            * jac34 ι x E d)
        + ∑ E : Fin 4, christoffel g A E F (ι x) * pd3 a (fun y => jac34 ι y E d) x
  have hfun : (fun y => Wmat g ι d y A F)
      = fun y => ∑ E : Fin 4, christoffel g A E F (ι y) * jac34 ι y E d := by
    funext y
    rfl
  rw [hfun, pd3_sum_finset (a := a)
    (F := fun E y => christoffel g A E F (ι y) * jac34 ι y E d) (x := x)
    (hF := fun E _ => (hG E).mul (hJ E)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [pd3_mul (f := fun y => christoffel g A E F (ι y)) (g := fun y => jac34 ι y E d)
    (hf := hG E) (hg := hJ E),
    pd3_comp (a := a) (φ := christoffel g A E F) (ι := ι) (x := x)
      (hφ := christoffel_differentiableAt g
        (fun p q => ((hs.smooth p q).contDiffAt (hs.isOpen.mem_nhds hx)).of_le (by exact WithTop.coe_le_coe.mpr le_top))
        hdet A E F) (hι := hιd)]

/-- Rotating a triple sum over `Fin 4`: the outermost index moves to the innermost position. -/
lemma sum3_rotate_gc (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
      = ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, f a b c := by
  rw [Finset.sum_comm (f := fun a b => ∑ c : Fin 4, f a b c)]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- The product of two connection matrices, as a frame contraction: the first frame column carries
the `c` direction and the second the `d` direction, and the two ambient Christoffel symbols are
contracted in the middle index. -/
lemma Wmat_mul_apply (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (c d : Fin 3) (A F : Fin 4) :
    (Wmat g ι c x * Wmat g ι d x) A F
      = ∑ B : Fin 4, ∑ E : Fin 4, jac34 ι x B c * jac34 ι x E d *
          (∑ G : Fin 4,
            christoffel g A B G (ι x) * christoffel g G E F (ι x)) := by
  have hWc : ∀ k : Fin 4, Wmat g ι c x A k
      = ∑ D : Fin 4, christoffel g A D k (ι x) * jac34 ι x D c := fun k => rfl
  have hWd : ∀ k : Fin 4, Wmat g ι d x k F
      = ∑ C : Fin 4, christoffel g k C F (ι x) * jac34 ι x C d := fun k => rfl
  rw [Matrix.mul_apply]
  calc ∑ k : Fin 4, Wmat g ι c x A k * Wmat g ι d x k F
      = ∑ k : Fin 4,
          (∑ D : Fin 4, christoffel g A D k (ι x) * jac34 ι x D c)
            * (∑ C : Fin 4, christoffel g k C F (ι x) * jac34 ι x C d) :=
        Finset.sum_congr rfl fun k _ => by rw [hWc k, hWd k]
    _ = ∑ k : Fin 4, ∑ D : Fin 4, ∑ C : Fin 4,
          christoffel g A D k (ι x) * jac34 ι x D c
            * (christoffel g k C F (ι x) * jac34 ι x C d) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul_sum]
    _ = ∑ D : Fin 4, ∑ C : Fin 4, ∑ k : Fin 4,
          christoffel g A D k (ι x) * jac34 ι x D c
            * (christoffel g k C F (ι x) * jac34 ι x C d) :=
        sum3_rotate_gc (fun k D C =>
          christoffel g A D k (ι x) * jac34 ι x D c
            * (christoffel g k C F (ι x) * jac34 ι x C d))
    _ = ∑ B : Fin 4, ∑ E : Fin 4, jac34 ι x B c * jac34 ι x E d *
          (∑ G : Fin 4,
            christoffel g A B G (ι x) * christoffel g G E F (ι x)) := by
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun G _ => ?_
        ring

/-! ## B. Reindexing lemmas for the contracted identities

The identities below are fourfold sums over the same index type in different orders.  These two
reindexings are the only permutations the algebra needs.
-/

/-- Reindexing a fourfold sum by the permutation that swaps the first and third indices. -/
def perm13 (x : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (x.2.2.1, x.2.1, x.1, x.2.2.2)

def perm13Equiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun := perm13
  invFun := perm13
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

lemma sum4_swap13 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f c b a d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv perm13Equiv _ _ (by intro x; rfl)

/-- Reversing the order of the two innermost summations. -/
lemma sum4_nest34 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ c : Fin 4, f a b c d := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_comm

/-! ## C. The covariant derivative of the pairing -/

/-- The chart derivative of the pairing of `connD` with a vector field, expanded: the derivative
acts on the metric, on the connection and on the vector. -/
lemma pd3_gip_connD {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (V : Coords3 → Coords)
    (hV : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => V y B) x) (p q r : Fin 3) :
    pd3 p (fun y => gip g (ι y) (fun A => connD g ι q r A y) (V y)) x
      = ∑ A : Fin 4, ∑ B : Fin 4,
          ((∑ E : Fin 4,
              (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
                + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
              * jac34 ι x E p)
            * connD g ι q r A x * V x B
          + g (ι x) A B * pd3 p (fun y => connD g ι q r A y) x * V x B
          + g (ι x) A B * connD g ι q r A x * pd3 p (fun y => V y B) x) := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hιd : DifferentiableAt ℝ ι x := hι.differentiableAt (by norm_num)
  have hg : ∀ A B : Fin 4, DifferentiableAt ℝ (fun y => g (ι y) A B) x :=
    fun A B => (((hs.smooth A B).contDiffAt (hs.isOpen.mem_nhds hx)).differentiableAt
      (by norm_num)).comp x hιd
  have hconn : ∀ A : Fin 4, DifferentiableAt ℝ (fun y => connD g ι q r A y) x :=
    fun A => connD_differentiableAt hs hx hι hdet q r A
  have hgip : (fun y => gip g (ι y) (fun A => connD g ι q r A y) (V y))
      = fun y => ∑ A : Fin 4, ∑ B : Fin 4,
          g (ι y) A B * connD g ι q r A y * V y B := by
    funext y
    simp only [gip]
  rw [hgip]
  have hrow : ∀ A : Fin 4, DifferentiableAt ℝ
      (fun y => ∑ B : Fin 4, g (ι y) A B * connD g ι q r A y * V y B) x := by
    intro A
    exact DifferentiableAt.sum (u := Finset.univ)
      (A := fun B y => g (ι y) A B * connD g ι q r A y * V y B)
      (fun B _ => ((hg A B).mul (hconn A)).mul (hV B))
  rw [pd3_sum_finset (a := p)
    (F := fun A y => ∑ B : Fin 4, g (ι y) A B * connD g ι q r A y * V y B) (x := x)
    (hF := fun A _ => hrow A)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [pd3_sum_finset (a := p)
    (F := fun B y => g (ι y) A B * connD g ι q r A y * V y B) (x := x)
    (hF := fun B _ => ((hg A B).mul (hconn A)).mul (hV B))]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [pd3_mul (f := fun y => g (ι y) A B * connD g ι q r A y) (g := fun y => V y B)
      (hf := (hg A B).mul (hconn A)) (hg := hV B),
    pd3_mul (f := fun y => g (ι y) A B) (g := fun y => connD g ι q r A y)
      (hf := hg A B) (hg := hconn A),
    pd3_metric_eq_christoffel_spacetime hs ι x hx hιd A B p]
  ring

/-- The covariant derivative of the pairing: the pairing of `connDD` with a vector field is the
chart derivative of the pairing of `connD` with it, minus the pairing of `connD` with the covariant
derivative of the vector.  This is the Leibniz rule for the connection, and its proof is exactly
metric compatibility. -/
lemma gip_connDD_eq {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (V : Coords3 → Coords)
    (hV : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => V y B) x) (p q r : Fin 3) :
    gip g (ι x) (fun A => connDD g ι p q r A x) (V x)
      = pd3 p (fun y => gip g (ι y) (fun A => connD g ι q r A y) (V y)) x
        - gip g (ι x) (fun A => connD g ι q r A x)
            (fun B => pd3 p (fun y => V y B) x
              + ∑ C : Fin 4, ∑ D : Fin 4,
                  christoffel g B C D (ι x) * jac34 ι x C p * V x D) := by
  have hI : (fun A : Fin 4 => connDD g ι p q r A x)
      = fun A => pd3 p (fun y => connD g ι q r A y) x
          + ∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x := by
    funext A
    exact connDD_eq g ι p q r A x
  have hIsum : (fun A : Fin 4 => pd3 p (fun y => connD g ι q r A y) x
        + ∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x)
      = (fun A => pd3 p (fun y => connD g ι q r A y) x)
        + (fun A => ∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x) := rfl
  rw [hI, hIsum, gip_add_left, pd3_gip_connD hs hx hι hdet V hV p q r]
  -- the residual index identity: the connection matrix contracted with the frame is the
  -- metric-compatibility derivative, and the frame contraction of the quadratic part is the
  -- Christoffel symbol contracted with the frame on the same index
  have hres : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
        ((∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x) * V x B))
      + (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι q r A x *
            (∑ C : Fin 4, ∑ D : Fin 4,
              christoffel g B C D (ι x) * jac34 ι x C p * V x D)))
      = ∑ A : Fin 4, ∑ B : Fin 4,
          (∑ E : Fin 4,
            (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
              + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
            * jac34 ι x E p) * connD g ι q r A x * V x B := by
    have h1 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          ((∑ F : Fin 4, Wmat g ι p x A F * connD g ι q r F x) * V x B))
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ F : Fin 4, ∑ E : Fin 4,
            g (ι x) A B * ((christoffel g A E F (ι x) * jac34 ι x E p)
              * connD g ι q r F x) * V x B := by
      simp only [Wmat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun E _ => by ring
    have h2 : (∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B *
          (connD g ι q r A x *
            (∑ C : Fin 4, ∑ D : Fin 4,
              christoffel g B C D (ι x) * jac34 ι x C p * V x D)))
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            g (ι x) A B * (connD g ι q r A x *
              (christoffel g B C D (ι x) * jac34 ι x C p * V x D)) := by
      simp only [Finset.mul_sum]
    have hFX : (∑ A : Fin 4, ∑ B : Fin 4, ∑ F : Fin 4, ∑ E : Fin 4,
          g (ι x) A B * ((christoffel g A E F (ι x) * jac34 ι x E p)
            * connD g ι q r F x) * V x B)
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E A (ι x) * g (ι x) F B
              * jac34 ι x E p * connD g ι q r A x * V x B := by
      rw [sum4_swap13 (f := fun A B F E =>
        g (ι x) A B * ((christoffel g A E F (ι x) * jac34 ι x E p)
          * connD g ι q r F x) * V x B)]
      rw [sum4_nest34]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => by ring
    have hFY : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          g (ι x) A B * (connD g ι q r A x *
            (christoffel g B C D (ι x) * jac34 ι x C p * V x D)))
        = ∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F
              * jac34 ι x E p * connD g ι q r A x * V x B := by
      rw [sum4_swap (f := fun A B C D =>
        g (ι x) A B * (connD g ι q r A x *
          (christoffel g B C D (ι x) * jac34 ι x C p * V x D)))]
      rw [sum4_swap13 (f := fun A B C D =>
        g (ι x) C D * (connD g ι q r C x *
          (christoffel g D A B (ι x) * jac34 ι x A p * V x B)))]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => by ring
    have hXYc :
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E A (ι x) * g (ι x) F B
              * jac34 ι x E p * connD g ι q r A x * V x B)
        + (∑ A : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4, ∑ F : Fin 4,
            christoffel g F E B (ι x) * g (ι x) A F
              * jac34 ι x E p * connD g ι q r A x * V x B)
        = ∑ A : Fin 4, ∑ B : Fin 4,
            (∑ E : Fin 4,
              (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
                + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
              * jac34 ι x E p) * connD g ι q r A x * V x B := by
      have hbody : ∀ A B E : Fin 4,
          (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
              * jac34 ι x E p * connD g ι q r A x * V x B)
            + (∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F
                * jac34 ι x E p * connD g ι q r A x * V x B)
          = (∑ F : Fin 4, christoffel g F E A (ι x) * g (ι x) F B
              + ∑ F : Fin 4, christoffel g F E B (ι x) * g (ι x) A F)
              * jac34 ι x E p * connD g ι q r A x * V x B := by
        intro A B E
        simp only [add_mul, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ => ?_
      exact hbody A B E
    rw [h1, h2, hFX, hFY]
    exact hXYc
  -- split the pairing of `connD` with the covariant derivative of the vector
  have hDVsplit : (fun B : Fin 4 => pd3 p (fun y => V y B) x
        + ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g B C D (ι x) * jac34 ι x C p * V x D)
      = (fun B : Fin 4 => pd3 p (fun y => V y B) x)
        + (fun B => ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g B C D (ι x) * jac34 ι x C p * V x D) := rfl
  rw [hDVsplit, gip_add_right]
  simp only [gip, mul_assoc, Finset.sum_add_distrib] at hres ⊢
  linarith [hres]

/-! ## D. The Gauss relation in the form the commutator differentiates

The commutator `connDD c d b - connDD d c b` is paired with the frame column `a`.  Two inputs are
needed: the pairing of `connD` with a frame column is the induced Christoffel symbol contracted
with the induced metric, and the derivative of that pairing.  The first holds only where the induced
metric is invertible, so it is stated as an eventual equality; the second is that equality
differentiated, with metric compatibility of the induced connection supplying the derivative of
the induced metric.
-/

/-- The pairing of the first covariant derivative of the frame with a frame column is the induced
Christoffel symbol contracted with the induced metric, near the point.  The Gauss second-fundamental-
form identity is normal-free, and only the invertibility of the induced metric is needed to identify
its right-hand side with the Christoffel contraction; the immersion may degenerate away from the
point. -/
lemma gauss_gip_connD_jac {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (inducedMetric g ι x).det ≠ 0) (a b d : Fin 3) :
    (fun y => gip g (ι y) (fun A => connD g ι a b A y) (fun A => jac34 ι y A d))
      =ᶠ[𝓝 x] fun y => ∑ e : Fin 3,
        christoffel3 (inducedMetric g ι) e a b y * inducedMetric g ι y e d := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hu : ∀ᶠ y in 𝓝 x, ι y ∈ U :=
    hι2.continuousAt.preimage_mem_nhds (hs.isOpen.mem_nhds hx)
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ι y :=
    (hι.eventually (by simp)).mono fun y hy => hy.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hcomp : ∀ p q : Fin 3, ContinuousAt (fun y => inducedMetric g ι y p q) x :=
    fun p q => (inducedMetric_contDiffAt hs hx hι p q).continuousAt
  have hM : ContinuousAt (fun y => (inducedMetric g ι y : Fin 3 → Fin 3 → ℝ)) x :=
    continuousAt_pi' fun p => continuousAt_pi' fun q => hcomp p q
  have hdetc : ContinuousAt (fun y => (inducedMetric g ι y).det) x :=
    (continuous_id.matrix_det).continuousAt.comp hM
  have hdet' : ∀ᶠ y in 𝓝 x, (inducedMetric g ι y).det ≠ 0 := hdetc.eventually_ne hdet
  filter_upwards [hu, hev, hdet'] with y hy hcy hdy
  have h2 := gauss_secondFundForm hs ι y hy hcy a b d
  have hcc := sum_christoffel3_mul_metric (h := inducedMetric g ι) (x := y)
    (isUnit_iff_ne_zero.mpr hdy)
    (fun p q => inducedMetric_symm hs ι y hy p q) a b d
  have hsymd : pd3 a (fun z => inducedMetric g ι z b d) y
      = pd3 a (fun z => inducedMetric g ι z d b) y := by
    refine pd3_congr (a := a) (x := y) ?_
    filter_upwards [hcy.continuousAt.preimage_mem_nhds (hs.isOpen.mem_nhds hy)] with z hz
    exact inducedMetric_symm hs ι z hz b d
  rw [hsymd] at h2
  have hgip : gip g (ι y) (fun A => connD g ι a b A y) (fun A => jac34 ι y A d)
      = ∑ A : Fin 4, ∑ B : Fin 4,
          g (ι y) A B * (connD g ι a b A y * jac34 ι y B d) := by
    simp only [gip, mul_assoc]
  rw [hgip]
  linarith [h2, hcc]

/-- Metric compatibility of the induced connection with the symmetry of the induced metric assumed
only near the point.  The identity at the point needs symmetry there, which is supplied from the
symmetry near it; the derivative of `h` then sees only the values of `h` near the point. -/
lemma pd3_metric_eq_christoffel3' {h : Field3} {x : Coords3}
    (hdet : IsUnit (h x).det)
    (hsym : ∀ᶠ z in 𝓝 x, ∀ a b : Fin 3, h z a b = h z b a)
    (hsymx : ∀ a b : Fin 3, h x a b = h x b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  have hbc : pd3 a (fun z => h z c b) x = pd3 a (fun z => h z b c) x := by
    refine pd3_congr (a := a) (x := x) ?_
    filter_upwards [hsym] with z hz
    exact hz c b
  have h2 : ∑ e : Fin 3, christoffel3 h e a c x * h x b e
      = ∑ e : Fin 3, christoffel3 h e a c x * h x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsymx b e]
  rw [sum_christoffel3_mul_metric hdet hsymx a b c, h2,
    sum_christoffel3_mul_metric hdet hsymx a c b, hbc]
  ring

/-- The derivative of the pairing of `connD` with a frame column, in the induced Christoffel form:
the derivative acts on the induced Christoffel symbol and on the induced metric, and metric
compatibility replaces the derivative of the induced metric by two Christoffel contractions. -/
lemma pd3_gauss_gip {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (inducedMetric g ι x).det ≠ 0) (a b c d : Fin 3) :
    pd3 c (fun y => gip g (ι y) (fun A => connD g ι a b A y) (fun A => jac34 ι y A d)) x
      = ∑ e : Fin 3,
          pd3 c (fun y => christoffel3 (inducedMetric g ι) e a b y) x * inducedMetric g ι x e d
        + ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e a b x *
            ((∑ f : Fin 3, christoffel3 (inducedMetric g ι) f c e x * inducedMetric g ι x f d)
              + ∑ f : Fin 3, christoffel3 (inducedMetric g ι) f c d x * inducedMetric g ι x e f) := by
  have hu : ∀ᶠ y in 𝓝 x, ι y ∈ U :=
    (hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num) : ContDiffAt ℝ 2 ι x).continuousAt.preimage_mem_nhds
      (hs.isOpen.mem_nhds hx)
  have hsym : ∀ᶠ z in 𝓝 x, ∀ p q : Fin 3,
      inducedMetric g ι z p q = inducedMetric g ι z q p := by
    filter_upwards [hu] with z hz
    exact fun p q => inducedMetric_symm hs ι z hz p q
  have hΓD : ∀ e : Fin 3,
      DifferentiableAt ℝ (fun y => christoffel3 (inducedMetric g ι) e a b y) x :=
    fun e => christoffel3_inducedMetric_differentiableAt hs hx hι hdet e a b
  have hhD : ∀ e : Fin 3,
      DifferentiableAt ℝ (fun y => inducedMetric g ι y e d) x :=
    fun e => (inducedMetric_contDiffAt hs hx hι e d).differentiableAt (by norm_num)
  rw [pd3_congr (a := c) (x := x) (gauss_gip_connD_jac hs hx hι hdet a b d)]
  rw [pd3_sum_finset (ι := Fin 3) (s := Finset.univ) (a := c)
    (F := fun e y => christoffel3 (inducedMetric g ι) e a b y * inducedMetric g ι y e d) (x := x)
    (hF := fun e _ => (hΓD e).mul (hhD e))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pd3_mul (a := c) (f := fun y => christoffel3 (inducedMetric g ι) e a b y)
      (g := fun y => inducedMetric g ι y e d) (hf := hΓD e) (hg := hhD e),
    pd3_metric_eq_christoffel3' (h := inducedMetric g ι) (x := x)
      (isUnit_iff_ne_zero.mpr hdet) hsym
      (fun p q => inducedMetric_symm hs ι x hx p q) c e d]

/-- The pairing of the second covariant derivative of the frame with a frame column, expanded: the
Leibniz rule for the connection, the derivative of the Gauss relation, and the quadratic identity.
The connection terms of the derivative of the induced metric cancel against the quadratic part of the
pairing of two first derivatives, and what remains is the derivative of the induced Christoffel
symbol plus two Christoffel contractions plus the product of the two second fundamental forms. -/
lemma gauss_connDD_pair {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (p q r s : Fin 3) :
    gip g (ι x) (fun A => connDD g ι p q r A x) (fun A => jac34 ι x A s)
      = (∑ e : Fin 3,
          pd3 p (fun y => christoffel3 (inducedMetric g ι) e q r y) x
            * inducedMetric g ι x e s)
        + (∑ e : Fin 3, ∑ f : Fin 3,
            christoffel3 (inducedMetric g ι) e q r x *
              christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s)
        + secondFundForm g ι n x q r * secondFundForm g ι n x p s := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hhdet : IsUnit (inducedMetric g ι x).det :=
    inducedMetric_isUnit_det_slice hs ι n x hx himm hnorm hunit
  have hgdet : (g (ι x)).det ≠ 0 :=
    (isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)).ne_zero
  have hV : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => jac34 ι y B s) x :=
    fun B => jac34_differentiableAt hι2 B s
  have hconn : (fun B => pd3 p (fun y => jac34 ι y B s) x
        + ∑ C : Fin 4, ∑ D : Fin 4,
            christoffel g B C D (ι x) * jac34 ι x C p * jac34 ι x D s)
      = fun B => connD g ι p s B x := by
    funext B
    rfl
  have hLeib := gip_connDD_eq hs hx hι hgdet (fun y B => jac34 ι y B s) hV p q r
  rw [hconn] at hLeib
  have hderiv := pd3_gauss_gip hs hx hι hhdet.ne_zero q r p s
  have hquad := gip_connD_connD hs ι n x hx hι2 himm hnorm hunit q r p s
  have hC : (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
        (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x * inducedMetric g ι x e f))
      = ∑ e : Fin 3, ∑ f : Fin 3,
          christoffel3 (inducedMetric g ι) e q r x * inducedMetric g ι x e f
            * christoffel3 (inducedMetric g ι) f p s x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have hB : (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
        (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s))
      = ∑ e : Fin 3, ∑ f : Fin 3,
          christoffel3 (inducedMetric g ι) e q r x * christoffel3 (inducedMetric g ι) f p e x
            * inducedMetric g ι x f s := by
    simp only [Finset.mul_sum, mul_assoc]
  have hfactor : (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
        ((∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s)
          + ∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x * inducedMetric g ι x e f))
      = (∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
          (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x * inducedMetric g ι x f s))
        + ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
            (∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x * inducedMetric g ι x e f) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => mul_add _ _ _
  have harith : ∀ (u v w z : ℝ), u + (v + w) - (w - z) = u + v + z := by
    intro u v w z
    ring
  calc gip g (ι x) (fun A => connDD g ι p q r A x) (fun A => jac34 ι x A s)
      = pd3 p (fun y => gip g (ι y) (fun A => connD g ι q r A y) (fun A => jac34 ι y A s)) x
          - gip g (ι x) (fun A => connD g ι q r A x) (fun B => connD g ι p s B x) := hLeib
    _ = ((∑ e : Fin 3,
            pd3 p (fun y => christoffel3 (inducedMetric g ι) e q r y) x
              * inducedMetric g ι x e s)
          + ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x *
              ((∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p e x
                  * inducedMetric g ι x f s)
                + ∑ f : Fin 3, christoffel3 (inducedMetric g ι) f p s x
                    * inducedMetric g ι x e f))
        - ((∑ e : Fin 3, ∑ f : Fin 3,
              christoffel3 (inducedMetric g ι) e q r x * inducedMetric g ι x e f
                * christoffel3 (inducedMetric g ι) f p s x)
            - secondFundForm g ι n x q r * secondFundForm g ι n x p s) := by
        rw [hderiv, hquad]
    _ = (∑ e : Fin 3,
            pd3 p (fun y => christoffel3 (inducedMetric g ι) e q r y) x
              * inducedMetric g ι x e s)
          + (∑ e : Fin 3, ∑ f : Fin 3,
              christoffel3 (inducedMetric g ι) e q r x * christoffel3 (inducedMetric g ι) f p e x
                * inducedMetric g ι x f s)
          + secondFundForm g ι n x q r * secondFundForm g ι n x p s := by
        rw [hfactor, hB, hC]
        exact harith _ _ _ _

/-- The involution of a fivefold index tuple that swaps the outermost and the innermost index. -/
def perm15 (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (x.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.1)

def perm15Equiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
    (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun := perm15
  invFun := perm15
  left_inv := by rintro ⟨a, b, c, d, e⟩; rfl
  right_inv := by rintro ⟨a, b, c, d, e⟩; rfl

/-- Swapping the outermost and the innermost of five nested sums. -/
lemma sum5_swap15 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, f a b c d e)
      = ∑ e : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, f a b c d e := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv perm15Equiv _ _ (by intro x; rfl)

/-- The four-cycle of a fivefold index tuple that moves the first index to the last place. -/
def perm15b (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (x.2.2.1, x.2.1, x.2.2.2.1, x.2.2.2.2, x.1)

def perm15bEquiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
    (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun := perm15b
  invFun := fun x => (x.2.2.2.2, x.2.1, x.1, x.2.2.1, x.2.2.2.1)
  left_inv := by rintro ⟨a, b, c, d, e⟩; rfl
  right_inv := by rintro ⟨a, b, c, d, e⟩; rfl

/-- Reordering five nested sums by the four-cycle `(a,b,c,d,e) ↦ (c,b,d,e,a)`. -/
lemma sum5_swap13 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, f a b c d e)
      = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, f e b a c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv perm15bEquiv _ _ (by intro x; rfl)

/-! ## E. The curvature matrix is the ambient Riemann tensor -/

/-- The curvature matrix of the pulled-back connection is the ambient Riemann tensor contracted
with two frame columns, `curvW a d A F = Σ_{B,E} J^B_a J^E_d R^A{}_{FBE}`.

The proof differentiates the connection matrix once more.  The terms in which the derivative acts
on the frame cancel between the two orders of the commutator, because mixed chart derivatives
commute and the embedding is `C³`; the terms in which it acts on the ambient Christoffel symbol
produce the derivative half of the chart Riemann tensor, and the quadratic part of the connection
matrices produces its quadratic half. -/
lemma curvW_eq_riemann {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hdet : (g (ι x)).det ≠ 0) (a d : Fin 3) (A F : Fin 4) :
    curvW g ι a d x A F
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d * riemann g A F B E (ι x) := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  -- the derivative of the frame cancels between the two orders
  have hcancel : (∑ E : Fin 4,
        christoffel g A E F (ι x) * pd3 a (fun y => jac34 ι y E d) x)
      = ∑ E : Fin 4,
          christoffel g A E F (ι x) * pd3 d (fun y => jac34 ι y E a) x := by
    refine Finset.sum_congr rfl fun E _ => ?_
    congr 1
    exact pd3_jac34_comm a d ι E x hι2
  -- the derivative half, first order
  have hfirst : (∑ E : Fin 4,
        (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C a)
          * jac34 ι x E d)
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d * pd B (christoffel g A E F) (ι x) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (f := fun E C =>
      pd C (christoffel g A E F) (ι x) * jac34 ι x C a * jac34 ι x E d)]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E _ => ?_
    ring
  -- the derivative half, second order
  have hsecond : (∑ E : Fin 4,
        (∑ C : Fin 4, pd C (christoffel g A E F) (ι x) * jac34 ι x C d)
          * jac34 ι x E a)
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d * pd E (christoffel g A B F) (ι x) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (f := fun E C =>
      pd C (christoffel g A E F) (ι x) * jac34 ι x C d * jac34 ι x E a)]
    conv_rhs => rw [Finset.sum_comm (f := fun B E =>
      jac34 ι x B a * jac34 ι x E d * pd E (christoffel g A B F) (ι x))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  -- the quadratic half with the two connection matrices swapped
  have hquad2 : (∑ B : Fin 4, ∑ E : Fin 4,
        jac34 ι x B d * jac34 ι x E a *
          (∑ G : Fin 4,
            christoffel g A B G (ι x) * christoffel g G E F (ι x)))
      = ∑ B : Fin 4, ∑ E : Fin 4,
          jac34 ι x B a * jac34 ι x E d *
            (∑ G : Fin 4,
              christoffel g A E G (ι x) * christoffel g G B F (ι x)) := by
    rw [Finset.sum_comm (f := fun B E =>
      jac34 ι x B d * jac34 ι x E a *
        (∑ G : Fin 4, christoffel g A B G (ι x) * christoffel g G E F (ι x)))]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E _ => ?_
    ring_nf
  have hcv : curvW g ι a d x A F
      = (dW g ι a d x A F - dW g ι d a x A F)
        + ((Wmat g ι a x * Wmat g ι d x) A F
          - (Wmat g ι d x * Wmat g ι a x) A F) := by
    simp only [curvW, Matrix.add_apply, Matrix.sub_apply]
  rw [hcv, dW_apply hs hx hι hdet a d A F, dW_apply hs hx hι hdet d a A F,
    Wmat_mul_apply g ι x a d A F, Wmat_mul_apply g ι x d a A F,
    hcancel, hfirst, hsecond, hquad2]
  simp only [riemann, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-! ## F. The Gauss equation -/

/-- The Gauss equation for a hypersurface, in frame components and with both sides lowered: the
ambient Riemann tensor contracted with four frame columns equals the intrinsic curvature of the
induced metric plus the quadratic term of the second fundamental form.

The proof pairs the commutator of the second covariant derivative with a frame column.  The pairing
of the second covariant derivative is evaluated by `gauss_connDD_pair`, its two instances are
subtracted, and the result is recognised, through the definition of `riemann3` and the symmetry of
the induced metric, as the intrinsic curvature plus the second fundamental form term; the curvature
matrix of the commutator is `curvW`, and `curvW_eq_riemann` identifies it with the ambient Riemann
tensor. -/
theorem gauss_curvature_lowered_c3 {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (hunit : gip g (ι x) (n x) (n x) = -1) (a b c d : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * jac34 ι x D d)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hgdet : (g (ι x)).det ≠ 0 :=
    (isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)).ne_zero
  -- the ambient pairing against a frame column, split at the metric
  have hsplit : ∀ u : Fin 4 → ℝ, gip g (ι x) u (fun D => jac34 ι x D a)
      = ∑ A : Fin 4, u A * (∑ D : Fin 4, g (ι x) A D * jac34 ι x D a) := by
    intro u
    simp only [gip]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => by ring
  -- the difference of the two pairings
  have hdiff : gip g (ι x) (fun A => connDD g ι c d b A x) (fun D => jac34 ι x D a)
        - gip g (ι x) (fun A => connDD g ι d c b A x) (fun D => jac34 ι x D a)
      = ∑ A : Fin 4, (connDD g ι c d b A x - connDD g ι d c b A x)
          * (∑ D : Fin 4, g (ι x) A D * jac34 ι x D a) := by
    rw [hsplit (fun A => connDD g ι c d b A x),
      hsplit (fun A => connDD g ι d c b A x), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun A _ => (sub_mul _ _ _).symm
  have hcurv : ∀ A : Fin 4, connDD g ι c d b A x - connDD g ι d c b A x
      = ∑ F : Fin 4, curvW g ι c d x A F * jac34 ι x F b := by
    intro A
    rw [connDD_sub_eq_curvW_apply hs hx hι hgdet c d b A, Matrix.mul_apply]
  -- the commutator pairing expanded into the ambient Riemann tensor
  have hH : gip g (ι x) (fun A => connDD g ι c d b A x) (fun D => jac34 ι x D a)
        - gip g (ι x) (fun A => connDD g ι d c b A x) (fun D => jac34 ι x D a)
      = ∑ A : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
          (jac34 ι x B c * jac34 ι x E d * riemann g A F B E (ι x))
            * jac34 ι x F b * (g (ι x) A D * jac34 ι x D a) := by
    rw [hdiff]
    simp only [hcurv]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [curvW_eq_riemann hs hx hι hgdet c d A F]
    simp only [Finset.sum_mul, Finset.mul_sum]
  -- the fivefold sum is the ambient side of the identity
  have hT : (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4, ∑ E : Fin 4,
          (g (ι x) A E * riemann g E B C D (ι x))
            * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d := by
    simp only [riemannLower, Finset.sum_mul, mul_assoc]
  -- the commutator pairing, with the induced metric symmetry, in the order of `hT`
  have hSH : (∑ A : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
        (jac34 ι x B c * jac34 ι x E d * riemann g A F B E (ι x))
          * jac34 ι x F b * (g (ι x) A D * jac34 ι x D a))
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4, ∑ E : Fin 4,
          (g (ι x) A E * riemann g E B C D (ι x))
            * jac34 ι x A a * jac34 ι x B b * jac34 ι x C c * jac34 ι x D d := by
    rw [sum5_swap13 (f := fun u v w z t =>
      (jac34 ι x z c * jac34 ι x t d * riemann g u v z t (ι x))
        * jac34 ι x v b * (g (ι x) u w * jac34 ι x w a))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => ?_
    rw [metric_symm hs hx p t]
    ring
  -- the contracted identity
  have hA1 : (∑ e : Fin 3,
        pd3 c (fun y => christoffel3 (inducedMetric g ι) e d b y) x
          * inducedMetric g ι x e a)
      = ∑ e : Fin 3, inducedMetric g ι x a e
          * pd3 c (fun y => christoffel3 (inducedMetric g ι) e d b y) x := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hA2 : (∑ e : Fin 3,
        pd3 d (fun y => christoffel3 (inducedMetric g ι) e c b y) x
          * inducedMetric g ι x e a)
      = ∑ e : Fin 3, inducedMetric g ι x a e
          * pd3 d (fun y => christoffel3 (inducedMetric g ι) e c b y) x := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hB1 : (∑ e : Fin 3, ∑ f : Fin 3,
        christoffel3 (inducedMetric g ι) e d b x
          * christoffel3 (inducedMetric g ι) f c e x * inducedMetric g ι x f a)
      = ∑ e : Fin 3, ∑ f : Fin 3, inducedMetric g ι x a e
          * christoffel3 (inducedMetric g ι) e c f x
            * christoffel3 (inducedMetric g ι) f d b x := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hB2 : (∑ e : Fin 3, ∑ f : Fin 3,
        christoffel3 (inducedMetric g ι) e c b x
          * christoffel3 (inducedMetric g ι) f d e x * inducedMetric g ι x f a)
      = ∑ e : Fin 3, ∑ f : Fin 3, inducedMetric g ι x a e
          * christoffel3 (inducedMetric g ι) e d f x
            * christoffel3 (inducedMetric g ι) f c b x := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [inducedMetric_symm hs ι x hx a e]
    ring
  have hK1 : secondFundForm g ι n x d b * secondFundForm g ι n x c a
      = secondFundForm g ι n x a c * secondFundForm g ι n x b d := by
    rw [secondFundForm_symm hs ι n x hx hι2 d b,
      secondFundForm_symm hs ι n x hx hι2 c a]
    ring
  have hK2 : secondFundForm g ι n x c b * secondFundForm g ι n x d a
      = secondFundForm g ι n x a d * secondFundForm g ι n x b c := by
    rw [secondFundForm_symm hs ι n x hx hι2 c b,
      secondFundForm_symm hs ι n x hx hι2 d a]
    ring
  have hgroup : ∀ p q r s u v : ℝ, p + q + r - (s + u + v) = (p - s) + (q - u) + (r - v) := by
    intro p q r s u v
    ring
  have hval : gip g (ι x) (fun A => connDD g ι c d b A x) (fun D => jac34 ι x D a)
        - gip g (ι x) (fun A => connDD g ι d c b A x) (fun D => jac34 ι x D a)
      = (∑ e : Fin 3, inducedMetric g ι x a e * riemann3 (inducedMetric g ι) e b c d x)
        + secondFundForm g ι n x a c * secondFundForm g ι n x b d
        - secondFundForm g ι n x a d * secondFundForm g ι n x b c := by
    rw [gauss_connDD_pair hs hx hι himm hnorm hunit c d b a,
      gauss_connDD_pair hs hx hι himm hnorm hunit d c b a]
    rw [hA1, hA2, hB1, hB2, hK1, hK2]
    simp only [riemann3, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_assoc]
    linarith
  rw [hT, ← hSH, ← hH]
  exact hval

/-! ## G. The Codazzi equation

The Codazzi equation is the normal half of the commutator of the second covariant derivative: the
pairing of `[∇_a, ∇_b] J_c` with the unit normal is the ambient Riemann tensor with the normal in
its first index, and the same pairing computed through the Leibniz rule is the antisymmetrised
covariant derivative of the second fundamental form.  The two computations meet after the curvature
symmetries move the normal from the first index to the last.

The pairing with the normal is what makes the normal's own derivative enter, through `connDN`; the
Weingarten equation identifies that derivative with the second fundamental form, and the
Christoffel terms it produces are exactly the connection terms of `covDeriv3`.  This is why the
statement below carries the normal as a differentiable field near the point and the immersion at
`C³`: the published form of the identity pins the normal only at the point, which does not determine
the derivative that the pairing differentiates. -/

/-- The derivative of the pairing of the first covariant derivative of the frame with the unit
normal: by the definition of the second fundamental form that pairing is `-K_{qr}`, so its
derivative is minus the derivative of the second fundamental form. -/
lemma pd3_gip_connD_normal (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3) (p q r : Fin 3) :
    pd3 p (fun y => gip g (ι y) (fun A => connD g ι q r A y) (n y)) x
      = - pd3 p (fun y => secondFundForm g ι n y q r) x := by
  have heq : (fun y => gip g (ι y) (fun A => connD g ι q r A y) (n y))
      =ᶠ[𝓝 x] fun y => - secondFundForm g ι n y q r :=
    Filter.Eventually.of_forall fun y => by
      show gip g (ι y) (fun A => connD g ι q r A y) (n y) = - secondFundForm g ι n y q r
      rw [secondFundForm_eq_neg_gip]
      ring
  rw [pd3_congr (a := p) (x := x) heq]
  simp only [pd3]
  simp

/-- The pairing of the first covariant derivative of the frame with the covariant derivative of the
normal is the induced Christoffel symbol contracted with the second fundamental form.  Both vectors
are decomposed in the frame: the frame derivative is the induced Christoffel combination tangent to
the slice plus the second fundamental form along the normal, the normal derivative is tangent by
Weingarten, and raising the free index of the second fundamental form with the inverse induced
metric leaves `∑_e Γ^e_{qr} K_{pe}`. -/
lemma gip_connD_connDN_normal {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 2 ι x)
    (hn : DifferentiableAt ℝ n x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (p q r : Fin 3) :
    gip g (ι x) (fun A => connD g ι q r A x) (fun A => connDN g ι n p A x)
      = ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x
          * secondFundForm g ι n x p e := by
  set X : Fin 3 → ℝ := fun e => christoffel3 (inducedMetric g ι) e q r x with hX
  set Y : Fin 3 → ℝ := fun e => ∑ b : Fin 3, ginv3 (inducedMetric g ι) x e b
    * secondFundForm g ι n x p b with hY
  have hv : ((jac34 ι x).mulVec X
        + fun A => secondFundForm g ι n x q r * n x A) = fun A => connD g ι q r A x := by
    funext A
    have hmv : ((jac34 ι x).mulVec X) A = ∑ e : Fin 3, X e * jac34 ι x A e := by
      simp only [Matrix.mulVec]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [Pi.add_apply, hmv, hX]
    exact (gauss_formula hs ι n x hx hι himm (hnorm.self_of_nhds)
      (hunit.self_of_nhds) q r A).symm
  have hw : (fun A => connDN g ι n p A x) = (jac34 ι x).mulVec Y := by
    have h := connDN_eq_secondFundForm hs hx hι hn himm hnorm hunit p
    simpa only [hY] using h
  rw [← hv, hw, gip_add_left g (ι x), gip_smul_left g (ι x),
    gip_normal_jac_vec hs ι n x hx (hnorm.self_of_nhds) Y, mul_zero, add_zero]
  rw [gip_jac_jac hs ι x hx X Y]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hraise : (∑ f : Fin 3, Y f * inducedMetric g ι x e f)
      = secondFundForm g ι n x p e := by
    calc (∑ f : Fin 3, Y f * inducedMetric g ι x e f)
        = ∑ f : Fin 3, ∑ b : Fin 3, ginv3 (inducedMetric g ι) x f b
            * secondFundForm g ι n x p b * inducedMetric g ι x e f := by
          simp only [hY, Finset.sum_mul]
      _ = ∑ b : Fin 3, secondFundForm g ι n x p b
            * (∑ f : Fin 3, ginv3 (inducedMetric g ι) x f b
                * inducedMetric g ι x e f) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
      _ = secondFundForm g ι n x p e := by
          have hif : ∀ b : Fin 3, secondFundForm g ι n x p b
              * (∑ f : Fin 3, ginv3 (inducedMetric g ι) x f b
                * inducedMetric g ι x e f)
              = if e = b then secondFundForm g ι n x p b else 0 := by
            intro b
            rw [sum_ginv3_mul_inducedMetric hs ι n x hx himm (hnorm.self_of_nhds)
              (hunit.self_of_nhds) e b]
            split_ifs <;> ring
          simp only [hif]
          rw [Finset.sum_ite_eq]
          simp
  rw [← hraise, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- The pairing of the second covariant derivative of the frame with the unit normal, evaluated by
the Leibniz rule and the two pairings: minus the derivative of the second fundamental form and the
Christoffel contraction. -/
lemma gip_connDD_normal {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x)
    (hn : DifferentiableAt ℝ n x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (p q r : Fin 3) :
    gip g (ι x) (fun A => connDD g ι p q r A x) (n x)
      = - pd3 p (fun y => secondFundForm g ι n y q r) x
        - ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x
            * secondFundForm g ι n x p e := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hgdet : (g (ι x)).det ≠ 0 :=
    (isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)).ne_zero
  have hnB : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => n y B) x :=
    fun B => differentiableAt_pi.mp hn B
  have h := gip_connDD_eq hs hx hι hgdet n hnB p q r
  have hGN := gip_connD_connDN_normal hs hx hι2 hn himm hnorm hunit p q r
  have hGN' : gip g (ι x) (fun A => connD g ι q r A x)
      (fun B => pd3 p (fun y => n y B) x + ∑ C : Fin 4, ∑ D : Fin 4,
        christoffel g B C D (ι x) * jac34 ι x C p * n x D) =
      ∑ e : Fin 3, christoffel3 (inducedMetric g ι) e q r x
        * secondFundForm g ι n x p e := hGN
  rw [pd3_gip_connD_normal g ι n x p q r, hGN'] at h
  exact h

/-- The five-tuple permutation `(a, b, c, d, e) ↦ (c, b, d, e, a)`. -/
private def perm5Rotate (x : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (x.2.2.1, x.2.1, x.2.2.2.1, x.2.2.2.2, x.1)

private def perm5RotateEquiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
    (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun := perm5Rotate
  invFun := fun x => (x.2.2.2.2, x.2.1, x.1, x.2.2.1, x.2.2.2.1)
  left_inv := by rintro ⟨a, b, c, d, e⟩; rfl
  right_inv := by rintro ⟨a, b, c, d, e⟩; rfl

/-- Rotating five nested sums: the summand is unchanged, the summation order moves the first index
to the last place and the third to the first. -/
private lemma sum5_rotate (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, f a b c d e)
      = ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, f a b c d e := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv perm5RotateEquiv _ _ (by intro x; rfl)

/-- The four-tuple permutation `(a, b, c, d) ↦ (c, d, b, a)`. -/
private def perm4Acbd (x : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (x.2.2.1, x.2.2.2, x.2.1, x.1)

private def perm4AcbdEquiv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃
    (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun := perm4Acbd
  invFun := fun x => (x.2.2.2, x.2.2.1, x.1, x.2.1)
  left_inv := by rintro ⟨a, b, c, d⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

/-- The curvature side of the Codazzi equation: the commutator of the second covariant derivative of
the frame, paired with the unit normal, is minus the ambient Riemann tensor contracted with the
frame columns and the normal in its last index. -/
lemma gip_connDD_comm_normal {U : Set Coords} {g : MetricField} {ι : Coords3 → Coords}
    {n : Coords3 → Coords} {x : Coords3}
    (hs : IsSpacetime U g) (hx : ι x ∈ U) (hι : ContDiffAt ℝ 3 ι x) (p q r : Fin 3) :
    gip g (ι x) (fun A => connDD g ι p q r A x) (n x)
        - gip g (ι x) (fun A => connDD g ι q p r A x) (n x)
      = - ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A p * jac34 ι x B q
            * jac34 ι x C r * n x D := by
  have hgdet : (g (ι x)).det ≠ 0 :=
    (isLorentzianMatrix_isUnit_det (hs.lorentzian (ι x) hx)).ne_zero
  -- the ambient pairing against the normal, split at the metric
  have hsplit : ∀ u : Fin 4 → ℝ, gip g (ι x) u (n x)
      = ∑ A : Fin 4, u A * (∑ D : Fin 4, g (ι x) A D * n x D) := by
    intro u
    simp only [gip]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => by ring
  -- the difference of the two pairings
  have hdiff : gip g (ι x) (fun A => connDD g ι p q r A x) (n x)
        - gip g (ι x) (fun A => connDD g ι q p r A x) (n x)
      = ∑ A : Fin 4, (connDD g ι p q r A x - connDD g ι q p r A x)
          * (∑ D : Fin 4, g (ι x) A D * n x D) := by
    rw [hsplit (fun A => connDD g ι p q r A x),
      hsplit (fun A => connDD g ι q p r A x), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun A _ => (sub_mul _ _ _).symm
  have hcurv : ∀ A : Fin 4, connDD g ι p q r A x - connDD g ι q p r A x
      = ∑ F : Fin 4, curvW g ι p q x A F * jac34 ι x F r := by
    intro A
    rw [connDD_sub_eq_curvW_apply hs hx hι hgdet p q r A, Matrix.mul_apply]
  -- the commutator pairing expanded into the ambient Riemann tensor
  have hH : gip g (ι x) (fun A => connDD g ι p q r A x) (n x)
        - gip g (ι x) (fun A => connDD g ι q p r A x) (n x)
      = ∑ A : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
          (jac34 ι x B p * jac34 ι x E q * riemann g A F B E (ι x))
            * jac34 ι x F r * (g (ι x) A D * n x D) := by
    rw [hdiff]
    simp only [hcurv]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [curvW_eq_riemann hs hx hι hgdet p q A F]
    simp only [Finset.sum_mul, Finset.mul_sum]
  -- the metric contraction lowers the first index
  have hcollapse : (∑ A : Fin 4, ∑ F : Fin 4, ∑ D : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
        (jac34 ι x B p * jac34 ι x E q * riemann g A F B E (ι x))
          * jac34 ι x F r * (g (ι x) A D * n x D))
      = ∑ D : Fin 4, ∑ F : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
          n x D * (jac34 ι x B p * jac34 ι x E q * riemannLower g D F B E (ι x))
            * jac34 ι x F r := by
    rw [sum5_rotate (f := fun A F D B E =>
      (jac34 ι x B p * jac34 ι x E q * riemann g A F B E (ι x))
        * jac34 ι x F r * (g (ι x) A D * n x D))]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun F _ =>
      Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun E _ => ?_
    have hterm : ∀ A : Fin 4,
        (jac34 ι x B p * jac34 ι x E q * riemann g A F B E (ι x))
          * jac34 ι x F r * (g (ι x) A D * n x D)
        = (jac34 ι x B p * jac34 ι x E q * jac34 ι x F r * n x D)
          * (g (ι x) D A * riemann g A F B E (ι x)) := by
      intro A
      rw [metric_symm hs hx A D]
      ring
    simp only [hterm]
    rw [← Finset.mul_sum]
    show (jac34 ι x B p * jac34 ι x E q * jac34 ι x F r * n x D)
        * riemannLower g D F B E (ι x)
      = n x D * (jac34 ι x B p * jac34 ι x E q * riemannLower g D F B E (ι x))
          * jac34 ι x F r
    ring
  -- the curvature symmetries move the normal from the first index to the last
  have hΓ : ∀ y ∈ U, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y :=
    fun y hy => christoffel_symm_spacetime hs hy
  have hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) (ι x) :=
    fun a b => (hs.smooth a b).contDiffAt (hs.isOpen.mem_nhds hx) |>.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hA1 : ∀ a b c d : Fin 4,
      riemannLower g a b c d (ι x) = - riemannLower g b a c d (ι x) := by
    intro a b c d
    exact eq_neg_of_add_eq_zero_left
      (riemannLower_antisymm_first_c2_at hs.isOpen (x := ι x) hx
        (fun y hy => metric_symm hs hy)
        (fun y hy => isLorentzianMatrix_isUnit_det (hs.lorentzian y hy))
        hgC2 (fun k i j => christoffel_differentiableAt g hgC2 hgdet k i j) a b c d)
  have hpair : ∀ a b c d : Fin 4,
      riemannLower g a b c d (ι x) = riemannLower g c d a b (ι x) :=
    fun a b c d => riemannLower_pair_exchange_at hs.isOpen (x := ι x) hx hΓ hA1 a b c d
  have hsign : ∀ A B C D : Fin 4, riemannLower g A B C D (ι x)
      = - riemannLower g C D B A (ι x) := by
    intro A B C D
    rw [hpair C D B A, hA1 A B C D]
  have hGH : (∑ D : Fin 4, ∑ F : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
        riemannLower g B E F D (ι x) * jac34 ι x B p * jac34 ι x E q
          * jac34 ι x F r * n x D)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A p * jac34 ι x B q
            * jac34 ι x C r * n x D := by
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv perm4AcbdEquiv _ _ (by intro t; rfl)
  have hperm : (∑ D : Fin 4, ∑ F : Fin 4, ∑ B : Fin 4, ∑ E : Fin 4,
        n x D * (jac34 ι x B p * jac34 ι x E q * riemannLower g D F B E (ι x))
          * jac34 ι x F r)
      = - ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A p * jac34 ι x B q
            * jac34 ι x C r * n x D := by
    have hterm : ∀ D F B E : Fin 4,
        n x D * (jac34 ι x B p * jac34 ι x E q * riemannLower g D F B E (ι x))
          * jac34 ι x F r
        = - (riemannLower g B E F D (ι x) * jac34 ι x B p * jac34 ι x E q
            * jac34 ι x F r * n x D) := by
      intro D F B E
      rw [hsign D F B E]
      ring
    calc (∑ D, ∑ F, ∑ B, ∑ E, n x D * (jac34 ι x B p * jac34 ι x E q
            * riemannLower g D F B E (ι x)) * jac34 ι x F r)
        = ∑ D, ∑ F, ∑ B, ∑ E, - (riemannLower g B E F D (ι x) * jac34 ι x B p
            * jac34 ι x E q * jac34 ι x F r * n x D) := by simp only [hterm]
      _ = - ∑ D, ∑ F, ∑ B, ∑ E, (riemannLower g B E F D (ι x) * jac34 ι x B p
            * jac34 ι x E q * jac34 ι x F r * n x D) := by
          simp only [Finset.sum_neg_distrib]
      _ = - ∑ A, ∑ B, ∑ C, ∑ D, riemannLower g A B C D (ι x) * jac34 ι x A p
            * jac34 ι x B q * jac34 ι x C r * n x D := by
          rw [hGH]
  rw [hH, hcollapse, hperm]

/-- The chart Christoffel symbol of a metric field symmetric near the point is symmetric in its two
lower indices there. -/
lemma christoffel3_symm_at {h : Field3} {x : Coords3}
    (hsym : ∀ᶠ z in 𝓝 x, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    christoffel3 h a b c x = christoffel3 h a c b x := by
  simp only [christoffel3]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd3 b (fun z => h z d c) x = pd3 b (fun z => h z c d) x :=
    pd3_congr (a := b) (x := x) (Filter.eventually_of_mem hsym fun z hz => hz d c)
  have h2 : pd3 c (fun z => h z b d) x = pd3 c (fun z => h z d b) x :=
    pd3_congr (a := c) (x := x) (Filter.eventually_of_mem hsym fun z hz => hz b d)
  have h3 : pd3 d (fun z => h z b c) x = pd3 d (fun z => h z c b) x :=
    pd3_congr (a := d) (x := x) (Filter.eventually_of_mem hsym fun z hz => hz b c)
  rw [h1, h2, h3]
  ring

/-- The antisymmetrised covariant derivative of a symmetric field, in the normal form in which the
mixed component of the ambient curvature can be compared with it term by term, from symmetry of the
metric only near the point. -/
lemma covDeriv3_sub_symm_at {h : Field3} {x : Coords3}
    (hsym : ∀ᶠ z in 𝓝 x, ∀ a b : Fin 3, h z a b = h z b a) (k : Field3) (a b c : Fin 3) :
    covDeriv3 h k a b c x - covDeriv3 h k b a c x
      = pd3 a (fun y => k y b c) x - pd3 b (fun y => k y a c) x
        + (∑ d : Fin 3, christoffel3 h d b c x * k x a d)
        - (∑ d : Fin 3, christoffel3 h d a c x * k x b d) := by
  have hswap : (∑ d : Fin 3, christoffel3 h d a b x * k x d c)
      = ∑ d : Fin 3, christoffel3 h d b a x * k x d c := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [christoffel3_symm_at hsym d a b]
  unfold covDeriv3
  rw [hswap]
  ring

/-- **The Codazzi equation**: the ambient Riemann tensor contracted with three frame columns and the
unit normal equals the antisymmetrised covariant derivative of the second fundamental form.

The proof pairs the commutator of the second covariant derivative with the normal.  The curvature
side is `gip_connDD_comm_normal`; the tangent side is the Leibniz rule `gip_connDD_eq` together with
the two pairings `pd3_gip_connD_normal` and `gip_connD_connDN_normal`, which leave exactly the
antisymmetrised derivative of `covDeriv3_sub_symm_at`. -/
theorem codazzi_c3 {U : Set Coords} {g : MetricField} (hs : IsSpacetime U g)
    (ι : Coords3 → Coords) (n : Coords3 → Coords) (x : Coords3) (hx : ι x ∈ U)
    (hι : ContDiffAt ℝ 3 ι x) (hn : DifferentiableAt ℝ n x)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hnorm : ∀ᶠ y in 𝓝 x, ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι y) A B * n y A * jac34 ι y B b = 0)
    (hunit : ∀ᶠ y in 𝓝 x, gip g (ι y) (n y) (n y) = -1) (a b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * n x D)
      = covDeriv3 (inducedMetric g ι) (secondFundForm g ι n) a b c x
        - covDeriv3 (inducedMetric g ι) (secondFundForm g ι n) b a c x := by
  have hι2 : ContDiffAt ℝ 2 ι x := hι.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hsym : ∀ᶠ z in 𝓝 x, ∀ p q : Fin 3,
      inducedMetric g ι z p q = inducedMetric g ι z q p := by
    filter_upwards [hι2.continuousAt.preimage_mem_nhds (hs.isOpen.mem_nhds hx)] with z hz
    exact fun p q => inducedMetric_symm hs ι z hz p q
  have hL : gip g (ι x) (fun A => connDD g ι a b c A x) (n x)
        - gip g (ι x) (fun A => connDD g ι b a c A x) (n x)
      = - ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D :=
    gip_connDD_comm_normal (p := a) (q := b) (r := c) hs hx hι
  have hR : gip g (ι x) (fun A => connDD g ι a b c A x) (n x)
        - gip g (ι x) (fun A => connDD g ι b a c A x) (n x)
      = - (covDeriv3 (inducedMetric g ι) (secondFundForm g ι n) a b c x
          - covDeriv3 (inducedMetric g ι) (secondFundForm g ι n) b a c x) := by
    rw [gip_connDD_normal hs hx hι hn himm hnorm hunit a b c,
      gip_connDD_normal hs hx hι hn himm hnorm hunit b a c,
      covDeriv3_sub_symm_at hsym (secondFundForm g ι n) a b c]
    ring
  exact neg_inj.mp (hL.symm.trans hR)

end

/- inlined from `Gravitation.WeakCosmicCensorship.Hamiltonian` -/
section


open Set StrongCosmicCensorship

/-! ## A. Assembling the Hamiltonian constraint from the Gauss equation

The Gauss equation, contracted twice with the induced inverse metric, reads

`(ambient curvature contracted with the frame) = ³R + (tr k)² - k·k`.

The right-hand side splits into the intrinsic scalar curvature and the quadratic term that
`contraction_quadratic` evaluates.  What is left is the ambient side: in vacuum the doubly
contracted curvature vanishes, which is the hypothesis `hvac` below, and the intrinsic side needs
the double contraction of `riemann3` to be the scalar curvature, which is `hscalar`.  With those
two facts the constraint is pure algebra. -/

/-- Contracting the Gauss equation twice with the inverse induced metric gives the Hamiltonian
constraint, once the intrinsic term is recognised as the scalar curvature and the normal
contraction of the Einstein tensor is known to vanish. -/
lemma hamiltonian_of_gauss (g : MetricField) (ι _n : Coords3 → Coords) (x : Coords3)
    (h k : Field3)
    (hGauss : ∀ a b c d : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * jac34 ι x D d)
        = (∑ e : Fin 3, h x a e * riemann3 h e b c d x)
          + (k x a c * k x b d - k x a d * k x b c))
    (hvac : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d *
          (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
              * jac34 ι x C c * jac34 ι x D d)) = 0)
    (hscalar : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d * (∑ e : Fin 3, h x a e * riemann3 h e b c d x)) = scalarCurvature3 h x)
    (hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a)
    (hk : ∀ a b : Fin 3, k x a b = k x b a) :
    scalarCurvature3 h x + (tr3 h k x) ^ 2 - kNormSq3 h k x = 0 := by
  have key : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x a c * ginv3 h x b d *
        ((∑ e : Fin 3, h x a e * riemann3 h e b c d x)
          + (k x a c * k x b d - k x a d * k x b c))) = 0 := by
    rw [← hvac]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hGauss a b c d]
  simp only [mul_add, Finset.sum_add_distrib] at key
  rw [hscalar, contraction_quadratic h k x hg hk] at key
  linarith

end

/- inlined from `Gravitation.WeakCosmicCensorship.Divergence` -/
section


open Set StrongCosmicCensorship

variable {h : Field3} {k : Field3} {x : Coords3}

/-- The covariant derivative of a symmetric field is symmetric in the two differentiated slots. -/
lemma covDeriv3_symm (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (a b c : Fin 3) :
    covDeriv3 h k a b c x = covDeriv3 h k a c b x := by
  have h1 : pd3 a (fun y => k y b c) x = pd3 a (fun y => k y c b) x := by
    congr 1
    funext y
    exact hk y b c
  have e1 : (∑ d : Fin 3, christoffel3 h d a b x * k x d c)
      = ∑ d : Fin 3, christoffel3 h d a b x * k x c d :=
    Finset.sum_congr rfl fun d _ => by rw [hk x d c]
  have e2 : (∑ d : Fin 3, christoffel3 h d a c x * k x b d)
      = ∑ d : Fin 3, christoffel3 h d a c x * k x d b :=
    Finset.sum_congr rfl fun d _ => by rw [hk x b d]
  simp only [covDeriv3, h1, e1, e2]
  ring

/-- Swapping the two summation variables of a double sum over `Fin 3`. -/
lemma sum_swap_prod (f : Fin 3 → Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ c : Fin 3, f a c) = ∑ a : Fin 3, ∑ c : Fin 3, f c a := by
  rw [Finset.sum_comm]

/-- The divergence of `k` written with the derivative index contracted equals the divergence
written with the derivative in the second slot, when `k` and the induced inverse metric are
symmetric.  This is the `hdiv` hypothesis of the momentum assembly. -/
lemma div_rewrite (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a) (b : Fin 3) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
  calc (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x c a * covDeriv3 h k c b a x :=
        sum_swap_prod (fun a c => ginv3 h x a c * covDeriv3 h k a b c x)
    _ = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hg a c, covDeriv3_symm hk c b a]

end

/- inlined from `Gravitation.WeakCosmicCensorship.Momentum` -/
section


open Set StrongCosmicCensorship

/-! ## A. Assembling the momentum constraint from the Codazzi equation

The Codazzi equation, contracted once with the induced inverse metric, reads

`(ambient curvature with one normal index) = D k - D k`,

and in vacuum the contracted curvature side vanishes.  What remains is a rewriting of the two
contraction terms: the first is the divergence `D_a k^a_b` written with the derivative index
contracted, and the second is the derivative of the trace.  Both are taken as hypotheses here. -/

/-- The mixed component of the ambient curvature that the Codazzi equation constrains, with the
normal in the last slot, rewritten so that the normal occupies the second slot instead.  By pair
exchange the two derivative slots then both carry frame indices, so no derivative of a Christoffel
symbol in the normal direction survives --- which is what makes the expansion of this side reduce to
slice data. -/
lemma codazzi_lhs_pair_exchange (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, ∀ x : Coords,
      riemannLower g a b c d x = - riemannLower g b a c d x)
    (ι n : Coords3 → Coords) (x : Coords3) (a b c : Fin 3) :
    (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
      riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
        * jac34 ι x C c * n x D)
      = ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g C D A B (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D := by
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [riemannLower_pair_exchange g hΓ hA1 A B C D (ι x)]

/-- The antisymmetrised covariant derivative of a symmetric field, in the normal form in which the
mixed component of the ambient curvature can be compared with it term by term: the two Christoffel
terms with the derivative index in the lower pair cancel against each other, leaving the difference
of the two derivatives plus the two Christoffel terms in which the free indices sit on the field. -/
lemma covDeriv3_sub_symm {h : Field3} (hsym : IsSymmetric3 h) (k : Field3) (a b c : Fin 3)
    (x : Coords3) :
    covDeriv3 h k a b c x - covDeriv3 h k b a c x
      = pd3 a (fun y => k y b c) x - pd3 b (fun y => k y a c) x
        + (∑ d : Fin 3, christoffel3 h d b c x * k x a d)
        - (∑ d : Fin 3, christoffel3 h d a c x * k x b d) := by
  have hswap : (∑ d : Fin 3, christoffel3 h d a b x * k x d c)
      = ∑ d : Fin 3, christoffel3 h d b a x * k x d c := by
    exact Finset.sum_congr rfl fun d _ => by rw [christoffel3_symm hsym d a b]
  unfold covDeriv3
  rw [hswap]
  ring

/-- Contracting the Codazzi equation with the inverse induced metric gives the momentum
constraint of the slice. -/
lemma momentum_of_codazzi (g : MetricField) (ι n : Coords3 → Coords) (x : Coords3)
    (h k : Field3) (b : Fin 3)
    (hCodazzi : ∀ a c : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * n x D)
        = covDeriv3 h k a b c x - covDeriv3 h k b a c x)
    (hvac : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D)) = 0)
    (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a)
    (htrace : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x)
        = pd3 b (fun y => tr3 h k y) x) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x)
      - pd3 b (fun y => tr3 h k y) x = 0 := by
  have key : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
      (covDeriv3 h k a b c x - covDeriv3 h k b a c x)) = 0 := by
    rw [← hvac]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hCodazzi a c]
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  rw [div_rewrite hg hk b, htrace] at key
  linarith

end

/- inlined from `Gravitation.WeakCosmicCensorship.ScalarContraction` -/
section


open Set

/-! ## A. The double contraction of the intrinsic curvature -/

/-- The double contraction of the lowered three-dimensional Riemann tensor with the inverse metric is
the scalar curvature. -/
theorem scalar_contraction_lowered3 (h : Field3) (x : Coords3)
    (hdet : IsUnit (h x).det) (hsym : ∀ a b : Fin 3, h x a b = h x b a) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d * (∑ e : Fin 3, h x a e * riemann3 h e b c d x))
      = scalarCurvature3 h x := by
  have hbase : ∀ d c : Fin 3, (∑ e : Fin 3, ginv3 h x d e * h x e c) = if d = c then 1 else 0 := by
    intro d c
    have h' := Matrix.nonsing_inv_mul (h x) hdet
    have hdc := congrFun (congrFun h' d) c
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc
  have hsym' : ∀ d e : Fin 3, ginv3 h x d e = ginv3 h x e d := by
    intro d e
    have hT : Matrix.transpose (h x) = h x := by
      ext u v
      exact hsym v u
    calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
      _ = (Matrix.transpose (h x))⁻¹ d e := by rw [hT]
      _ = Matrix.transpose ((h x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
      _ = ((h x)⁻¹) e d := rfl
      _ = ginv3 h x e d := rfl
  have hdelta : ∀ c e : Fin 3, (∑ a : Fin 3, ginv3 h x a c * h x a e) = if c = e then 1 else 0 := by
    intro c e
    rw [← hbase c e]
    exact Finset.sum_congr rfl fun a _ => by rw [hsym' a c]
  simp only [scalarCurvature3, ricci3, Finset.mul_sum]
  have step1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
      (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x))
      = ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ a : Fin 3,
      (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
  rw [step1]
  have step2 : (∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ a : Fin 3,
      (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x))
      = ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
      (if c = e then 1 else 0) * (ginv3 h x b d * riemann3 h e b c d x) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    calc ∑ a : Fin 3, (ginv3 h x a c * ginv3 h x b d) * (h x a e * riemann3 h e b c d x)
        = ∑ a : Fin 3, (ginv3 h x a c * h x a e) * (ginv3 h x b d * riemann3 h e b c d x) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = (∑ a : Fin 3, ginv3 h x a c * h x a e) * (ginv3 h x b d * riemann3 h e b c d x) :=
          (Finset.sum_mul ..).symm
      _ = (if c = e then 1 else 0) * (ginv3 h x b d * riemann3 h e b c d x) := by
          rw [hdelta c e]
  rw [step2]
  have step3 : (∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3,
      (if c = e then 1 else 0) * (ginv3 h x b d * riemann3 h e b c d x))
      = ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ginv3 h x b d * riemann3 h c b c d x := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    have h1 : ∀ e : Fin 3, (if c = e then (1 : ℝ) else 0) *
        (ginv3 h x b d * riemann3 h e b c d x)
        = if e = c then ginv3 h x b d * riemann3 h e b c d x else 0 := by
      intro e
      by_cases hce : c = e
      · subst hce
        simp
      · have hce' : ¬ e = c := fun hh => hce hh.symm
        simp [hce, hce']
    simp only [h1]
    rw [Finset.sum_ite_eq']
    simp
  rw [step3]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

end

/- inlined from `Gravitation.WeakCosmicCensorship.SmoothDevelopment` -/
section


open scoped Matrix
open Set StrongCosmicCensorship


/-!
# A development with a smooth unit normal

`Development` in `Definitions.Def_wcc_spacetime` carries the unit normal only as an
existential `∃ n, …` inside its `induced` field: at each point `x` the normal satisfies
`g(n x, n x) = -1` and is orthogonal to the slice, and the second fundamental form is
`k = secondFundForm g ι n`. That pins the normal pointwise only, and `n` and `-n` both
satisfy the two conditions, so `k` is determined only up to a pointwise sign. The
momentum constraint differentiates `k`, so it cannot follow from `Development`.

`SmoothDevelopment` fixes the choice: the normal is a field of the structure, with its own
smoothness, so the second fundamental form it defines has the derivatives the constraint
equations need, and the same configuration determines `h`, `k` and `n` once and for all.
-/

end

/- inlined from `Gravitation.WeakCosmicCensorship.Constraints` -/
section


open Set Filter StrongCosmicCensorship

/-! ## A. The two constraints of a smooth development -/

/-- A smooth vacuum development satisfies the Hamiltonian and the momentum constraint. -/
theorem gauss_codazzi_constraints_smooth (h k : Field3) (dev : SmoothDevelopment h k) :
    HamiltonianConstraint h k ∧ MomentumConstraint h k := by
  have hfun : h = inducedMetric dev.g dev.ι :=
    funext fun x => funext fun a => funext fun b => dev.h_eq x a b
  have kfun : k = secondFundForm dev.g dev.ι dev.n :=
    funext fun x => funext fun a => funext fun b => dev.k_eq x a b
  have hsym : ∀ (x : Coords3) (a b : Fin 3), h x a b = h x b a := by
    intro x a b
    rw [hfun]
    exact inducedMetric_symm dev.spacetime dev.ι x (dev.ι_maps x) a b
  have hdet : ∀ x : Coords3, IsUnit (h x).det := by
    intro x
    rw [hfun]
    exact inducedMetric_isUnit_det_slice dev.spacetime dev.ι dev.n x (dev.ι_maps x)
      (dev.ι_immersion x) (dev.n_orth x) (dev.n_unit x)
  have hι3 : ∀ x : Coords3, ContDiffAt ℝ 3 dev.ι x := fun x =>
    (dev.ι_smooth.contDiffAt).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)
  have hk_symm : ∀ (x : Coords3) (a b : Fin 3), k x a b = k x b a := by
    intro x a b
    rw [kfun]
    exact secondFundForm_symm dev.spacetime dev.ι dev.n x (dev.ι_maps x)
      ((hι3 x).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | norm_num)) a b
  have hn : ∀ x : Coords3, DifferentiableAt ℝ dev.n x := fun x =>
    (dev.n_smooth.differentiable (by simp)).differentiableAt
  constructor
  · intro x
    have hx : dev.ι x ∈ dev.U := dev.ι_maps x
    have himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 dev.ι x) v ≠ 0 := dev.ι_immersion x
    have hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
        dev.g (dev.ι x) A B * dev.n x A * jac34 dev.ι x B b = 0 := dev.n_orth x
    have hunit : gip dev.g (dev.ι x) (dev.n x) (dev.n x) = -1 := dev.n_unit x
    have hdetx := hdet x
    have hsymx : ∀ a b : Fin 3, h x a b = h x b a := fun a b => hsym x a b
    have hGauss : ∀ a b c d : Fin 3,
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower dev.g A B C D (dev.ι x) * jac34 dev.ι x A a * jac34 dev.ι x B b
            * jac34 dev.ι x C c * jac34 dev.ι x D d)
          = (∑ e : Fin 3, h x a e * riemann3 h e b c d x)
            + (k x a c * k x b d - k x a d * k x b c) := by
      intro a b c d
      have hG := gauss_curvature_lowered_c3 dev.spacetime dev.ι dev.n x hx (hι3 x) himm hnorm hunit a b c d
      rw [← hfun, ← kfun] at hG
      rw [hG]
      ring
    have hvac : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ginv3 h x a c * ginv3 h x b d *
          (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
            riemannLower dev.g A B C D (dev.ι x) * jac34 dev.ι x A a * jac34 dev.ι x B b
              * jac34 dev.ι x C c * jac34 dev.ι x D d)) = 0 := by
      have hv := vacuum_hamiltonian_contraction dev.spacetime dev.vacuum dev.ι dev.n x hx himm hnorm hunit
      rw [← hfun] at hv
      exact hv
    have hscalar := scalar_contraction_lowered3 h x hdetx hsymx
    have hg : ∀ a b : Fin 3, ginv3 h x a b = ginv3 h x b a :=
      fun a b => ginv3_symm hdetx hsymx a b
    have hk : ∀ a b : Fin 3, k x a b = k x b a := fun a b => hk_symm x a b
    exact hamiltonian_of_gauss dev.g dev.ι dev.n x h k hGauss hvac hscalar hg hk
  · intro x b
    have hx : dev.ι x ∈ dev.U := dev.ι_maps x
    have himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 dev.ι x) v ≠ 0 := dev.ι_immersion x
    have hdetx := hdet x
    have hsymx : ∀ a b : Fin 3, h x a b = h x b a := fun a b => hsym x a b
    have hnorm : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
        dev.g (dev.ι x) A B * dev.n x A * jac34 dev.ι x B b = 0 := dev.n_orth x
    have hunit : gip dev.g (dev.ι x) (dev.n x) (dev.n x) = -1 := dev.n_unit x
    have hnorm_ev : ∀ᶠ y in nhds x, ∀ e : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
        dev.g (dev.ι y) A B * dev.n y A * jac34 dev.ι y B e = 0 :=
      Filter.Eventually.of_forall dev.n_orth
    have hunit_ev : ∀ᶠ y in nhds x, gip dev.g (dev.ι y) (dev.n y) (dev.n y) = -1 :=
      Filter.Eventually.of_forall dev.n_unit
    have hCodazzi : ∀ a c : Fin 3,
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower dev.g A B C D (dev.ι x) * jac34 dev.ι x A a * jac34 dev.ι x B b
            * jac34 dev.ι x C c * dev.n x D)
          = covDeriv3 h k a b c x - covDeriv3 h k b a c x := by
      intro a c
      have hC := codazzi_c3 dev.spacetime dev.ι dev.n x hx (hι3 x) (hn x) himm hnorm_ev hunit_ev a b c
      rw [← hfun, ← kfun] at hC
      exact hC
    have hvac : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower dev.g A B C D (dev.ι x) * jac34 dev.ι x A a * jac34 dev.ι x B b
            * jac34 dev.ι x C c * dev.n x D)) = 0 := by
      have hv := vacuum_momentum_contraction dev.spacetime dev.vacuum dev.ι dev.n x hx b himm hnorm hunit
      rw [← hfun] at hv
      exact hv
    have hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a :=
      fun a c => ginv3_symm hdetx hsymx a c
    have hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a := fun z a b => hk_symm z a b
    have hhh : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => h y a c) x := by
      intro a c
      have hd := (inducedMetric_contDiffAt dev.spacetime hx (hι3 x) a c).differentiableAt (by norm_num)
      simpa only [hfun] using hd
    have hkk : ∀ a c : Fin 3, DifferentiableAt ℝ (fun y => k y a c) x := by
      intro a c
      have hnB : ∀ B : Fin 4, DifferentiableAt ℝ (fun y => dev.n y B) x :=
        differentiableAt_pi.mp (hn x)
      have hd := secondFundForm_differentiableAt dev.spacetime hx (hι3 x)
        hnB (isLorentzianMatrix_isUnit_det
          (dev.spacetime.lorentzian (dev.ι x) hx)).ne_zero a c
      simpa only [kfun] using hd
    have htrace : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x)
        = pd3 b (fun y => tr3 h k y) x :=
      (trace_derivative3 h k x hhh hkk hdetx.ne_zero (fun z a c => hsym z a c) b).symm
    exact momentum_of_codazzi dev.g dev.ι dev.n x h k b hCodazzi hvac hg hk htrace

end

end WeakCosmicCensorship

namespace WeakCosmicCensorship

/-- A smooth vacuum development satisfies the Hamiltonian and the momentum constraint. -/
theorem _root_.solution (h k : Field3) (D : SmoothDevelopment h k) :
    HamiltonianConstraint h k ∧ MomentumConstraint h k :=
  gauss_codazzi_constraints_smooth h k D

end WeakCosmicCensorship
