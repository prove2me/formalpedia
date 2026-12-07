-- Prove2me | solution 1 for WeakCosmicCensorship.pd_pd_g_expansion
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T09:49:44.642357+00:00
-- url     : https://prove2.me/submissions/3f253d86-486e-4b9c-9e26-6d3c107f9831

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship
open Filter Topology
open scoped Matrix

namespace WeakCosmicCensorship

/-! ## A. The chart partial derivative -/

lemma pd_const (a : Fin 4) (c : ℝ) (x : Coords) : pd a (fun _ => c) x = 0 := by
  simp [pd]

lemma pd_congr (a : Fin 4) {f h : Coords → ℝ} (x : Coords) (hfh : ∀ y, f y = h y) :
    pd a f x = pd a h x := by
  rw [pd, pd, funext hfh]

lemma pd_congr_nhds (a : Fin 4) {f h : Coords → ℝ} (x : Coords)
    (hfh : f =ᶠ[𝓝 x] h) : pd a f x = pd a h x := by
  simp only [pd]
  rw [hfh.fderiv_eq]

lemma pd_add (a : Fin 4) {f h : Coords → ℝ} (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pd a (fun y => f y + h y) x = pd a f x + pd a h x := by
  have heq : (fun y => f y + h y) = (f + h) := by funext y; rfl
  simp only [pd]
  rw [heq, fderiv_add hf hh]
  simp

lemma pd_sub (a : Fin 4) {f h : Coords → ℝ} (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pd a (fun y => f y - h y) x = pd a f x - pd a h x := by
  have heq : (fun y => f y - h y) = (f - h) := by funext y; rfl
  simp only [pd]
  rw [heq, fderiv_sub hf hh]
  simp

lemma pd_mul (a : Fin 4) {f h : Coords → ℝ} (x : Coords)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pd a (fun y => f y * h y) x = pd a f x * h x + f x * pd a h x := by
  have heq : (fun y => f y * h y) = (f * h) := by funext y; rfl
  simp only [pd]
  rw [heq, fderiv_mul hf hh]
  simp [smul_eq_mul]
  ring

lemma pd_sum {ι : Type*} [Fintype ι] (a : Fin 4) (F : ι → Coords → ℝ) (x : Coords)
    (hF : ∀ i, DifferentiableAt ℝ (F i) x) :
    pd a (fun y => ∑ i, F i y) x = ∑ i, pd a (F i) x := by
  have h := HasFDerivAt.sum (u := Finset.univ) fun i _ => (hF i).hasFDerivAt
  have heq : (fun y => ∑ i, F i y) = (∑ i, F i) := by funext y; simp
  simp only [pd]
  rw [heq, h.fderiv]
  simp

/-- Mixed chart partial derivatives of a `C^2` scalar field commute. -/
lemma pd_pd_comm (a b : Fin 4) {f : Coords → ℝ} {x : Coords} (hf : ContDiffAt ℝ 2 f x) :
    pd a (pd b f) x = pd b (pd a f) x := by
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (dir b))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir b)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir b) x)
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (dir a))
      ((fderiv ℝ f x).comp 0 + (fderiv ℝ (fderiv ℝ f) x).flip (dir a)) x :=
    hfd.clm_apply (hasFDerivAt_const (dir a) x)
  have hb : pd b f = fun y => fderiv ℝ f y (dir b) := rfl
  have ha : pd a f = fun y => fderiv ℝ f y (dir a) := rfl
  simp only [pd]
  rw [hb, ha, h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (dir a) (dir b)

/-! ## B. The inverse relation implies invertibility -/

lemma isUnit_det_of_inv (g : MetricField)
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

/-! ## C. Metric compatibility in the chart -/

lemma ginv_symm_of (g : MetricField) (x : Coords) (_hdet : IsUnit (g x).det)
    (hsymm : ∀ u v : Fin 4, g x u v = g x v u) (d e : Fin 4) :
    ginv g x d e = ginv g x e d := by
  have hT : Matrix.transpose (g x) = g x := by
    ext u v
    exact hsymm v u
  calc ginv g x d e = ((g x)⁻¹) d e := rfl
    _ = (Matrix.transpose (g x))⁻¹ d e := by rw [hT]
    _ = Matrix.transpose ((g x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
    _ = ((g x)⁻¹) e d := rfl
    _ = ginv g x e d := rfl

lemma sum_ginv_mul_metric_of (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x d e * g x e c = if d = c then 1 else 0 := by
  have h' := Matrix.nonsing_inv_mul (g x) hdet
  have hdc := congrFun (congrFun h' d) c
  simpa [ginv, Matrix.mul_apply, Matrix.one_apply] using hdc

lemma sum_ginv_mul_metric'_of (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsymm : ∀ u v : Fin 4, g x u v = g x v u) (d c : Fin 4) :
    ∑ e : Fin 4, ginv g x e d * g x e c = if d = c then 1 else 0 := by
  rw [← sum_ginv_mul_metric_of g x hdet d c]
  exact Finset.sum_congr rfl fun e _ => by rw [ginv_symm_of g x hdet hsymm e d]

/-- The metric-dual of the four-dimensional Christoffel symbol is the symbol of the first kind. -/
theorem sum_christoffel_mul_metric (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c : Fin 4) :
    ∑ e : Fin 4, christoffel g e a b x * g x e c
      = (1 / 2 : ℝ) * (pd a (fun z => g z c b) x + pd b (fun z => g z a c) x
          - pd c (fun z => g z a b) x) := by
  have hsymm : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  have hsum : ∀ d : Fin 4, (∑ e : Fin 4, ginv g x e d * g x e c)
      = if d = c then 1 else 0 := fun d => sum_ginv_mul_metric'_of g x hdet hsymm d c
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

/-- Metric compatibility of the four-dimensional chart connection: the derivative of a component
of `g` is the Christoffel symbol contracted with `g`. -/
theorem pd_metric_eq_christoffel (g : MetricField) (x : Coords) (hdet : IsUnit (g x).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (a b c : Fin 4) :
    pd a (fun z => g z b c) x
      = ∑ e : Fin 4, christoffel g e a b x * g x e c
        + ∑ e : Fin 4, christoffel g e a c x * g x b e := by
  have hsymm : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  have hbc : pd a (fun z => g z c b) x = pd a (fun z => g z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 4, christoffel g e a c x * g x b e
      = ∑ e : Fin 4, christoffel g e a c x * g x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [sum_christoffel_mul_metric g x hdet hsym a b c, h2,
    sum_christoffel_mul_metric g x hdet hsym a c b, hbc]
  ring

lemma pd_metric_eq_christoffel_nhds (g : MetricField) (x : Coords)
    (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a) (q α σ : Fin 4) :
    (fun y => pd q (fun z => g z α σ) y) =ᶠ[𝓝 x]
      fun y => (∑ β, christoffel g β q α y * g y β σ) + ∑ β, christoffel g β q σ y * g y α β :=
  Eventually.of_forall fun y => pd_metric_eq_christoffel g y (hdet y) hsym q α σ

/-! ## D. The second derivative of the metric -/

lemma pd_pd_g_expansion_aux (g : MetricField) (x : Coords) (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (α σ p q : Fin 4) :
    pd p (pd q (fun z => g z α σ)) x =
      (∑ β, pd p (christoffel g β q α) x * g x β σ)
        + (∑ β, pd p (christoffel g β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p β x * g x γ σ)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p σ x * g x β γ)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p α x * g x γ β)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p β x * g x α γ) := by
  have hgD : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y => g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt (by norm_num)
  rw [pd_congr_nhds p x (pd_metric_eq_christoffel_nhds g x hdet hsym q α σ)]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q α y * g y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, christoffel g β q σ y * g y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [pd_add p x h1 h2,
    pd_sum p (fun β y => christoffel g β q α y * g y β σ) x
      (fun β => (hΓD β q α).fun_mul (hgD β σ)),
    pd_sum p (fun β y => christoffel g β q σ y * g y α β) x
      (fun β => (hΓD β q σ).fun_mul (hgD α β))]
  have hβ : ∀ β : Fin 4, pd p (fun y => g y β σ) x =
      (∑ γ, christoffel g γ p β x * g x γ σ) + ∑ γ, christoffel g γ p σ x * g x β γ :=
    fun β => pd_metric_eq_christoffel g x (hdet x) hsym p β σ
  have hm1 : ∀ β : Fin 4, pd p (fun y => christoffel g β q α y * g y β σ) x =
      pd p (christoffel g β q α) x * g x β σ +
        christoffel g β q α x * ((∑ γ, christoffel g γ p β x * g x γ σ) +
          ∑ γ, christoffel g γ p σ x * g x β γ) := by
    intro β
    rw [pd_mul p x (hΓD β q α) (hgD β σ), hβ β]
  have hβ' : ∀ β : Fin 4, pd p (fun y => g y α β) x =
      (∑ γ, christoffel g γ p α x * g x γ β) + ∑ γ, christoffel g γ p β x * g x α γ :=
    fun β => pd_metric_eq_christoffel g x (hdet x) hsym p α β
  have hm2 : ∀ β : Fin 4, pd p (fun y => christoffel g β q σ y * g y α β) x =
      pd p (christoffel g β q σ) x * g x α β +
        christoffel g β q σ x * ((∑ γ, christoffel g γ p α x * g x γ β) +
          ∑ γ, christoffel g γ p β x * g x α γ) := by
    intro β
    rw [pd_mul p x (hΓD β q σ) (hgD α β), hβ' β]
  simp only [hm1, hm2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-! ## E. First-pair antisymmetry -/

/-- The lowered Riemann tensor is antisymmetric in its first pair, for a metric that is symmetric
as a function of the point, twice differentiable there, with the inverse metric inverting it
everywhere and Christoffel symbols differentiable at the point. -/
theorem riemannLower_antisymm_first_c2 (g : MetricField) (x : Coords)
    (hsym : ∀ y : Coords, ∀ a b : Fin 4, g y a b = g y b a)
    (hinv : ∀ y : Coords, ∀ m j : Fin 4,
      ∑ a : Fin 4, ginv g y a m * g y a j = if m = j then 1 else 0)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hΓD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x)
    (a b c d : Fin 4) :
    riemannLower g a b c d x + riemannLower g b a c d x = 0 := by
  have hdet : ∀ y : Coords, IsUnit (g y).det := fun y => isUnit_det_of_inv g hinv y
  have hcomm : pd c (pd d (fun z => g z a b)) x - pd d (pd c (fun z => g z a b)) x = 0 := by
    rw [pd_pd_comm c d (hgC2 a b)]
    ring
  have hg0 : ∀ u v : Fin 4, g x u v = g x v u := fun u v => hsym x u v
  have hcross1 :
      (∑ β, ∑ γ, christoffel g β d a x * christoffel g γ c b x * g x β γ) =
      (∑ β, ∑ γ, christoffel g β c b x * christoffel g γ d a x * g x γ β) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro γ _
    rw [hg0 γ β]
    ring
  have hcross2 :
      (∑ β, ∑ γ, christoffel g β d b x * christoffel g γ c a x * g x γ β) =
      (∑ β, ∑ γ, christoffel g β c a x * christoffel g γ d b x * g x β γ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    apply Finset.sum_congr rfl
    intro γ _
    ring
  have hswap1 :
      (∑ β, ∑ γ, christoffel g β d a x * christoffel g γ c β x * g x γ b) =
      (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [hg0 b β]
    ring
  have hswap2 :
      (∑ β, ∑ γ, christoffel g β c a x * christoffel g γ d β x * g x γ b) =
      (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [hg0 b β]
    ring
  have hswap3 :
      (∑ β, ∑ γ, christoffel g β d b x * christoffel g γ c β x * g x a γ) =
      (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  have hswap4 :
      (∑ β, ∑ γ, christoffel g β c b x * christoffel g γ d β x * g x a γ) =
      (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  rw [pd_pd_g_expansion_aux g x hdet hsym hgC2 hΓD a b c d,
    pd_pd_g_expansion_aux g x hdet hsym hgC2 hΓD a b d c,
    hcross1, hcross2, hswap1, hswap2, hswap3, hswap4] at hcomm
  have htarget :
      riemannLower g a b c d x + riemannLower g b a c d x =
      (∑ β, pd c (christoffel g β d a) x * g x β b)
        + (∑ β, pd c (christoffel g β d b) x * g x a β)
        + (∑ β, g x b β * ∑ γ, christoffel g β c γ x * christoffel g γ d a x)
        + (∑ β, g x a β * ∑ γ, christoffel g β c γ x * christoffel g γ d b x)
        - (∑ β, pd d (christoffel g β c a) x * g x β b)
        - (∑ β, pd d (christoffel g β c b) x * g x a β)
        - (∑ β, g x b β * ∑ γ, christoffel g β d γ x * christoffel g γ c a x)
        - (∑ β, g x a β * ∑ γ, christoffel g β d γ x * christoffel g γ c b x) := by
    simp only [riemannLower, riemann, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have hs1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x b β * f β) = ∑ β, f β * g x β b := by
      intro f
      apply Finset.sum_congr rfl
      intro β _
      rw [hg0 b β]
      ring
    have ha1 : ∀ (f : Fin 4 → ℝ), (∑ β, g x a β * f β) = ∑ β, f β * g x a β := by
      intro f
      apply Finset.sum_congr rfl
      intro β _
      ring
    simp_rw [hs1, ha1, ← Finset.mul_sum]
    ring
  rw [htarget]
  linarith

end WeakCosmicCensorship

open Set StrongCosmicCensorship

/-- The second chart derivative of the metric, in component form. -/
theorem solution (g : MetricField) (x : Coords) (hdet : ∀ y : Coords, IsUnit (g y).det)
    (hsym : ∀ z : Coords, ∀ a b : Fin 4, g z a b = g z b a)
    (hgC2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hGamD : ∀ k i j : Fin 4, DifferentiableAt ℝ (christoffel g k i j) x) (α σ p q : Fin 4) :
    pd p (fun y => pd q (fun z => g z α σ) y) x =
      (∑ β, pd p (christoffel g β q α) x * g x β σ)
        + (∑ β, pd p (christoffel g β q σ) x * g x α β)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p β x * g x γ σ)
        + (∑ β, ∑ γ, christoffel g β q α x * christoffel g γ p σ x * g x β γ)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p α x * g x γ β)
        + (∑ β, ∑ γ, christoffel g β q σ x * christoffel g γ p β x * g x α γ) :=
  WeakCosmicCensorship.pd_pd_g_expansion_aux g x hdet hsym hgC2 hGamD α σ p q
