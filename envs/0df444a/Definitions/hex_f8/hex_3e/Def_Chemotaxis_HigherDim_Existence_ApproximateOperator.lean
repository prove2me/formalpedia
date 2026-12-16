-- Prove2me | Definitions.hex_f8.hex_3e.Def_Chemotaxis_HigherDim_Existence_ApproximateOperator
-- name    : Chemotaxis_HigherDim_Existence_ApproximateOperator
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:36:17.820575+00:00
-- url     : https://prove2.me/theorems/f83ee260-d4b9-57b7-9788-dc11395cb488
-- title:
--   Derivative bounds, Hölder initial estimates and cancelled bounds for the patched Gaussian approximate heat operator and its coordinate residual
-- statement:
--   Throughout, $\Omega\subset\mathbb R^n$ is a smooth bounded domain with defining function $\varphi$, and wherever a statement carries the hypothesis $n>0$ it is assumed. For a bounded function $f$ on $\overline\Omega$ write $\|f\|_\infty=\sup_{\overline\Omega}|f|$ (the supremum norm, with the value $0$ adjoined). For $\eta\in(0,1]$ a Hölder quotient is $|f(x)-f(y)|/|x-y|^\eta$ over $x\ne y$ in $\overline\Omega$, the Hölder seminorm is its supremum when that supremum is finite, and $\|f\|_{\eta}$ is $\|f\|_\infty$ plus the Hölder seminorm. The setting is the following finite normal atlas, which is recalled and not defined here. There are charts $\Phi_i$ with inverses $\Psi_i$ defined on the open coordinate box $\{|z_j|<r_i\ \forall j\}$, smooth cutoffs $\chi_i$ forming a square partition on $\overline\Omega$ (so $|\chi_i|\le 1$ there) whose supports lie in the $\Psi_i$-image of the closed box $\{|z_j|\le s_i\ \forall j\}$ with $s_i<r_i$, and extended principal coefficients $a_i$. Each $a_i$ is a smooth, symmetric, matrix-valued function on $\mathbb R^n$ with $\lambda_i I\le a_i\le\Lambda_i I$ for constants $0<\lambda_i\le\Lambda_i$, agreeing on the working box with the principal matrix $A_i(z)_{jl}=\sum_\ell (D\Phi_i(\Psi_i z)e_\ell)_j(D\Phi_i(\Psi_i z)e_\ell)_l$ of the Laplacian in chart coordinates. The first-order coefficient is $B_i(z)_j=\sum_\ell (D^2\Phi_i(\Psi_i z)(e_\ell,e_\ell))_j$. The model domain $\mathcal D_i$ is $\mathbb R^n$ for an interior chart and the closed half-space $\{\eta_{k}\ge0\}$ for a boundary chart. The source-frozen kernel is $K_i(t,\xi,\eta)=g_{a_i(\eta)}(t,\xi-\eta)$ for an interior chart, with an additional term $g_{a_i(\eta)}(t,\xi-\eta^{*})$ for a boundary chart, where $\eta^{*}$ is $\eta$ with its $k$-th coordinate negated and $g_M(t,z)=(4\pi t)^{-n/2}(\det M)^{-1/2}\exp(-\langle M^{-1}z,z\rangle/(4t))$. The coordinate input is $w_i(\eta)=\chi_i(\Psi_i\eta)f(\Psi_i\eta)$ for $\eta$ in the open box and $0$ otherwise. The local operator is $(S_i(t)f)(\xi)=\int_{\mathcal D_i}K_i(t,\xi,\eta)w_i(\eta)\,d\eta$, and the patched approximate heat operator is
--   $$
--   (P(t)f)(x)=\sum_i \chi_i(x)\,(S_i(t)f)(\Phi_i(x)).
--   $$
--   The Gaussian envelope used for all kernel bounds is $E_d(t,z)=t^{-n/2}\exp(-d|z|^2/t)$ for $d>0$ and $t>0$. The working region of chart $i$ is $W_i=\{|z_j|\le s_i\ \forall j\}\cap\mathcal D_i$, which is compact.
--
--   This bundle defines one object, the scalar residual kernel of a chart. For a chart with its extended coefficients, a time $t$, an evaluation coordinate $z$ and a source coordinate $y$,
--   $$
--   R_i(t,z,y)=\sum_{j,l}\bigl(a_i(y)_{jl}-A_i(z)_{jl}\bigr)\,\partial_{j}\partial_{l}\bigl[K_i(t,\cdot,y)\bigr](z)-\sum_j B_i(z)_j\,\partial_j\bigl[K_i(t,\cdot,y)\bigr](z).
--   $$
--   It is the amount by which the source-frozen kernel fails to solve the heat equation of the chart-coordinate Laplacian $\sum A_i\partial_j\partial_l+\sum B_i\partial_j$.
--
--   The remaining statements are auxiliary facts about the operator above, grouped by theme. The first group concerns derivative norms and kernel envelopes. Norms of derivatives are operator norms. For a scalar function the norm of its second (respectively third) iterated derivative at a point equals the norm of the derivative of its derivative (respectively of the derivative of the derivative of its derivative), and for a smooth joint kernel $F$ on the positive-time locus the norms of $F$ and of its first three spatial partials at $((t,x),y)$ equal the norms of the derivatives of orders $0,1,2,3$ of $z\mapsto F((t,z),y)$ at $x$. For fixed $0<\lambda\le\Lambda$, a direction $k$ and a chart type, there are constants $C,d>0$ such that for every symmetric $M$ with $\lambda|v|^2\le\langle Mv,v\rangle\le\Lambda|v|^2$, every $t>0$, all $\xi,y$ in the model domain and every $p\le3$, the model Gaussian satisfies
--   $$
--   \bigl\|D^p_\xi\, g^{\rm model}_M(t,\xi,y)\bigr\|\le C\,t^{-p/2}\,E_d(t,\xi-y).
--   $$
--
--   The second group gives the uncancelled spatial bounds. There is $C\ge0$ such that for all $t>0$, all $f$ continuous on $\overline\Omega$, all $x\in\mathcal D_i$ and all $p\le 3$, $\|D^p(S_i(t)f)(x)\|\le C\,t^{-p/2}\|f\|_\infty$. The function $x\mapsto\chi_i(x)(S_i(t)f)(\Phi_i(x))$ is $C^\infty$ on all of $\mathbb R^n$ for $t>0$, even outside the chart target. There is a constant $L\ge1$ bounding the derivatives of orders at most three of $\chi_i$ on $\overline\Omega$ and of $\Phi_i$ at $\Psi_i(z)$ for $z$ in the closed working box. The product and composition estimates then give a constant $C_1\ge0$ with $\|D^p(\chi_i\,S_i(t)f\circ\Phi_i)(x)\|\le C_1\,t^{-p/2}\|f\|_\infty$ for $t\in(0,1]$, $x\in\overline\Omega$, $p\le 3$. Summing over charts yields the main spatial estimate, namely that there is $C>0$ such that for all $t\in(0,1]$, all $f$ continuous on $\overline\Omega$ and $p\le3$,
--   $$
--   \sup_{\overline\Omega}\bigl\|D^p\bigl(P(t)f\bigr)\bigr\|\le C\,t^{-p/2}\,\|f\|_\infty .
--   $$
--   The case $p=0$ gives uniform boundedness of $P(t)$ on $(0,1]$.
--
--   The third group gives the Hölder initial estimate for $0<\eta<1$. The cutoffs are bounded by one on $\overline\Omega$. A function smooth on an open coordinate box is Lipschitz on every closed box of smaller radius. A finite Hölder seminorm controls increments between any two points of $\overline\Omega$. The coordinate input is bounded by $\|f\|_\eta$ on $\mathcal D_i$, and there is $J\ge0$ independent of $f$ with $|w_i(y)-w_i(\xi)|\le J\|f\|_\eta|\xi-y|^\eta$ for $\xi\in W_i$ and $y\in\mathcal D_i$. The radial Gaussian moments $\int \exp(-d|z|^2)|z|^m\,dz$ are finite for real $m\in[0,1]$, scale in $t$ by $\int E_d(t,\xi-y)|\xi-y|^m\,dy=t^{m/2}\int\exp(-d|z|^2)|z|^m\,dz$, and in particular equal $M t^{\eta/2}$ for $m=\eta$. The matrix difference contributes a first moment and the weight difference a fractional moment, which gives $C_2\ge0$ with $|(S_i(t)f)(\xi)-w_i(\xi)|\le C_2\,t^{\eta/2}\|f\|_\eta$ for $t\in(0,1]$, $\xi\in W_i$. The consequence for the patched operator is that there is $C>0$ with
--   $$
--   \sup_{\overline\Omega}|P(t)f-f|\le C\,t^{\eta/2}\,\|f\|_\eta\qquad(0<t\le1,\ f\in C(\overline\Omega),\ \|f\|_\eta<\infty).
--   $$
--
--   The fourth group concerns the residual. The unpatched chart integral is jointly $C^\infty$ on the positive-time locus. A continuous weight on a compact source gives an integrable weighted kernel, and a fixed continuous linear functional commutes with the weighted integral. For $t>0$, with $g(s,\xi)=(S_i(s)f)(\xi)$ and $f$ continuous on $\overline\Omega$, the chart residual identity states
--   $$
--   \partial_t g(t,\xi)-\Bigl(\sum_{j,l}A_i(\xi)_{jl}\,\partial_j\partial_l g+\sum_j B_i(\xi)_j\,\partial_j g\Bigr)=\int_{\mathcal D_i}R_i(t,\xi,y)\,w_i(y)\,dy .
--   $$
--   The residual has first-moment gain on each buffered support: there is $C\ge0$ such that for $t\in(0,1]$, $x\in\overline\Omega\cap\operatorname{supp}\chi_i$ and $\xi=\Phi_i(x)$, the residual integral, the pulled-back function $S_i(t)f\circ\Phi_i$ and its derivative at $x$ are all bounded by $C\,t^{-1/2}\|f\|_\infty$. The residual kernel itself is $C^\infty$ jointly on the open chart box times $\mathbb R^n$ for $t>0$. Its derivative in $z$ is bounded by four terms, namely $n^2\bigl(\|a_i(y)-A_i(z)\|\,\|D^3 K_i\|+\|DA_i(z)\|\,\|D^2K_i\|\bigr)+n\bigl(\|B_i(z)\|\,\|D^2K_i\|+\|DB_i(z)\|\,\|DK_i\|\bigr)$ with derivatives of $K_i(t,\cdot,y)$ at $z$, and a first-moment majorant follows with constants $P,Q\ge0$ and $d>0$ uniform for $t\in(0,1]$, $x\in W_i$, $y\in\mathcal D_i$:
--   $$
--   \|D_zR_i(t,x,y)\|\le P\,t^{-3/2}E_d(t,x-y)|x-y|+Q\,t^{-1}E_d(t,x-y).
--   $$
--   Consequently, for $t\in(0,1]$ and $f$ continuous on $\overline\Omega$, the residual integral $z\mapsto\int_{\mathcal D_i}R_i(t,z,y)w_i(y)\,dy$ is differentiable at every $z\in W_i$ with derivative of norm at most $C\,t^{-1}\|f\|_\infty$. Moreover, for $x\in\overline\Omega\cap\operatorname{supp}\chi_i$ the function $v\mapsto\int_{\mathcal D_i}R_i(t,\Phi_i(v),y)w_i(y)\,dy$ is differentiable at $x$ with derivative of norm at most $C\,t^{-1}\|f\|_\infty$, and the second derivative of the pulled-back chart function $S_i(t)f\circ\Phi_i$ at $x$ has norm at most $C\,t^{-1}\|f\|_\infty$. Three elementary norm inequalities support these steps, namely that a norm-nonincreasing linear map does not enlarge derivative norms, the Leibniz bound for the derivative of a product of scalar functions, and the triangle inequality for the derivative of a finite sum.
--
--   The fifth group gives the cancelled bounds for $0<\eta\le1$, including the Lipschitz endpoint. The weight estimate and the fractional envelope moment extend to $\eta=1$. For $p+2q=2$ the mixed model jets satisfy $\|\partial_t^q D^p_\xi g^{\rm model}_M\|\le G\,t^{-1}E_d(t,\xi-y)$ uniformly in elliptic $M$. If $w$ is continuous on a compact set $K$, bounded by a constant on a measurable set $D\supseteq K$ and zero on $D\setminus K$, and a vector-valued jet $J$ is integrable on $D$, then $wJ$ is integrable on $D$, and if $\|(w(y)-w(\xi))J(y)\|\le g(y)$ on $D$ for an integrable $g\ge0$ then $\|\int_D wJ\|\le\int g+|w(\xi)|\,\|\int_D J\|$. The mixed jets of the chart integral are the integrals of the corresponding model jets against the coordinate input. Combining these gives, for $p+2q=2$, $t\in(0,1]$, $\xi\in W_i$ and $\|f\|_\eta<\infty$,
--   $$
--   \Bigl\|D^p_\xi\partial_t^q S_i(t)f(\xi)\Bigr\|\le C\,t^{-1+\eta/2}\|f\|_\eta ,
--   $$
--   and the same bound holds for the spatial orders $p\le2$ and for the time derivative since $t\le1$ and $\eta\le1$. The product and composition estimates transfer this to each patched contribution, for spatial orders $p\le2$ and for the product of the cutoff with the time derivative of the pulled-back chart function, which is the ordinary time derivative at positive times. The resulting cancelled estimate for the operator is that there is $C>0$ with, for $t\in(0,1]$ and $f$ continuous on $\overline\Omega$ with finite Hölder seminorm,
--   $$
--   \sup_{\overline\Omega}\|D^p(P(t)f)\|\le C\,t^{-1+\eta/2}\|f\|_\eta\ (p\le2),\qquad \sup_{\overline\Omega}\Bigl|\partial_t\bigl(P(t)f\bigr)\Bigr|\le C\,t^{-1+\eta/2}\|f\|_\eta .
--   $$
--
--   The mathematical role of this bundle is to supply, for the patched Gaussian approximate heat operator of a Neumann problem on a smooth bounded domain, the quantitative estimates that the parametrix argument needs. These are the spatial derivative bounds through order three with the natural parabolic powers of $t$, the rate $t^{\eta/2}$ of convergence to Hölder initial data, the representation of the local heat residual as a kernel integral with a first-moment gain on cutoff supports, and the cancelled derivative bounds of order $t^{-1+\eta/2}$ for Hölder data. These bounds are what make the heat residual and the approximate derivatives integrable in time, so that a Volterra correction can be built.
-- source:
--   Chemotaxis/HigherDim/Existence/ApproximateOperator.lean, lines 18-2619, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c4.hex_46.Def_Chemotaxis_HigherDim_Existence_ApproximateOperatorBounds
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
/-- The norm of the second ordinary derivative agrees with the two-jet norm. -/
 lemma ao_spatial_norm_two (f : Scalar n) (x : E n) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
/-- The norm of the third ordinary derivative agrees with the three-jet norm. -/
 lemma ao_spatial_norm_three (f : Scalar n) (x : E n) :
    ‖iteratedFDeriv ℝ 3 f x‖ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 2),
    ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
/-- Spatial Gaussian jets on the model domain have a common radial majorant.
Translation preserves the jets, and reflection does not increase the envelope. -/
 lemma ao_spatial_model_majorants (hn : 0 < n) (k : Fin n) (b : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ M : KernelMatrix n, MatrixElliptic lam Λ M →
      ∀ t : ℝ, 0 < t → ∀ ξ ∈ modelDomain k b, ∀ y ∈ modelDomain k b,
      ∀ p : ℕ, p ≤ 3 →
        ‖iteratedFDeriv ℝ p (fun z => modelGaussian k b M t z y) ξ‖ ≤
          C * t ^ (-(p : ℝ) / 2) * ao_initialEnvelope d t (ξ - y) := by
  obtain ⟨C, d, hC, hd, hmaj⟩ := gaussian_mixed_majorants (n := n) hn hlam hlamΛ
  refine ⟨2 * C, d, by positivity, hd, ?_⟩
  intro M hM t ht ξ hξ y hy p hp
  let g : E n → ℝ := matrixGaussian M t
  let T : ℝ := t ^ (-(p : ℝ) / 2)
  have hT : 0 ≤ T := Real.rpow_nonneg ht.le _
  have hgmap : ContDiff ℝ ∞ (fun z : E n => (M, (t, z))) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ g :=
    matrixGaussian_joint_contDiff.comp_contDiff hgmap
      (fun _ => ⟨matrixElliptic_det_pos hlam hlamΛ hM, ht⟩)
  have hgB (z : E n) : ‖iteratedFDeriv ℝ p g z‖ ≤
      C * T * ao_initialEnvelope d t z := by
    have hh := (hmaj M hM p 0 (by omega) t ht z).2
    have hh' := (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg
      (fderiv ℝ (fun B : KernelMatrix n => gaussianMixedJet p 0 B t z) M))).trans hh
    have hbound : ‖iteratedFDeriv ℝ p g z‖ ≤
        C * t ^ (-(n : ℝ) / 2 - (p : ℝ) / 2) *
          Real.exp (-d * ‖z‖ ^ 2 / t) := by
      simpa only [g, gaussianMixedJet, iteratedDeriv_zero, Nat.cast_zero, sub_zero] using hh'
    have he : t ^ (-(n : ℝ) / 2 - (p : ℝ) / 2) =
        T * t ^ (-(n : ℝ) / 2) := by
      dsimp only [T]
      rw [← Real.rpow_add ht]
      (congr 1; ring)
    exact hbound.trans_eq (by rw [he]; unfold ao_initialEnvelope; ring)
  have hshift (v : E n) : ContDiff ℝ ∞ (fun z => g (z - v)) :=
    hg.comp (contDiff_id.sub contDiff_const)
  have hbshift (v : E n) : ‖iteratedFDeriv ℝ p (fun z => g (z - v)) ξ‖ ≤
      C * T * ao_initialEnvelope d t (ξ - v) := by
    rw [iteratedFDeriv_comp_sub]
    exact hgB _
  by_cases hb : b = true
  · have hξ' : ξ ∈ coordinateHalfSpace k := by
      simpa only [modelDomain, if_pos hb] using hξ
    have hy' : y ∈ coordinateHalfSpace k := by
      simpa only [modelDomain, if_pos hb] using hy
    have henv := ao_initialEnvelope_le hd.le (le_refl d) ht
      (distance_le_reflected_distance k hξ' hy')
    have he : (fun z => modelGaussian k b M t z y) =
        (fun z => g (z - y)) + (fun z => g (z - coordinateReflection k y)) := by
      funext z
      simp only [modelGaussian, if_pos hb, reflectedGaussian, g, Pi.add_apply]
    rw [he, iteratedFDeriv_add_apply
      ((contDiff_infty.mp (hshift y) p).contDiffAt)
      ((contDiff_infty.mp (hshift (coordinateReflection k y)) p).contDiffAt)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ p (fun z => g (z - y)) ξ‖ +
          ‖iteratedFDeriv ℝ p (fun z => g (z - coordinateReflection k y)) ξ‖ :=
        norm_add_le _ _
      _ ≤ C * T * ao_initialEnvelope d t (ξ - y) +
          C * T * ao_initialEnvelope d t (ξ - y) :=
        add_le_add (hbshift _) ((hbshift _).trans
          (mul_le_mul_of_nonneg_left henv (mul_nonneg hC.le hT)))
      _ = _ := by ring
  · have he : (fun z => modelGaussian k b M t z y) = fun z => g (z - y) := by
      funext z
      simp only [modelGaussian, if_neg hb, g]
    rw [he]
    exact (hbshift y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) hT)
      (ao_initialEnvelope_nonneg d ht _))
/-- The first three spatial partials of a smooth joint kernel are precisely
the first three ordinary derivatives of its spatial slice. -/
 lemma ao_spatial_partial_norms
    {F : (ℝ × E n) × E n → ℝ}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x y : E n) :
    ‖F ((t, x), y)‖ = ‖iteratedFDeriv ℝ 0 (fun z => F ((t, z), y)) x‖ ∧
      ‖ao_spacePartial F ((t, x), y)‖ =
        ‖iteratedFDeriv ℝ 1 (fun z => F ((t, z), y)) x‖ ∧
      ‖ao_spacePartial (ao_spacePartial F) ((t, x), y)‖ =
        ‖iteratedFDeriv ℝ 2 (fun z => F ((t, z), y)) x‖ ∧
      ‖ao_spacePartial (ao_spacePartial (ao_spacePartial F)) ((t, x), y)‖ =
        ‖iteratedFDeriv ℝ 3 (fun z => F ((t, z), y)) x‖ := by
  let g : Scalar n := fun z => F ((t, z), y)
  have h1 : (fun z => ao_spacePartial F ((t, z), y)) = fderiv ℝ g :=
    funext fun z => ao_spacePartial_eq_fderiv hF ht z y
  have h2 : (fun z => ao_spacePartial (ao_spacePartial F) ((t, z), y)) =
      fderiv ℝ (fderiv ℝ g) := by
    funext z
    rw [ao_spacePartial_eq_fderiv (ao_spacePartial_smooth hF) ht z y, h1]
  have h3 : ao_spacePartial (ao_spacePartial (ao_spacePartial F)) ((t, x), y) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x := by
    rw [ao_spacePartial_eq_fderiv
      (ao_spacePartial_smooth (ao_spacePartial_smooth hF)) ht x y, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_iteratedFDeriv_zero]
  · rw [ao_spacePartial_eq_fderiv hF ht x y, norm_iteratedFDeriv_one]
  · change ‖(fun z => ao_spacePartial (ao_spacePartial F) ((t, z), y)) x‖ = _
    rw [h2, ao_spatial_norm_two]
  · rw [h3, ao_spatial_norm_three]
/-- The coordinate-space approximate operator inherits the Gaussian derivative
bounds by integration of the source-independent envelope. -/
 lemma ao_coordinate_spatial_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ modelDomain k (A.chart i).boundary, ∀ p : ℕ, p ≤ 3 →
        ‖iteratedFDeriv ℝ p (chartApprox (A.chart i) (a i) (A.cutoff i) t f) x‖ ≤
          C * t ^ (-(p : ℝ) / 2) * supNorm Ω f := by
  let c := A.chart i
  obtain ⟨D, d, hD, hd, hmajor⟩ := ao_spatial_model_majorants hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper
  obtain ⟨B, hB, hweight⟩ := ao_input_weight_bound hΩ A i
  obtain ⟨M, _, hM, _, hmom⟩ := ao_initial_moments (n := n) hd
  refine ⟨B * D * M, mul_nonneg (mul_nonneg hB hD.le) hM, ?_⟩
  intro t ht f hf x hx
  obtain ⟨hval, hwB⟩ := hweight f hf
  obtain ⟨hi, _, hm, _⟩ := hmom t ht x
  let K := ao_workSet A i
  let w := chartCoordinateInput c (A.cutoff i) f
  let F : (ℝ × E n) × E n → ℝ :=
    fun q => chartKernel c (a i) q.1.1 q.1.2 q.2
  let g := chartApprox c (a i) (A.cutoff i) t f
  let J₁ := ao_spacePartial F
  let J₂ := ao_spacePartial J₁
  let J₃ := ao_spacePartial J₂
  have hK := ao_workSet_compact A i
  have hw := ao_workInput_cont A i hf
  have hF := ao_kernel_smooth c (a i)
  have h0 : g = ao_jetIntegral K w F t :=
    funext fun z => ao_chart_restrict A a i t f z
  have h1 : fderiv ℝ g = ao_jetIntegral K w J₁ t := by
    rw [h0]
    funext z
    exact (ao_jetIntegral_space_deriv hK hw hF ht z).fderiv
  have h2 : fderiv ℝ (fderiv ℝ g) = ao_jetIntegral K w J₂ t := by
    rw [h1]
    funext z
    exact (ao_jetIntegral_space_deriv hK hw (ao_spacePartial_smooth hF) ht z).fderiv
  have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ g)) = ao_jetIntegral K w J₃ t := by
    rw [h2]
    funext z
    exact (ao_jetIntegral_space_deriv hK hw
      (ao_spacePartial_smooth (ao_spacePartial_smooth hF)) ht z).fderiv
  have hkernel (p : ℕ) (hp : p ≤ 3) (y : E n) (hy : y ∈ K) :
      ‖iteratedFDeriv ℝ p (fun z => F ((t, z), y)) x‖ ≤
        D * t ^ (-(p : ℝ) / 2) * ao_initialEnvelope d t (x - y) :=
    hmajor ((a i).matrix y) ((a i).elliptic y) t ht x hx y hy.2 p hp
  have hint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (J : (ℝ × E n) × E n → V) (p : ℕ)
      (hJ : ∀ y ∈ K, ‖J ((t, x), y)‖ ≤
        D * t ^ (-(p : ℝ) / 2) * ao_initialEnvelope d t (x - y)) :
      ‖ao_jetIntegral K w J t x‖ ≤ B * D * M * t ^ (-(p : ℝ) / 2) * supNorm Ω f := by
    have h := ao_weighted_envelope_integral_le hK w J t ht x x
      (B := B * supNorm Ω f) (D := D * t ^ (-(p : ℝ) / 2))
      (mul_nonneg hB hval) (mul_nonneg hD.le (Real.rpow_nonneg ht.le _))
      hwB hJ hi hm
    exact h.trans_eq (by ring)
  intro p hp
  change ‖iteratedFDeriv ℝ p g x‖ ≤ _
  interval_cases p
  · rw [norm_iteratedFDeriv_zero, h0]
    exact hint F 0 (fun y hy => ((ao_spatial_partial_norms hF ht x y).1).le.trans
      (hkernel 0 (by decide) y hy))
  · rw [norm_iteratedFDeriv_one, h1]
    exact hint J₁ 1 (fun y hy => ((ao_spatial_partial_norms hF ht x y).2.1).le.trans
      (hkernel 1 (by decide) y hy))
  · rw [ao_spatial_norm_two, h2]
    exact hint J₂ 2 (fun y hy => ((ao_spatial_partial_norms hF ht x y).2.2.1).le.trans
      (hkernel 2 (by decide) y hy))
  · rw [ao_spatial_norm_three, h3]
    exact hint J₃ 3 (fun y hy => ((ao_spatial_partial_norms hF ht x y).2.2.2).le.trans
      (hkernel 3 (by decide) y hy))
/-- The output cutoff makes each pulled-back chart contribution smooth even
at points outside the chart target. -/
 lemma ao_spatial_patch_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞
      (fun x => A.cutoff i x * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (A.chart i).target
  · exact (A.cutoff_smooth i).contDiffAt.mul
      ((ao_pulled_smooth A a i hf ht).contDiffAt ((A.chart i).target_open.mem_nhds hx))
  · have hs : x ∉ tsupport (A.cutoff i) := fun h => hx (A.cutoff_support i h)
    have he : (fun z => A.cutoff i z *
        pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f z) =ᶠ[𝓝 x]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [ao_cutoff_zero_near hs] with z hz
      rw [hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
/-- A common bound for the first four cutoff jets and the chart inverse jets
on the compact working support of a fixed atlas element. -/
 lemma ao_spatial_chart_constants (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k) (i : Fin A.count) :
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ p : ℕ, p ≤ 3 → ∀ x ∈ closure Ω,
        ‖iteratedFDeriv ℝ p (A.cutoff i) x‖ ≤ L) ∧
      ∀ p : ℕ, p ≤ 3 → ∀ z ∈ closedCoordBox n (A.workRadius i),
        ‖iteratedFDeriv ℝ p (A.chart i).toChart ((A.chart i).ofChart z)‖ ≤ L := by
  classical
  have hcut (p : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closure Ω,
      ‖iteratedFDeriv ℝ p (A.cutoff i) x‖ ≤ B := by
    have hc := (contDiff_infty.mp (A.cutoff_smooth i) p).continuous_iteratedFDeriv'.norm
    obtain ⟨B, hB⟩ := (compact_closure hΩ).bddAbove_image hc.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun x hx =>
      (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose B hB hb using hcut
  choose C hC hc using (fun p : ℕ => atlas_coeff_bounds A p)
  let L := 1 + ∑ j : Fin 4, (B j.1 + C j.1)
  have hterm (j : Fin 4) : 0 ≤ B j.1 + C j.1 :=
    add_nonneg (hB j.1) (zero_le_one.trans (hC j.1))
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hterm j))
  have hBC (p : ℕ) (hp : p ≤ 3) : B p ≤ L ∧ C p ≤ L := by
    let j : Fin 4 := ⟨p, by omega⟩
    have hj : B p + C p ≤ ∑ l : Fin 4, (B l.1 + C l.1) :=
      Finset.single_le_sum (f := fun l : Fin 4 => B l.1 + C l.1)
        (fun l _ => hterm l) (Finset.mem_univ j)
    dsimp only [L]
    constructor <;> linarith only [hj, hB p, hC p]
  exact ⟨L, hL, fun p hp x hx => (hb p x hx).trans (hBC p hp).1,
    fun p hp z hz => ((hc p i z hz).2.1).trans (hBC p hp).2⟩
/-- The product and composition estimates for iterated derivatives transfer
the coordinate bounds to one cutoff-patched contribution. -/
 lemma ao_spatial_patch_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, ∀ p : ℕ, p ≤ 3 →
        ‖iteratedFDeriv ℝ p
          (fun z => A.cutoff i z * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f z) x‖ ≤
          D * t ^ (-(p : ℝ) / 2) * supNorm Ω f := by
  let c := A.chart i
  let χ := A.cutoff i
  obtain ⟨C, hC, hcoord⟩ := ao_coordinate_spatial_bounds hn hΩ A a i
  obtain ⟨L, hL, hcut, hchart⟩ := ao_spatial_chart_constants hΩ A i
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let D := 48 * L ^ 4 * C
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t ht f hf x hx p hp
  let G := chartApprox c (a i) χ t f
  let J : Scalar n := fun z => χ z * G (c.toChart z)
  let T := t ^ (-(p : ℝ) / 2)
  let N := supNorm Ω f
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hN : 0 ≤ N := by
    unfold N supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  let W := C * T * N
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hC hT) hN
  change ‖iteratedFDeriv ℝ p J x‖ ≤ D * T * N
  by_cases hs : x ∈ tsupport χ
  · obtain ⟨z, hz, hzx⟩ := A.cutoff_working i hs
    have hzQ : z ∈ coordBox n c.radius := fun j => (hz j).trans (A.workRadius_lt i)
    have hzW : z ∈ closedCoordBox n (A.workRadius i) := fun j => (hz j).le
    have hxt : x ∈ c.target := A.cutoff_support i hs
    have hξ : c.toChart x ∈ modelDomain k c.boundary := by
      rw [← hzx, c.left_inv z hzQ]
      by_cases hb : c.boundary = true
      · rw [modelDomain, if_pos hb, coordinateHalfSpace]
        change 0 ≤ z k
        by_cases hxΩ : x ∈ Ω
        · exact ((c.boundary_domain hb z hzQ).mp (by rwa [hzx])).le
        · have hfr : x ∈ frontier Ω := ⟨hx, fun hh => hxΩ (interior_subset hh)⟩
          exact le_of_eq ((c.boundary_frontier hb z hzQ).mp (by rwa [hzx])).symm
      · simp [modelDomain, hb]
    have hG : ContDiff ℝ ∞ G := ao_chart_slice A a i hf ht.1
    have houter (q : ℕ) (hq : q ≤ p) :
        ‖iteratedFDeriv ℝ q G (c.toChart x)‖ ≤ W := by
      have hcast : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hq
      have hpow : t ^ (-(q : ℝ) / 2) ≤ T :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith only [hcast])
      exact (hcoord t ht.1 f hf (c.toChart x) hξ q (hq.trans hp)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hN)
    have hinner (q : ℕ) (hq : q ≤ p) :
        ‖iteratedFDeriv ℝ q c.toChart x‖ ≤ L := by
      rw [← hzx]
      exact hchart q (hq.trans hp) z hzW
    have hcomp (q : ℕ) (hq : q ≤ p) :
        ‖iteratedFDerivWithin ℝ q (G ∘ c.toChart) c.target x‖ ≤ 6 * W * L ^ 3 := by
      have hout : ∀ j : ℕ, j ≤ q →
          ‖iteratedFDerivWithin ℝ j G univ (c.toChart x)‖ ≤ W := by
        intro j hj
        rw [iteratedFDerivWithin_univ]
        exact houter j (hj.trans hq)
      have hin : ∀ j : ℕ, 1 ≤ j → j ≤ q →
          ‖iteratedFDerivWithin ℝ j c.toChart c.target x‖ ≤ L ^ j := by
        intro j hj hjq
        rw [iteratedFDerivWithin_of_isOpen j c.target_open hxt]
        have hLj : L ≤ L ^ j := by
          simpa only [pow_one] using pow_le_pow_right₀ hL hj
        exact (hinner j (hjq.trans hq)).trans hLj
      have h := norm_iteratedFDerivWithin_comp_le
        (g := G) (f := c.toChart) (n := q) (x := x)
        (s := c.target) (t := univ) (C := W) (D := L)
        (contDiff_infty.mp hG q).contDiffOn (contDiffOn_infty.mp c.smooth_to q)
        le_rfl uniqueDiffOn_univ c.target_open.uniqueDiffOn
        (fun _ _ => mem_univ _) hxt hout hin
      have hq3 := hq.trans hp
      have hfac : (q.factorial : ℝ) ≤ 6 := by
        interval_cases q <;> norm_num [Nat.factorial]
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hW)
        (pow_le_pow_right₀ hL hq3) (pow_nonneg hL0 _) (by positivity))
    have hprod := norm_iteratedFDerivWithin_mul_le
      (contDiff_infty.mp (A.cutoff_smooth i) p).contDiffOn
      (contDiffOn_infty.mp (ao_pulled_smooth A a i hf ht.1) p)
      c.target_open.uniqueDiffOn hxt le_rfl
    change ‖iteratedFDerivWithin ℝ p J c.target x‖ ≤
      ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) *
        ‖iteratedFDerivWithin ℝ j χ c.target x‖ *
          ‖iteratedFDerivWithin ℝ (p - j) (G ∘ c.toChart) c.target x‖ at hprod
    rw [iteratedFDerivWithin_of_isOpen p c.target_open hxt] at hprod
    have hsum :
        (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ)) = (2 : ℝ) ^ p := by
      exact_mod_cast Nat.sum_range_choose p
    have htwo : (2 : ℝ) ^ p ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hp
        _ = _ := by norm_num
    calc
      _ ≤ _ := hprod
      _ ≤ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * L * (6 * W * L ^ 3) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjp : j ≤ p := by have hh := Finset.mem_range.mp hj; omega
        have hχj : ‖iteratedFDerivWithin ℝ j χ c.target x‖ ≤ L := by
          rw [iteratedFDerivWithin_of_isOpen j c.target_open hxt]
          exact hcut j (hjp.trans hp) x hx
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hχj (Nat.cast_nonneg _))
          (hcomp (p - j) (Nat.sub_le _ _)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hL0)
      _ = (2 : ℝ) ^ p * L * (6 * W * L ^ 3) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
      _ ≤ 8 * L * (6 * W * L ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo hL0) (by positivity)
      _ = _ := by dsimp only [D, W]; ring
  · have he : J =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [ao_cutoff_zero_near hs] with y hy
      change χ y = 0 at hy
      change χ y * G (c.toChart y) = 0
      rw [hy, zero_mul]
    have he' := (he.iteratedFDeriv (𝕜 := ℝ) p).self_of_nhds
    rw [he']
    have hz : ‖iteratedFDeriv ℝ p (fun _ : E n => (0 : ℝ)) x‖ = 0 := by
      by_cases hp0 : p = 0
      · subst p
        rw [norm_iteratedFDeriv_zero, norm_zero]
      · rw [iteratedFDeriv_const_of_ne hp0, Pi.zero_apply, norm_zero]
    rw [hz]
    exact mul_nonneg (mul_nonneg hD hT) hN
/-- P06: the uncancelled spatial bounds through order three. The order-zero case
also supplies uniform boundedness of the approximate operator. -/
theorem approxOp_spatial_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ p : ℕ, p ≤ 3 →
        supNorm Ω (iteratedFDeriv ℝ p (approxOp A a t f)) ≤
          C * t ^ (-(p : ℝ) / 2) * supNorm Ω f := by
  classical
  choose C hC hlocal using (fun i : Fin A.count => ao_spatial_patch_bounds hn hΩ A a i)
  let D := (∑ i : Fin A.count, C i) + 1
  have hsum : 0 ≤ ∑ i : Fin A.count, C i := Finset.sum_nonneg (fun i _ => hC i)
  have hD : 0 < D := by dsimp only [D]; linarith only [hsum]
  have hCD : (∑ i : Fin A.count, C i) ≤ D := le_add_of_nonneg_right zero_le_one
  refine ⟨D, hD, ?_⟩
  intro t ht f hf p hp
  have hN : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hT : 0 ≤ t ^ (-(p : ℝ) / 2) := Real.rpow_nonneg ht.1.le _
  apply ao_sup_le (mul_nonneg (mul_nonneg hD.le hT) hN)
  intro x hx
  unfold approxOp
  rw [iteratedFDeriv_fun_sum_apply
    (fun i _ => (contDiff_infty.mp (ao_spatial_patch_smooth A a i hf ht.1) p).contDiffAt)]
  calc
    _ ≤ ∑ i : Fin A.count, ‖iteratedFDeriv ℝ p
        (fun z => A.cutoff i z * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f z) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin A.count, C i * t ^ (-(p : ℝ) / 2) * supNorm Ω f :=
      Finset.sum_le_sum (fun i _ => hlocal i t ht f hf x hx p hp)
    _ = (∑ i : Fin A.count, C i) * t ^ (-(p : ℝ) / 2) * supNorm Ω f := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ D * t ^ (-(p : ℝ) / 2) * supNorm Ω f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hT) hN
/-- The square partition bounds each cutoff by one on the closure. -/
 lemma ao_cutoff_unit (A : NormalAtlas Ω φ k) (i : Fin A.count)
    {x : E n} (hx : x ∈ closure Ω) : ‖A.cutoff i x‖ ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun j : Fin A.count => (A.cutoff j x) ^ 2)
    (fun j _ => sq_nonneg (A.cutoff j x)) (Finset.mem_univ i)
  rw [A.square_partition x hx] at h
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith only [h, sq_nonneg (A.cutoff i x + 1)],
    by nlinarith only [h, sq_nonneg (A.cutoff i x - 1)]⟩
/-- A smooth function on an open coordinate box is uniformly Lipschitz on
every buffered closed box, by the ordinary derivative bound on that box. -/
 lemma ao_buffered_lipschitz {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {g : E n → V} (hg : ContDiffOn ℝ ∞ g (coordBox n R)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closedCoordBox n r, ∀ y ∈ closedCoordBox n r,
      ‖g x - g y‖ ≤ L * ‖x - y‖ := by
  have hO : IsOpen (coordBox n R) := by
    have he : coordBox n R = ⋂ j : Fin n, {z : E n | |z j| < R} := by
      ext z
      simp [coordBox]
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
  have hsub : closedCoordBox n r ⊆ coordBox n R :=
    closedCoordBox_subset_coordBox hr hrR
  have hcv : Convex ℝ (closedCoordBox n r) := by
    have he : closedCoordBox n r =
        ⋂ j : Fin n, (PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) 2 j) ⁻¹'
          Icc (-r) r := by
      ext z
      simp only [closedCoordBox, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Icc]
      exact forall_congr' fun j => abs_le
    rw [he]
    exact convex_iInter fun j => (convex_Icc (-r) r).linear_preimage _
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) (coordBox n R) :=
    hg.fderiv_of_isOpen hO (by simp)
  obtain ⟨B, hB⟩ := (ao_closed_box_compact (n := n) r).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsub)
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x hx y hy
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := g) (s := closedCoordBox n r)
    (fun z hz => (hg.contDiffAt (hO.mem_nhds (hsub hz))).differentiableAt (by simp))
    (fun z hz => (hB z hz).trans (le_max_right _ _)) hcv hy hx
/-- A Hölder quotient bound also controls increments when the two points agree. -/
 lemma ao_holder_increment {f : Scalar n} {η : ℝ}
    (hη : HolderFinite Ω η f) {x y : E n} (hx : x ∈ closure Ω)
    (hy : y ∈ closure Ω) :
    ‖f x - f y‖ ≤ holderSeminorm Ω η f * ‖x - y‖ ^ η := by
  have h0 : 0 ≤ holderSeminorm Ω η f := le_csSup hη (Set.mem_insert 0 _)
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero]
    exact mul_nonneg h0 (Real.rpow_nonneg le_rfl _)
  · have hp : 0 < ‖x - y‖ ^ η :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    exact (div_le_iff₀ hp).mp
      (le_csSup hη (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩))
/-- The cutoff-coordinate input inherits a uniform Hölder increment bound
against every point of the model domain, including the zero-extension region. -/
 lemma ao_holder_weight (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k) (i : Fin A.count)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      HolderFinite Ω η f →
      0 ≤ holderNorm Ω η f ∧
      (∀ y ∈ modelDomain k (A.chart i).boundary,
        ‖chartCoordinateInput (A.chart i) (A.cutoff i) f y‖ ≤ holderNorm Ω η f) ∧
      ∀ ξ ∈ ao_workSet A i, ∀ y ∈ modelDomain k (A.chart i).boundary,
        ‖chartCoordinateInput (A.chart i) (A.cutoff i) f y -
          chartCoordinateInput (A.chart i) (A.cutoff i) f ξ‖ ≤
          J * holderNorm Ω η f * ‖ξ - y‖ ^ η := by
  let c := A.chart i
  let R := (A.workRadius i + c.radius) / 2
  have hRlo : A.workRadius i < R := by
    dsimp only [R, c]
    linarith only [A.workRadius_lt i]
  have hRhi : R < c.radius := by
    dsimp only [R, c]
    linarith only [A.workRadius_lt i]
  have hR : 0 < R := (A.workRadius_pos i).trans hRlo
  have hsub : closedCoordBox n R ⊆ coordBox n c.radius :=
    closedCoordBox_subset_coordBox hR.le hRhi
  obtain ⟨L, hL, hLip⟩ := ao_buffered_lipschitz hR.le hRhi c.smooth_of
  have hχs : ContDiffOn ℝ ∞ (fun z => A.cutoff i (c.ofChart z))
      (coordBox n c.radius) :=
    (A.cutoff_smooth i).comp_contDiffOn c.smooth_of
  obtain ⟨M, hM, hχLip⟩ := ao_buffered_lipschitz hR.le hRhi hχs
  let δ := min 1 (R - A.workRadius i)
  have hδ : 0 < δ := lt_min one_pos (sub_pos.mpr hRlo)
  have hδp : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  let J := L ^ η + M + 2 / δ ^ η
  have hLη : 0 ≤ L ^ η := Real.rpow_nonneg hL _
  have hfar0 : 0 ≤ 2 / δ ^ η := div_nonneg (by norm_num) hδp.le
  have hJ : 0 ≤ J := add_nonneg (add_nonneg hLη hM) hfar0
  refine ⟨J, hJ, ?_⟩
  intro f hf hfin
  let H := holderNorm Ω η f
  let w := chartCoordinateInput c (A.cutoff i) f
  obtain ⟨N, hN⟩ := (compact_closure hΩ).exists_bound_of_continuousOn hf
  have hb : ValuesBounded Ω f := by
    refine ⟨max 0 N, ?_⟩
    intro v hv
    change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖f x‖} at hv
    rcases Set.mem_insert_iff.mp hv with he | he
    · rw [he]
      exact le_max_left _ _
    · obtain ⟨x, hx, rfl⟩ := he
      exact (hN x hx).trans (le_max_right _ _)
  have hF0 : 0 ≤ supNorm Ω f := le_csSup hb (Set.mem_insert 0 _)
  have hS0 : 0 ≤ holderSeminorm Ω η f := le_csSup hfin (Set.mem_insert 0 _)
  have hH : 0 ≤ H := add_nonneg hF0 hS0
  have hval (x : E n) (hx : x ∈ closure Ω) : ‖f x‖ ≤ H :=
    (le_csSup hb (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)).trans
      (le_add_of_nonneg_right hS0)
  have hinc (x y : E n) (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ η :=
    (ao_holder_increment hfin hx hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hF0)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hwb (y : E n) (hy : y ∈ modelDomain k c.boundary) : ‖w y‖ ≤ H := by
    by_cases hyQ : y ∈ coordBox n c.radius
    · have hyc := ao_source_mem_closure c hyQ hy
      dsimp only [w]
      rw [chartCoordinateInput, if_pos hyQ, norm_mul]
      exact (mul_le_mul (ao_cutoff_unit A i hyc) (hval _ hyc)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · dsimp only [w]
      rw [chartCoordinateInput, if_neg hyQ, norm_zero]
      exact hH
  refine ⟨hH, hwb, ?_⟩
  intro ξ hξ y hy
  have hξR : ξ ∈ closedCoordBox n R := fun j => (hξ.1 j).trans hRlo.le
  by_cases hnear : ‖ξ - y‖ < δ
  · have hyR : y ∈ closedCoordBox n R := by
      intro j
      have hj : |ξ j - y j| ≤ ‖ξ - y‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (ξ - y) j
      have hrad := hnear.trans_le (min_le_right 1 (R - A.workRadius i))
      calc
        |y j| = |(y j - ξ j) + ξ j| := by rw [sub_add_cancel]
        _ ≤ |y j - ξ j| + |ξ j| := abs_add_le _ _
        _ ≤ ‖ξ - y‖ + A.workRadius i := by
          rw [abs_sub_comm (y j) (ξ j)]
          exact add_le_add hj (hξ.1 j)
        _ ≤ R := by linarith only [hrad]
    have hyc := ao_source_mem_closure c (hsub hyR) hy
    have hξc := ao_source_mem_closure c (hsub hξR) hξ.2
    have hdist := hLip y hyR ξ hξR
    have hcut := hχLip y hyR ξ hξR
    rw [norm_sub_rev y ξ] at hdist hcut
    have hpow : ‖c.ofChart y - c.ofChart ξ‖ ^ η ≤ L ^ η * ‖ξ - y‖ ^ η := by
      rw [← Real.mul_rpow hL (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hdist hη0.le
    have hrpow : ‖ξ - y‖ ≤ ‖ξ - y‖ ^ η := by
      have hh := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (ξ - y))
        (hnear.le.trans (min_le_left 1 (R - A.workRadius i))) hη0.le hη1.le
      simpa only [Real.rpow_one] using hh
    have hfinc : ‖f (c.ofChart y) - f (c.ofChart ξ)‖ ≤
        H * (L ^ η * ‖ξ - y‖ ^ η) :=
      (hinc _ _ hyc hξc).trans (mul_le_mul_of_nonneg_left hpow hH)
    change ‖w y - w ξ‖ ≤ J * H * ‖ξ - y‖ ^ η
    dsimp only [w]
    rw [chartCoordinateInput, if_pos (hsub hyR), chartCoordinateInput, if_pos (hsub hξR)]
    let u := A.cutoff i (c.ofChart y)
    let v := A.cutoff i (c.ofChart ξ)
    let p := f (c.ofChart y)
    let q := f (c.ofChart ξ)
    change ‖u * p - v * q‖ ≤ _
    have he : u * p - v * q = u * (p - q) + (u - v) * q := by ring
    rw [he]
    calc
      _ ≤ ‖u * (p - q)‖ + ‖(u - v) * q‖ := norm_add_le _ _
      _ ≤ 1 * (H * (L ^ η * ‖ξ - y‖ ^ η)) + (M * ‖ξ - y‖) * H := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul (ao_cutoff_unit A i hyc) hfinc (norm_nonneg _) zero_le_one)
          (mul_le_mul hcut (hval _ hξc) (norm_nonneg _)
            (mul_nonneg hM (norm_nonneg _)))
      _ ≤ 1 * (H * (L ^ η * ‖ξ - y‖ ^ η)) + (M * ‖ξ - y‖ ^ η) * H :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow hM) hH) _
      _ = (L ^ η + M) * H * ‖ξ - y‖ ^ η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hfar0) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · have hfar : δ ≤ ‖ξ - y‖ := le_of_not_gt hnear
    have hpow := Real.rpow_le_rpow hδ.le hfar hη0.le
    change ‖w y - w ξ‖ ≤ J * H * ‖ξ - y‖ ^ η
    calc
      _ ≤ ‖w y‖ + ‖w ξ‖ := norm_sub_le _ _
      _ ≤ 2 * H := by linarith only [hwb y hy, hwb ξ hξ.2]
      _ = (2 / δ ^ η) * H * δ ^ η := by
        calc
          _ = (2 / δ ^ η * δ ^ η) * H := by rw [div_mul_cancel₀ _ hδp.ne']
          _ = _ := by ring
      _ ≤ (2 / δ ^ η) * H * ‖ξ - y‖ ^ η :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hfar0 hH)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hLη hM)) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)
/-- The fractional radial moment of order between zero and one is dominated
by the sum of the already integrable zeroth and first radial moments. -/
 lemma ao_initial_radial_holder {d η : ℝ} (hd : 0 < d)
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun z : E n => Real.exp (-d * ‖z‖ ^ 2) * ‖z‖ ^ η) := by
  have hc : Continuous (fun z : E n => Real.exp (-d * ‖z‖ ^ 2)) := by fun_prop
  have hc' : Continuous (fun z : E n => ‖z‖ ^ η) :=
    (Real.continuous_rpow_const hη0.le).comp continuous_norm
  refine ((ao_initial_radial_integrable (n := n) hd).add
    (ao_initial_radial_first (n := n) hd)).mono'
      (hc.mul hc').aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  have hr : ‖z‖ ^ η ≤ 1 + ‖z‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · exact (Real.rpow_le_one (norm_nonneg _) hz hη0.le).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz) hη1.le
      exact (by simpa only [Real.rpow_one] using hh : ‖z‖ ^ η ≤ ‖z‖).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _))]
  refine (mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)).trans_eq ?_
  change Real.exp (-d * ‖z‖ ^ 2) * (1 + ‖z‖) =
    Real.exp (-d * ‖z‖ ^ 2) + Real.exp (-d * ‖z‖ ^ 2) * ‖z‖
  ring
/-- Parabolic scaling of a real-order absolute moment of the Gaussian envelope. -/
 lemma ao_initial_rpow_moment {d : ℝ} (m : ℝ)
    (hi : Integrable (fun z : E n => Real.exp (-d * ‖z‖ ^ 2) * ‖z‖ ^ m))
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    Integrable (fun y => ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖ ^ m) ∧
      (∫ y : E n, ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖ ^ m) =
        (Real.sqrt t) ^ m * (∫ z : E n, Real.exp (-d * ‖z‖ ^ 2) * ‖z‖ ^ m) := by
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.2 ht
  let f : E n → ℝ := fun z => ao_initialEnvelope d t z * ‖z‖ ^ m
  let g : E n → ℝ := fun z => Real.exp (-d * ‖z‖ ^ 2) * ‖z‖ ^ m
  let a := t ^ (-(n : ℝ) / 2) * s ^ m
  have hres (z : E n) : f (s • z) = a * g z := by
    have hnrm : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hexp : -d * (s * ‖z‖) ^ 2 / t = -d * ‖z‖ ^ 2 := by
      rw [mul_pow]
      have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
      rw [hs2]
      field_simp [ht.ne']
    simp only [f, g, a, ao_initialEnvelope, hnrm]
    rw [hexp, Real.mul_rpow hs.le (norm_nonneg z)]
    ring
  have hig : Integrable (fun z : E n => f (s • z)) := by
    have h : Integrable (fun z => a * g z) volume := hi.const_mul a
    exact h.congr (ae_of_all _ fun z => (hres z).symm)
  have hif : Integrable f :=
    (integrable_comp_smul_iff (volume : Measure (E n)) f hs.ne').mp hig
  have hsc : (∫ z : E n, f (s • z)) = (s ^ n)⁻¹ * ∫ z : E n, f z := by
    simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure (E n)) f s (hR := hs.le)
  have hpow : s ^ n * t ^ (-(n : ℝ) / 2) = 1 := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht]
    have he : (1 / 2 : ℝ) * (n : ℝ) + -(n : ℝ) / 2 = 0 := by ring
    rw [he, Real.rpow_zero]
  refine ⟨hif.comp_sub_left ξ, ?_⟩
  calc
    _ = ∫ z : E n, f z := integral_sub_left_eq_self f volume ξ
    _ = s ^ n * (∫ z : E n, f (s • z)) := by
      rw [hsc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
    _ = s ^ n * (∫ z : E n, a * g z) := by
      exact congrArg (fun v : ℝ => s ^ n * v) (integral_congr_ae (ae_of_all _ hres))
    _ = (s ^ n * t ^ (-(n : ℝ) / 2)) * (s ^ m * ∫ z : E n, g z) := by
      rw [integral_const_mul]
      dsimp only [a]
      ring
    _ = _ := by rw [hpow, one_mul]
/-- The fractional absolute moment scales exactly as the half power of its order. -/
 lemma ao_initial_holder_moment {d η : ℝ} (hd : 0 < d)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ ξ : E n,
      Integrable (fun y => ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖ ^ η) ∧
      (∫ y : E n, ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖ ^ η) =
        M * t ^ (η / 2) := by
  let M := ∫ z : E n, Real.exp (-d * ‖z‖ ^ 2) * ‖z‖ ^ η
  refine ⟨M, integral_nonneg (fun _ =>
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), ?_⟩
  intro t ht ξ
  have h := ao_initial_rpow_moment (n := n) (d := d) η
    (ao_initial_radial_holder (n := n) hd hη0 hη1) ht ξ
  have he : (Real.sqrt t) ^ η = t ^ (η / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    have hmul : (1 / 2 : ℝ) * η = η / 2 := by ring
    rw [hmul]
  exact ⟨h.1, by rw [h.2, he]; exact mul_comm _ _⟩
/-- Quantitative local initial convergence for Hölder inputs. The matrix
difference contributes a first moment and the weight difference a fractional moment. -/
 lemma ao_initial_holder_chart_error (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → HolderFinite Ω η f →
      ∀ ξ ∈ ao_workSet A i,
        ‖chartApprox (A.chart i) (a i) (A.cutoff i) t f ξ -
          chartCoordinateInput (A.chart i) (A.cutoff i) f ξ‖ ≤
          K * t ^ (η / 2) * holderNorm Ω η f := by
  let c := A.chart i
  let D := modelDomain k c.boundary
  obtain ⟨C, d, hC, hd, hmodel⟩ := ao_initial_model_bounds hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper
  obtain ⟨M₀, M₁, hM₀, hM₁, hmom⟩ := ao_initial_moments (n := n) hd
  obtain ⟨Mη, hMη, hmomη⟩ := ao_initial_holder_moment (n := n) hd hη0 hη1
  obtain ⟨J, hJ, hmod⟩ := ao_holder_weight hΩ A i hη0 hη1
  obtain ⟨L, hL, hLip⟩ := extended_principal_lipschitz c (a i)
  let K := C * J * Mη + C * L * M₁
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro t ht f hf hfin ξ hξ
  let H := holderNorm Ω η f
  let w := chartCoordinateInput c (A.cutoff i) f
  obtain ⟨hH, hwb, hinc⟩ := hmod f hf hfin
  let U : E n → ℝ := fun y => ao_initialEnvelope d t (ξ - y)
  let V : E n → ℝ := fun y => U y * ‖ξ - y‖
  let W : E n → ℝ := fun y => U y * ‖ξ - y‖ ^ η
  let G : E n → ℝ := fun y => modelGaussian k c.boundary ((a i).matrix y) t ξ y
  let F : E n → ℝ := fun y => modelGaussian k c.boundary ((a i).matrix ξ) t ξ y
  obtain ⟨hUi, hVi, hU, hV⟩ := hmom t ht.1 ξ
  obtain ⟨hWi, hW⟩ := hmomη t ht.1 ξ
  let P := C * J * H
  let Q := C * L * H
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hC.le hJ) hH
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hC.le hL) hH
  have hmajor (y : E n) (hy : y ∈ D) :
      ‖G y * w y - w ξ * F y‖ ≤ P * W y + Q * V y := by
    obtain ⟨hg, hdif⟩ := hmodel ((a i).matrix y) ((a i).matrix ξ)
      ((a i).elliptic y) ((a i).elliptic ξ) t ht.1 ξ hξ.2 y hy
    have hg' : ‖G y‖ ≤ C * U y := hg
    have hu0 : 0 ≤ U y := ao_initialEnvelope_nonneg _ ht.1 _
    have hdif' : ‖G y - F y‖ ≤ C * L * ‖ξ - y‖ * U y := by
      calc
        _ ≤ C * ‖(a i).matrix y - (a i).matrix ξ‖ * U y := hdif
        _ ≤ C * (L * ‖y - ξ‖) * U y := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLip y ξ) hC.le) hu0
        _ = _ := by rw [norm_sub_rev y ξ]; ring
    have heq : G y * w y - w ξ * F y =
        G y * (w y - w ξ) + (G y - F y) * w ξ := by ring
    rw [heq]
    calc
      _ ≤ ‖G y * (w y - w ξ)‖ + ‖(G y - F y) * w ξ‖ := norm_add_le _ _
      _ ≤ (C * U y) * (J * H * ‖ξ - y‖ ^ η) +
          (C * L * ‖ξ - y‖ * U y) * H := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul hg' (hinc ξ hξ y hy) (norm_nonneg _) (mul_nonneg hC.le hu0))
          (mul_le_mul hdif' (hwb ξ hξ.2) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hC.le hL) (norm_nonneg _)) hu0))
      _ = _ := by dsimp only [P, Q, W, V]; ring
  have hgi : IntegrableOn (fun y => G y * w y) D volume :=
    chartApprox_integrable hn hΩ A a i ht.1 hf ξ
  obtain ⟨hfi, hfm⟩ := modelGaussian_mass hn k c.boundary (a i).lower_pos
    (a i).lower_le_upper ((a i).elliptic ξ) (fun hb => (a i).normal_block hb ξ) ht.1 ξ
  have hwi : IntegrableOn (fun y => w ξ * F y) D volume := hfi.const_mul (w ξ)
  have hmass : (∫ y in D, w ξ * F y) = w ξ := by
    rw [integral_const_mul]
    change (∫ y in D, F y) = 1 at hfm
    rw [hfm, mul_one]
  have hMi : Integrable (fun y => P * W y + Q * V y) volume :=
    (hWi.const_mul P).add (hVi.const_mul Q)
  have hM0 (y : E n) : 0 ≤ P * W y + Q * V y :=
    add_nonneg (mul_nonneg hP (mul_nonneg (ao_initialEnvelope_nonneg _ ht.1 _)
      (Real.rpow_nonneg (norm_nonneg _) _)))
      (mul_nonneg hQ (mul_nonneg (ao_initialEnvelope_nonneg _ ht.1 _) (norm_nonneg _)))
  have hsqrt : Real.sqrt t ≤ t ^ (η / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith only [hη1])
  change ‖(∫ y in D, G y * w y) - w ξ‖ ≤ K * t ^ (η / 2) * H
  rw [← hmass, ← integral_sub hgi hwi]
  calc
    _ ≤ ∫ y in D, P * W y + Q * V y :=
      norm_integral_le_of_norm_le hMi.integrableOn
        (ae_restrict_of_forall_mem (ao_model_measurable k c.boundary) hmajor)
    _ ≤ ∫ y : E n, P * W y + Q * V y :=
      setIntegral_le_integral hMi (ae_of_all _ hM0)
    _ = P * (Mη * t ^ (η / 2)) + Q * (M₁ * Real.sqrt t) := by
      rw [integral_add (hWi.const_mul P) (hVi.const_mul Q),
        integral_const_mul, integral_const_mul]
      change (∫ y : E n, W y) = Mη * t ^ (η / 2) at hW
      change (∫ y : E n, V y) = M₁ * Real.sqrt t at hV
      rw [hW, hV]
    _ ≤ P * (Mη * t ^ (η / 2)) + Q * (M₁ * t ^ (η / 2)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsqrt hM₁) hQ) _
    _ = _ := by dsimp only [P, Q, K]; ring
/-- Quantitative initial trace of the patched operator, with a constant
independent of the Hölder input and of the positive time below one. -/
theorem approxOp_holder_initial_estimate (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → HolderFinite Ω η f →
        supNorm Ω (fun x => approxOp A a t f x - f x) ≤
          C * t ^ (η / 2) * holderNorm Ω η f := by
  classical
  have hex (i : Fin A.count) := ao_initial_holder_chart_error hn hΩ A a i hη0 hη1
  choose K hK hlocal using hex
  let C := 1 + ∑ i : Fin A.count, K i
  have hsum : 0 ≤ ∑ i : Fin A.count, K i := Finset.sum_nonneg (fun i _ => hK i)
  have hC : 0 < C := by dsimp only [C]; linarith only [hsum]
  refine ⟨C, hC, ?_⟩
  intro t ht f hf hfin
  let H := holderNorm Ω η f
  have hF : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hH : 0 ≤ H := add_nonneg hF (le_csSup hfin (Set.mem_insert 0 _))
  have hp : 0 ≤ t ^ (η / 2) := Real.rpow_nonneg ht.1.le _
  apply ao_sup_le (mul_nonneg (mul_nonneg hC.le hp) hH)
  intro x hx
  have hterm (i : Fin A.count) :
      ‖A.cutoff i x * (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x -
        A.cutoff i x * f x)‖ ≤ K i * t ^ (η / 2) * H := by
    by_cases hχ : A.cutoff i x = 0
    · rw [hχ, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (hK i) hp) hH
    · obtain ⟨hxK, hxw⟩ := ao_initial_eval A i hx hχ f
      have hh := hlocal i t ht f hf hfin ((A.chart i).toChart x) hxK
      rw [hxw] at hh
      rw [norm_mul]
      exact (mul_le_mul (ao_cutoff_unit A i hx) hh (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  have hpart : (∑ i : Fin A.count, (A.cutoff i x) ^ 2 * f x) = f x := by
    rw [← Finset.sum_mul, A.square_partition x hx, one_mul]
  have he : approxOp A a t f x - f x =
      ∑ i : Fin A.count,
        A.cutoff i x * (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x -
          A.cutoff i x * f x) := by
    unfold approxOp
    calc
      _ = (∑ i : Fin A.count,
          A.cutoff i x * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x) -
            (∑ i : Fin A.count, (A.cutoff i x) ^ 2 * f x) := by rw [hpart]
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  change ‖approxOp A a t f x - f x‖ ≤ C * t ^ (η / 2) * H
  rw [he]
  calc
    _ ≤ ∑ i : Fin A.count,
        ‖A.cutoff i x * (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x -
          A.cutoff i x * f x)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin A.count, K i * t ^ (η / 2) * H :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i : Fin A.count, K i) * t ^ (η / 2) * H := by rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp) hH
/-- The unpatched chart integral is jointly smooth on the positive-time locus. -/
theorem chartApprox_joint_contDiff (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => chartApprox (A.chart i) (a i) (A.cutoff i) q.1 f q.2)
      (Ioi 0 ×ˢ univ) :=
  ao_chart_smooth A a i hf
/-- Continuous weighted kernels are integrable on the compact source. -/
 lemma ao_residual_integrable {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set (E n)} (hK : IsCompact K) {w : E n → ℝ} (hw : ContinuousOn w K)
    {F : (ℝ × E n) × E n → V}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : E n) :
    IntegrableOn (fun y => w y • F ((t, x), y)) K := by
  have hc : Continuous (fun y : E n => ((t, x), y)) :=
    continuous_const.prodMk continuous_id
  exact (hw.smul (hF.continuousOn.comp hc.continuousOn
    (fun _ _ => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩))).integrableOn_compact hK
/-- A fixed continuous linear functional commutes with the compact weighted integral. -/
 lemma ao_residual_map_integral {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {K : Set (E n)} (hK : IsCompact K) {w : E n → ℝ} (hw : ContinuousOn w K)
    {F : (ℝ × E n) × E n → V}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : E n) (L : V →L[ℝ] ℝ) :
    L (ao_jetIntegral K w F t x) = ∫ y in K, w y • L (F ((t, x), y)) := by
  have hi := ao_residual_integrable hK hw hF ht x
  unfold ao_jetIntegral
  calc
    _ = ∫ y in K, L (w y • F ((t, x), y)) := (L.integral_comp_comm hi).symm
    _ = _ := by
      apply setIntegral_congr_fun hK.isClosed.measurableSet
      intro y _
      exact map_smul L (w y) (F ((t, x), y))
/-- The coordinate residual follows by differentiating the compact weighted
integral and applying the frozen heat equation at each source. -/
theorem chartApprox_residual_identity (hn : 0 < n) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    let c := A.chart i
    let g := fun s => chartApprox c (a i) (A.cutoff i) s f
    deriv (fun s => g s ξ) t -
      ((∑ j, ∑ l, chartA c ξ j l *
        fderiv ℝ (fderiv ℝ (g t)) ξ (coordBasis n j) (coordBasis n l)) +
        ∑ j, chartB c ξ j * fderiv ℝ (g t) ξ (coordBasis n j)) =
      ∫ y in modelDomain k c.boundary,
        ((∑ j, ∑ l, ((a i).matrix y j l - chartA c ξ j l) *
          fderiv ℝ (fderiv ℝ (fun z => chartKernel c (a i) t z y)) ξ
            (coordBasis n j) (coordBasis n l)) -
          ∑ j, chartB c ξ j *
            fderiv ℝ (fun z => chartKernel c (a i) t z y) ξ (coordBasis n j)) *
          chartCoordinateInput c (A.cutoff i) f y := by
  classical
  dsimp only
  let c := A.chart i
  let K := ao_workSet A i
  let w := chartCoordinateInput c (A.cutoff i) f
  let g := fun s => chartApprox c (a i) (A.cutoff i) s f
  let F : (ℝ × E n) × E n → ℝ := fun p => chartKernel c (a i) p.1.1 p.1.2 p.2
  let J := ao_spacePartial F
  let H := ao_spacePartial J
  let T := ao_timePartial F
  have hK : IsCompact K := ao_workSet_compact A i
  have hw : ContinuousOn w K := ao_workInput_cont A i hf
  have hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := ao_kernel_smooth c (a i)
  have hJ : ContDiffOn ℝ ∞ J
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := ao_spacePartial_smooth hF
  have hH : ContDiffOn ℝ ∞ H
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := ao_spacePartial_smooth hJ
  have hT : ContDiffOn ℝ ∞ T
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := ao_timePartial_smooth hF
  have h0 (s : ℝ) (z : E n) : g s z = ao_jetIntegral K w F s z :=
    ao_chart_restrict A a i s f z
  have h1 (z : E n) : fderiv ℝ (g t) z = ao_jetIntegral K w J t z := by
    rw [funext (h0 t)]
    exact (ao_jetIntegral_space_deriv hK hw hF ht z).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (g t)) ξ = ao_jetIntegral K w H t ξ := by
    rw [funext h1]
    exact (ao_jetIntegral_space_deriv hK hw hJ ht ξ).fderiv
  have ht' : deriv (fun s => g s ξ) t = ao_jetIntegral K w T t ξ := by
    rw [funext (fun s => h0 s ξ)]
    exact (ao_jetIntegral_time_deriv hK hw hF ht ξ).deriv
  have hJ' (z y : E n) : J ((t, z), y) =
      fderiv ℝ (fun v => chartKernel c (a i) t v y) z :=
    ao_spacePartial_eq_fderiv hF ht z y
  have hH' (y : E n) : H ((t, ξ), y) =
      fderiv ℝ (fderiv ℝ (fun v => chartKernel c (a i) t v y)) ξ := by
    change ao_spacePartial J ((t, ξ), y) = _
    rw [ao_spacePartial_eq_fderiv hJ ht ξ y, funext (fun z => hJ' z y)]
  have hheat (y : E n) : T ((t, ξ), y) =
      ∑ j, ∑ l, (a i).matrix y j l * H ((t, ξ), y) (coordBasis n j) (coordBasis n l) := by
    change ao_timePartial F ((t, ξ), y) = _
    rw [← (ao_timePartial_hasDerivAt hF ht ξ y).deriv, hH' y]
    exact modelGaussian_heat_equation hn k c.boundary (a i).lower_pos
      (a i).lower_le_upper ((a i).elliptic y) (fun hb => (a i).normal_block hb y) ht ξ y
  let LA : (E n →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    ∑ j : Fin n, ∑ l : Fin n, chartA c ξ j l •
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis n l)).comp
        (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (coordBasis n j)))
  let LB : (E n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin n, chartB c ξ j • ContinuousLinearMap.apply ℝ ℝ (coordBasis n j)
  have hLA (v : E n →L[ℝ] (E n →L[ℝ] ℝ)) :
      LA v = ∑ j, ∑ l, chartA c ξ j l * v (coordBasis n j) (coordBasis n l) := by
    simp [LA, 
      ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hLB (v : E n →L[ℝ] ℝ) : LB v = ∑ j, chartB c ξ j * v (coordBasis n j) := by
    simp [LB, smul_eq_mul]
  let R : E n → ℝ := fun y =>
    ((∑ j, ∑ l, ((a i).matrix y j l - chartA c ξ j l) *
      fderiv ℝ (fderiv ℝ (fun z => chartKernel c (a i) t z y)) ξ
        (coordBasis n j) (coordBasis n l)) -
      ∑ j, chartB c ξ j *
        fderiv ℝ (fun z => chartKernel c (a i) t z y) ξ (coordBasis n j)) * w y
  have hrestrict : (∫ y in modelDomain k c.boundary, R y) = ∫ y in K, R y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (ao_model_measurable k c.boundary) inter_subset_right
    intro y hy
    dsimp only [R, w]
    rw [ao_workInput_zero A i f hy.1 hy.2, mul_zero]
  change deriv (fun s => g s ξ) t -
    ((∑ j, ∑ l, chartA c ξ j l *
      fderiv ℝ (fderiv ℝ (g t)) ξ (coordBasis n j) (coordBasis n l)) +
      ∑ j, chartB c ξ j * fderiv ℝ (g t) ξ (coordBasis n j)) =
    ∫ y in modelDomain k c.boundary, R y
  rw [← hLA (fderiv ℝ (fderiv ℝ (g t)) ξ), ← hLB (fderiv ℝ (g t) ξ),
    ht', h2, h1 ξ, hrestrict,
    ao_residual_map_integral hK hw hH ht ξ LA,
    ao_residual_map_integral hK hw hJ ht ξ LB]
  have hIA : IntegrableOn (fun y => w y • LA (H ((t, ξ), y))) K :=
    ao_residual_integrable hK hw (LA.contDiff.comp_contDiffOn hH) ht ξ
  have hIB : IntegrableOn (fun y => w y • LB (J ((t, ξ), y))) K :=
    ao_residual_integrable hK hw (LB.contDiff.comp_contDiffOn hJ) ht ξ
  have hIT := ao_residual_integrable hK hw hT ht ξ
  unfold ao_jetIntegral
  rw [← integral_add hIA hIB]
  have hIAB : IntegrableOn
      (fun y => w y • LA (H ((t, ξ), y)) + w y • LB (J ((t, ξ), y))) K :=
    hIA.add hIB
  calc
    _ = ∫ y in K, w y • T ((t, ξ), y) -
        (w y • LA (H ((t, ξ), y)) + w y • LB (J ((t, ξ), y))) :=
      (integral_sub hIT hIAB).symm
    _ = _ := by
      apply setIntegral_congr_fun hK.isClosed.measurableSet
      intro y _
      change w y • T ((t, ξ), y) - (w y • LA (H ((t, ξ), y)) +
        w y • LB (J ((t, ξ), y))) = R y
      rw [hheat y, hLA, hLB, hH' y, hJ' ξ y]
      dsimp only [R]
      simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      ring
/-- The coordinate residual has the first-moment gain on each buffered support.
The same bound controls the lower spatial jets needed by the cutoff commutators. -/
theorem chartApprox_residual_support_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, x ∈ tsupport (A.cutoff i) →
        (let c := A.chart i
         let ξ := c.toChart x
         ‖∫ y in modelDomain k c.boundary,
           ((∑ j, ∑ l, ((a i).matrix y j l - chartA c ξ j l) *
             fderiv ℝ (fderiv ℝ (fun z => chartKernel c (a i) t z y)) ξ
               (coordBasis n j) (coordBasis n l)) -
             ∑ j, chartB c ξ j *
               fderiv ℝ (fun z => chartKernel c (a i) t z y) ξ (coordBasis n j)) *
               chartCoordinateInput c (A.cutoff i) f y‖ ≤
           C * t ^ (-(1 : ℝ) / 2) * supNorm Ω f) ∧
        ‖pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x‖ ≤
          C * t ^ (-(1 : ℝ) / 2) * supNorm Ω f ∧
        ‖fderiv ℝ (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f) x‖ ≤
          C * t ^ (-(1 : ℝ) / 2) * supNorm Ω f := by
  classical
  let c := A.chart i
  let χ := A.cutoff i
  obtain ⟨G, d, hG, hd, hmajor⟩ := ao_spatial_model_majorants hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper
  obtain ⟨B, hB, hweight⟩ := ao_input_weight_bound hΩ A i
  obtain ⟨M₀, M₁, hM₀, hM₁, hmom⟩ := ao_initial_moments (n := n) hd
  obtain ⟨L, hL, hLip⟩ := extended_principal_lipschitz c (a i)
  obtain ⟨J, hJ, hAtlas⟩ := atlas_coeff_bounds A 0
  obtain ⟨P, hP, _, hchart⟩ := ao_spatial_chart_constants hΩ A i
  obtain ⟨S, hS, hsp⟩ := ao_coordinate_spatial_bounds hn hΩ A a i
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  let U₀ := (n : ℝ) * (n : ℝ) * L * G
  let V₀ := (n : ℝ) * J * G
  have hU₀ : 0 ≤ U₀ := by dsimp only [U₀]; positivity
  have hV₀ : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  let R₀ := B * (U₀ * M₁ + V₀ * M₀)
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  let C := R₀ + S + S * P
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t ht f hf x hx hs
  obtain ⟨z, hz, hzx⟩ := A.cutoff_working i hs
  have hzQ : z ∈ coordBox n c.radius := fun j => (hz j).trans (A.workRadius_lt i)
  have hzW : z ∈ closedCoordBox n (A.workRadius i) := fun j => (hz j).le
  have hxt : x ∈ c.target := A.cutoff_support i hs
  let ξ := c.toChart x
  have hξz : ξ = z := by dsimp only [ξ]; rw [← hzx, c.left_inv z hzQ]
  have hξW : ξ ∈ closedCoordBox n (A.workRadius i) := by rwa [hξz]
  have hξ : ξ ∈ modelDomain k c.boundary := by
    rw [hξz]
    by_cases hb : c.boundary = true
    · rw [modelDomain, if_pos hb, coordinateHalfSpace]
      change 0 ≤ z k
      by_cases hxΩ : x ∈ Ω
      · exact ((c.boundary_domain hb z hzQ).mp (by rwa [hzx])).le
      · have hfr : x ∈ frontier Ω := ⟨hx, fun hh => hxΩ (interior_subset hh)⟩
        exact le_of_eq ((c.boundary_frontier hb z hzQ).mp (by rwa [hzx])).symm
    · simp [modelDomain, hb]
  obtain ⟨hN, hw⟩ := hweight f hf
  let N := supNorm Ω f
  let T := t ^ (-(1 : ℝ) / 2)
  let T₂ := t ^ (-(1 : ℝ))
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hT₂ : 0 ≤ T₂ := Real.rpow_nonneg ht.1.le _
  have hTone : 1 ≤ T := by
    simpa only [T, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num : -(1 : ℝ) / 2 ≤ 0)
  let D := modelDomain k c.boundary
  let w := chartCoordinateInput c χ f
  let U : E n → ℝ := fun y => ao_initialEnvelope d t (ξ - y)
  let V : E n → ℝ := fun y => U y * ‖ξ - y‖
  let K := ao_workSet A i
  let H (y : E n) : Scalar n := fun v => chartKernel c (a i) t v y
  let R (y : E n) :=
    (∑ j : Fin n, ∑ l : Fin n, ((a i).matrix y j l - chartA c ξ j l) *
      fderiv ℝ (fderiv ℝ (H y)) ξ (coordBasis n j) (coordBasis n l)) -
      ∑ j : Fin n, chartB c ξ j * fderiv ℝ (H y) ξ (coordBasis n j)
  have hU (y : E n) : 0 ≤ U y := ao_initialEnvelope_nonneg d ht.1 _
  have hV (y : E n) : 0 ≤ V y := mul_nonneg (hU y) (norm_nonneg _)
  have hbvec : ‖chartB c ξ‖ ≤ J := by
    have hh := (hAtlas i ξ hξW).2.2.2.1
    rw [norm_iteratedFDeriv_zero] at hh
    exact hh
  have hbentry (j : Fin n) : ‖chartB c ξ j‖ ≤ J :=
    (norm_le_pi_norm (chartB c ξ) j).trans hbvec
  have he (j : Fin n) : ‖coordBasis n j‖ = 1 := by simp [coordBasis]
  have hpoint (y : E n) (hy : y ∈ K) :
      ‖R y‖ ≤ U₀ * T₂ * V y + V₀ * T * U y := by
    have h1 := hmajor ((a i).matrix y) ((a i).elliptic y) t ht.1 ξ hξ y hy.2
      1 (by decide)
    have h2 := hmajor ((a i).matrix y) ((a i).elliptic y) t ht.1 ξ hξ y hy.2
      2 (by decide)
    have h1' : ‖fderiv ℝ (H y) ξ‖ ≤ G * T * U y := by
      rw [norm_iteratedFDeriv_one] at h1
      have hsimpa := h1
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [Nat.cast_one] at hsimpa ⊢; exact hsimpa)
    have h2' : ‖fderiv ℝ (fderiv ℝ (H y)) ξ‖ ≤ G * T₂ * U y := by
      rw [ao_spatial_norm_two] at h2
      have hp : -((2 : ℕ) : ℝ) / 2 = -(1 : ℝ) := by norm_num
      rw [hp] at h2
      exact h2
    have hAentry (j l : Fin n) :
        ‖(a i).matrix y j l - chartA c ξ j l‖ ≤ L * ‖ξ - y‖ := by
      rw [← (a i).agrees hξW]
      change ‖((a i).matrix y - (a i).matrix ξ) j l‖ ≤ _
      exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans
        (by rw [norm_sub_rev ξ y]; exact hLip y ξ)
    have hfirst (j : Fin n) : ‖fderiv ℝ (H y) ξ (coordBasis n j)‖ ≤ G * T * U y := by
      have hh := (fderiv ℝ (H y) ξ).le_opNorm (coordBasis n j)
      rw [he j, mul_one] at hh
      exact hh.trans h1'
    have hsecond (j l : Fin n) :
        ‖fderiv ℝ (fderiv ℝ (H y)) ξ (coordBasis n j) (coordBasis n l)‖ ≤
          G * T₂ * U y := by
      have hh := (fderiv ℝ (fderiv ℝ (H y)) ξ).le_opNorm₂
        (coordBasis n j) (coordBasis n l)
      rw [he j, he l, mul_one, mul_one] at hh
      exact hh.trans h2'
    have hA : ‖∑ j : Fin n, ∑ l : Fin n, ((a i).matrix y j l - chartA c ξ j l) *
        fderiv ℝ (fderiv ℝ (H y)) ξ (coordBasis n j) (coordBasis n l)‖ ≤
        U₀ * T₂ * V y := by
      calc
        _ ≤ ∑ j : Fin n, ‖∑ l : Fin n, ((a i).matrix y j l - chartA c ξ j l) *
            fderiv ℝ (fderiv ℝ (H y)) ξ (coordBasis n j) (coordBasis n l)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ j : Fin n, ∑ _l : Fin n, (L * ‖ξ - y‖) * (G * T₂ * U y) := by
          apply Finset.sum_le_sum
          intro j _
          refine (norm_sum_le _ _).trans ?_
          apply Finset.sum_le_sum
          intro l _
          rw [norm_mul]
          exact mul_le_mul (hAentry j l) (hsecond j l) (norm_nonneg _)
            (mul_nonneg hL (norm_nonneg _))
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [U₀, V]
          ring
    have hB' : ‖∑ j : Fin n, chartB c ξ j *
        fderiv ℝ (H y) ξ (coordBasis n j)‖ ≤ V₀ * T * U y := by
      calc
        _ ≤ ∑ j : Fin n, ‖chartB c ξ j * fderiv ℝ (H y) ξ (coordBasis n j)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, J * (G * T * U y) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          exact mul_le_mul (hbentry j) (hfirst j) (norm_nonneg _) hJ0
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [V₀]
          ring
    exact (norm_sub_le _ _).trans (add_le_add hA hB')
  let A₀ := B * N * (U₀ * T₂)
  let B₀ := B * N * (V₀ * T)
  have hA₀ : 0 ≤ A₀ := mul_nonneg (mul_nonneg hB hN) (mul_nonneg hU₀ hT₂)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (mul_nonneg hB hN) (mul_nonneg hV₀ hT)
  have hbound (y : E n) (hy : y ∈ D) :
      ‖R y * w y‖ ≤ A₀ * V y + B₀ * U y := by
    by_cases hyK : y ∈ K
    · rw [norm_mul]
      calc
        _ ≤ (U₀ * T₂ * V y + V₀ * T * U y) * (B * N) :=
          mul_le_mul (hpoint y hyK) (hw y hyK) (norm_nonneg _)
            (add_nonneg (mul_nonneg (mul_nonneg hU₀ hT₂) (hV y))
              (mul_nonneg (mul_nonneg hV₀ hT) (hU y)))
        _ = _ := by dsimp only [A₀, B₀]; ring
    · have hw0 : w y = 0 := ao_workInput_zero A i f hy hyK
      rw [hw0, mul_zero, norm_zero]
      exact add_nonneg (mul_nonneg hA₀ (hV y)) (mul_nonneg hB₀ (hU y))
  obtain ⟨hUi, hVi, hmU, hmV⟩ := hmom t ht.1 ξ
  have hMi : Integrable (fun y => A₀ * V y + B₀ * U y) volume :=
    (hVi.const_mul A₀).add (hUi.const_mul B₀)
  have hscale : T₂ * Real.sqrt t = T := by
    dsimp only [T₂, T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht.1]
    (congr 1; ring)
  have hres : ‖∫ y in D, R y * w y‖ ≤ R₀ * T * N := by
    calc
      _ ≤ ∫ y in D, A₀ * V y + B₀ * U y :=
        norm_integral_le_of_norm_le hMi.integrableOn
          (ae_restrict_of_forall_mem (ao_model_measurable k c.boundary) hbound)
      _ ≤ ∫ y : E n, A₀ * V y + B₀ * U y :=
        setIntegral_le_integral hMi (ae_of_all _ fun y =>
          add_nonneg (mul_nonneg hA₀ (hV y)) (mul_nonneg hB₀ (hU y)))
      _ = A₀ * (M₁ * Real.sqrt t) + B₀ * M₀ := by
        rw [integral_add (hVi.const_mul A₀) (hUi.const_mul B₀),
          integral_const_mul, integral_const_mul]
        change (∫ y : E n, U y) = M₀ at hmU
        change (∫ y : E n, V y) = M₁ * Real.sqrt t at hmV
        rw [hmU, hmV]
      _ = B * N * (U₀ * M₁ * (T₂ * Real.sqrt t) + V₀ * M₀ * T) := by
        dsimp only [A₀, B₀]
        ring
      _ = _ := by rw [hscale]; dsimp only [R₀]; ring
  let g := chartApprox c (a i) χ t f
  have hg0 : ‖g ξ‖ ≤ S * N := by
    have hh := hsp t ht.1 f hf ξ hξ 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hh
    simpa using hh
  have hg1 : ‖fderiv ℝ g ξ‖ ≤ S * T * N := by
    have hh := hsp t ht.1 f hf ξ hξ 1 (by decide)
    rw [norm_iteratedFDeriv_one] at hh
    simpa only [Nat.cast_one] using hh
  have hto : ‖fderiv ℝ c.toChart x‖ ≤ P := by
    rw [← hzx]
    have hh := hchart 1 (by decide) z hzW
    rw [norm_iteratedFDeriv_one] at hh
    exact hh
  have hg : ContDiff ℝ ∞ g := ao_chart_slice A a i hf ht.1
  have htd : DifferentiableAt ℝ c.toChart x :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds hxt)).differentiableAt (by simp)
  have hfd : fderiv ℝ (pulledChartApprox c (a i) χ t f) x =
      (fderiv ℝ g ξ).comp (fderiv ℝ c.toChart x) :=
    ((hg.differentiable (by simp) ξ).hasFDerivAt.comp x htd.hasFDerivAt).fderiv
  have hgrad : ‖fderiv ℝ (pulledChartApprox c (a i) χ t f) x‖ ≤ S * P * T * N := by
    rw [hfd]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hg1 hto (norm_nonneg _) (mul_nonneg (mul_nonneg hS hT) hN))).trans_eq
      (by ring)
  have hval : ‖g ξ‖ ≤ S * T * N := hg0.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTone hS) hN)
  have hmul {b : ℝ} (hb : b ≤ C) : b * T * N ≤ C * T * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hT) hN
  refine ⟨hres.trans (hmul ?_), hval.trans (hmul ?_), hgrad.trans (hmul ?_)⟩
  · dsimp only [C]
    linarith only [hS, mul_nonneg hS hP0]
  · dsimp only [C]
    linarith only [hR₀, mul_nonneg hS hP0]
  · dsimp only [C]
    linarith only [hR₀, hS]
/-- The coordinate weight estimate also holds at the Lipschitz endpoint. -/
 lemma ao_cancel_holder_weight (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k) (i : Fin A.count)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      HolderFinite Ω η f →
      0 ≤ holderNorm Ω η f ∧
      (∀ y ∈ modelDomain k (A.chart i).boundary,
        ‖chartCoordinateInput (A.chart i) (A.cutoff i) f y‖ ≤ holderNorm Ω η f) ∧
      ∀ ξ ∈ ao_workSet A i, ∀ y ∈ modelDomain k (A.chart i).boundary,
        ‖chartCoordinateInput (A.chart i) (A.cutoff i) f y -
          chartCoordinateInput (A.chart i) (A.cutoff i) f ξ‖ ≤
          J * holderNorm Ω η f * ‖ξ - y‖ ^ η := by
  let c := A.chart i
  let R := (A.workRadius i + c.radius) / 2
  have hRlo : A.workRadius i < R := by
    dsimp only [R, c]
    linarith only [A.workRadius_lt i]
  have hRhi : R < c.radius := by
    dsimp only [R, c]
    linarith only [A.workRadius_lt i]
  have hR : 0 < R := (A.workRadius_pos i).trans hRlo
  have hsub : closedCoordBox n R ⊆ coordBox n c.radius :=
    closedCoordBox_subset_coordBox hR.le hRhi
  obtain ⟨L, hL, hLip⟩ := ao_buffered_lipschitz hR.le hRhi c.smooth_of
  have hχs : ContDiffOn ℝ ∞ (fun z => A.cutoff i (c.ofChart z))
      (coordBox n c.radius) :=
    (A.cutoff_smooth i).comp_contDiffOn c.smooth_of
  obtain ⟨M, hM, hχLip⟩ := ao_buffered_lipschitz hR.le hRhi hχs
  let δ := min 1 (R - A.workRadius i)
  have hδ : 0 < δ := lt_min one_pos (sub_pos.mpr hRlo)
  have hδp : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  let J := L ^ η + M + 2 / δ ^ η
  have hLη : 0 ≤ L ^ η := Real.rpow_nonneg hL _
  have hfar0 : 0 ≤ 2 / δ ^ η := div_nonneg (by norm_num) hδp.le
  have hJ : 0 ≤ J := add_nonneg (add_nonneg hLη hM) hfar0
  refine ⟨J, hJ, ?_⟩
  intro f hf hfin
  let H := holderNorm Ω η f
  let w := chartCoordinateInput c (A.cutoff i) f
  obtain ⟨N, hN⟩ := (compact_closure hΩ).exists_bound_of_continuousOn hf
  have hb : ValuesBounded Ω f := by
    refine ⟨max 0 N, ?_⟩
    intro v hv
    change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖f x‖} at hv
    rcases Set.mem_insert_iff.mp hv with he | he
    · rw [he]
      exact le_max_left _ _
    · obtain ⟨x, hx, rfl⟩ := he
      exact (hN x hx).trans (le_max_right _ _)
  have hF0 : 0 ≤ supNorm Ω f := le_csSup hb (Set.mem_insert 0 _)
  have hS0 : 0 ≤ holderSeminorm Ω η f := le_csSup hfin (Set.mem_insert 0 _)
  have hH : 0 ≤ H := add_nonneg hF0 hS0
  have hval (x : E n) (hx : x ∈ closure Ω) : ‖f x‖ ≤ H :=
    (le_csSup hb (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)).trans
      (le_add_of_nonneg_right hS0)
  have hinc (x y : E n) (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ η :=
    (ao_holder_increment hfin hx hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hF0)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hwb (y : E n) (hy : y ∈ modelDomain k c.boundary) : ‖w y‖ ≤ H := by
    by_cases hyQ : y ∈ coordBox n c.radius
    · have hyc := ao_source_mem_closure c hyQ hy
      dsimp only [w]
      rw [chartCoordinateInput, if_pos hyQ, norm_mul]
      exact (mul_le_mul (ao_cutoff_unit A i hyc) (hval _ hyc)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · dsimp only [w]
      rw [chartCoordinateInput, if_neg hyQ, norm_zero]
      exact hH
  refine ⟨hH, hwb, ?_⟩
  intro ξ hξ y hy
  have hξR : ξ ∈ closedCoordBox n R := fun j => (hξ.1 j).trans hRlo.le
  by_cases hnear : ‖ξ - y‖ < δ
  · have hyR : y ∈ closedCoordBox n R := by
      intro j
      have hj : |ξ j - y j| ≤ ‖ξ - y‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (ξ - y) j
      have hrad := hnear.trans_le (min_le_right 1 (R - A.workRadius i))
      calc
        |y j| = |(y j - ξ j) + ξ j| := by rw [sub_add_cancel]
        _ ≤ |y j - ξ j| + |ξ j| := abs_add_le _ _
        _ ≤ ‖ξ - y‖ + A.workRadius i := by
          rw [abs_sub_comm (y j) (ξ j)]
          exact add_le_add hj (hξ.1 j)
        _ ≤ R := by linarith only [hrad]
    have hyc := ao_source_mem_closure c (hsub hyR) hy
    have hξc := ao_source_mem_closure c (hsub hξR) hξ.2
    have hdist := hLip y hyR ξ hξR
    have hcut := hχLip y hyR ξ hξR
    rw [norm_sub_rev y ξ] at hdist hcut
    have hpow : ‖c.ofChart y - c.ofChart ξ‖ ^ η ≤ L ^ η * ‖ξ - y‖ ^ η := by
      rw [← Real.mul_rpow hL (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hdist hη0.le
    have hrpow : ‖ξ - y‖ ≤ ‖ξ - y‖ ^ η := by
      have hh := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (ξ - y))
        (hnear.le.trans (min_le_left 1 (R - A.workRadius i))) hη0.le hη1
      simpa only [Real.rpow_one] using hh
    have hfinc : ‖f (c.ofChart y) - f (c.ofChart ξ)‖ ≤
        H * (L ^ η * ‖ξ - y‖ ^ η) :=
      (hinc _ _ hyc hξc).trans (mul_le_mul_of_nonneg_left hpow hH)
    change ‖w y - w ξ‖ ≤ J * H * ‖ξ - y‖ ^ η
    dsimp only [w]
    rw [chartCoordinateInput, if_pos (hsub hyR), chartCoordinateInput, if_pos (hsub hξR)]
    let u := A.cutoff i (c.ofChart y)
    let v := A.cutoff i (c.ofChart ξ)
    let p := f (c.ofChart y)
    let q := f (c.ofChart ξ)
    change ‖u * p - v * q‖ ≤ _
    have he : u * p - v * q = u * (p - q) + (u - v) * q := by ring
    rw [he]
    calc
      _ ≤ ‖u * (p - q)‖ + ‖(u - v) * q‖ := norm_add_le _ _
      _ ≤ 1 * (H * (L ^ η * ‖ξ - y‖ ^ η)) + (M * ‖ξ - y‖) * H := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul (ao_cutoff_unit A i hyc) hfinc (norm_nonneg _) zero_le_one)
          (mul_le_mul hcut (hval _ hξc) (norm_nonneg _)
            (mul_nonneg hM (norm_nonneg _)))
      _ ≤ 1 * (H * (L ^ η * ‖ξ - y‖ ^ η)) + (M * ‖ξ - y‖ ^ η) * H :=
        add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow hM) hH) _
      _ = (L ^ η + M) * H * ‖ξ - y‖ ^ η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hfar0) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · have hfar : δ ≤ ‖ξ - y‖ := le_of_not_gt hnear
    have hpow := Real.rpow_le_rpow hδ.le hfar hη0.le
    change ‖w y - w ξ‖ ≤ J * H * ‖ξ - y‖ ^ η
    calc
      _ ≤ ‖w y‖ + ‖w ξ‖ := norm_sub_le _ _
      _ ≤ 2 * H := by linarith only [hwb y hy, hwb ξ hξ.2]
      _ = (2 / δ ^ η) * H * δ ^ η := by
        calc
          _ = (2 / δ ^ η * δ ^ η) * H := by rw [div_mul_cancel₀ _ hδp.ne']
          _ = _ := by ring
      _ ≤ (2 / δ ^ η) * H * ‖ξ - y‖ ^ η :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hfar0 hH)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hLη hM)) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)
/-- The fractional envelope moment extends to exponent one. -/
 lemma ao_cancel_holder_moment {d η : ℝ} (hd : 0 < d)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ ξ : E n,
      Integrable (fun y => ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖ ^ η) ∧
      (∫ y : E n, ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖ ^ η) =
        M * t ^ (η / 2) := by
  rcases eq_or_lt_of_le hη1 with he | hlt
  · subst η
    obtain ⟨_, M, _, hM, hm⟩ := ao_initial_moments (n := n) hd
    refine ⟨M, hM, ?_⟩
    intro t ht ξ
    obtain ⟨_, hi, _, he⟩ := hm t ht ξ
    refine ⟨?_, ?_⟩
    · simpa only [Real.rpow_one] using hi
    · simpa only [Real.rpow_one, Real.sqrt_eq_rpow] using he
  · exact ao_initial_holder_moment hd hη0 hlt
/-- Either mixed jet of parabolic order two has a common type of radial bound. -/
 lemma ao_cancel_model_majorant (hn : 0 < n) (k : Fin n) (b : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    (p q : ℕ) (hpq : p + 2 * q = 2) :
    ∃ G d : ℝ, 0 < G ∧ 0 < d ∧
      ∀ M : KernelMatrix n, MatrixElliptic lam Λ M →
      ∀ t : ℝ, 0 < t → ∀ ξ ∈ modelDomain k b, ∀ y ∈ modelDomain k b,
        ‖modelMixedJet k b p q M t ξ y‖ ≤
          G * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t (ξ - y) := by
  have hc : (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨G, d, hG, hd, h⟩ := ao_spatial_model_majorants hn k b hlam hlamΛ
    refine ⟨G, d, hG, hd, ?_⟩
    intro M hM t ht ξ hξ y hy
    have hb := h M hM t ht ξ hξ y hy 2 (by decide)
    have he : -((2 : ℕ) : ℝ) / 2 = -(1 : ℝ) := by norm_num
    rw [he] at hb
    simpa only [modelMixedJet, iteratedDeriv_zero] using hb
  · obtain ⟨G, d, hG, hd, h⟩ := ao_time_model_majorants hn k b hlam hlamΛ
    refine ⟨G, d, hG, hd, ?_⟩
    intro M hM t ht ξ hξ y hy
    simpa only [modelMixedJet, iteratedDeriv_one, norm_iteratedFDeriv_zero] using
      (h M hM t ht ξ hξ y hy).2.1
/-- A bounded compactly supported chart weight preserves integrability
of an integrable full-model jet. -/
 lemma ao_cancel_weighted_integrable {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K D : Set (E n)} (hK : IsCompact K) (hD : MeasurableSet D) (hKD : K ⊆ D)
    {w : E n → ℝ} (hw : ContinuousOn w K)
    (hw0 : ∀ y ∈ D, y ∉ K → w y = 0)
    {H : ℝ} (hwb : ∀ y ∈ D, ‖w y‖ ≤ H)
    {J : E n → V} (hJ : IntegrableOn J D) :
    IntegrableOn (fun y => w y • J y) D := by
  classical
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hi : IntegrableOn (fun y => w y • J y) K :=
    (hJ.mono_set hKD).bdd_smul H (hw.aestronglyMeasurable hKm)
      (ae_restrict_of_forall_mem hKm (fun y hy => hwb y (hKD hy)))
  have hi' : IntegrableOn (K.indicator (fun y => w y • J y)) D :=
    (hi.integrable_indicator hKm).integrableOn
  apply hi'.congr_fun _ hD
  intro y hy
  by_cases hk : y ∈ K
  · exact indicator_of_mem hk _
  · rw [indicator_of_notMem hk]
    change 0 = w y • J y
    rw [hw0 y hy hk, zero_smul]
/-- Subtracting a constant weight splits the weighted jet into an increment
integral and a multiple of its unweighted mass. -/
 lemma ao_cancel_integral_bound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (E n)} (hD : MeasurableSet D) {w : E n → ℝ} {J : E n → V}
    (hi : IntegrableOn J D) (hwi : IntegrableOn (fun y => w y • J y) D)
    (ξ : E n) {g : E n → ℝ} (hg : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    (hb : ∀ y ∈ D, ‖(w y - w ξ) • J y‖ ≤ g y) :
    ‖∫ y in D, w y • J y‖ ≤ (∫ y, g y) + ‖w ξ‖ * ‖∫ y in D, J y‖ := by
  have hc : IntegrableOn (fun y => w ξ • J y) D := hi.fun_smul (w ξ)
  have hd : IntegrableOn (fun y => (w y - w ξ) • J y) D := by
    simp only [sub_smul]
    exact hwi.sub' hc
  have he : (∫ y in D, w y • J y) =
      (∫ y in D, (w y - w ξ) • J y) + w ξ • (∫ y in D, J y) := by
    calc
      _ = ∫ y in D, (w y - w ξ) • J y + w ξ • J y := by
        apply setIntegral_congr_fun hD
        intro y _
        change w y • J y = (w y - w ξ) • J y + w ξ • J y
        rw [sub_smul, sub_add_cancel]
      _ = _ := by rw [integral_add hd hc, integral_smul]
  rw [he]
  calc
    _ ≤ ‖∫ y in D, (w y - w ξ) • J y‖ + ‖w ξ • (∫ y in D, J y)‖ :=
      norm_add_le _ _
    _ ≤ (∫ y in D, g y) + ‖w ξ‖ * ‖∫ y in D, J y‖ := by
      rw [norm_smul]
      exact add_le_add
        (norm_integral_le_of_norm_le hg.integrableOn (ae_restrict_of_forall_mem hD hb))
        le_rfl
    _ ≤ _ := add_le_add (setIntegral_le_integral hg (ae_of_all _ hg0)) le_rfl
/-- The second spatial derivative and the first time derivative of the
compact chart integral are integrals of the corresponding model jets. -/
 lemma ao_cancel_chart_jet_rep (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) (ξ : E n) (p q : ℕ) (hpq : p + 2 * q = 2)
    (hwi : IntegrableOn
      (fun y => chartCoordinateInput (A.chart i) (A.cutoff i) f y •
        modelMixedJet k (A.chart i).boundary p q ((a i).matrix y) t ξ y)
      (modelDomain k (A.chart i).boundary)) :
    iteratedFDeriv ℝ p (fun z => iteratedDeriv q
      (fun s => chartApprox (A.chart i) (a i) (A.cutoff i) s f z) t) ξ =
      ∫ y in modelDomain k (A.chart i).boundary,
        chartCoordinateInput (A.chart i) (A.cutoff i) f y •
          modelMixedJet k (A.chart i).boundary p q ((a i).matrix y) t ξ y := by
  let c := A.chart i
  let K := ao_workSet A i
  let w := chartCoordinateInput c (A.cutoff i) f
  let g := fun s => chartApprox c (a i) (A.cutoff i) s f
  let F : (ℝ × E n) × E n → ℝ := fun z => chartKernel c (a i) z.1.1 z.1.2 z.2
  let J := ao_spacePartial F
  let H := ao_spacePartial J
  have hK := ao_workSet_compact A i
  have hw := ao_workInput_cont A i hf
  have hF := ao_kernel_smooth c (a i)
  have hJ := ao_spacePartial_smooth hF
  have hH := ao_spacePartial_smooth hJ
  have h0 (s : ℝ) (z : E n) : g s z = ao_jetIntegral K w F s z :=
    ao_chart_restrict A a i s f z
  have hwiK : IntegrableOn
      (fun y => w y • modelMixedJet k c.boundary p q ((a i).matrix y) t ξ y) K :=
    hwi.mono_set inter_subset_right
  have hrestrict :
      (∫ y in modelDomain k c.boundary,
        w y • modelMixedJet k c.boundary p q ((a i).matrix y) t ξ y) =
      ∫ y in K, w y • modelMixedJet k c.boundary p q ((a i).matrix y) t ξ y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (ao_model_measurable k c.boundary) inter_subset_right
    intro y hy
    change chartCoordinateInput c (A.cutoff i) f y •
      modelMixedJet k c.boundary p q ((a i).matrix y) t ξ y = 0
    rw [ao_workInput_zero A i f hy.1 hy.2, zero_smul]
  change iteratedFDeriv ℝ p (fun z => iteratedDeriv q (fun s => g s z) t) ξ =
    ∫ y in modelDomain k c.boundary,
      w y • modelMixedJet k c.boundary p q ((a i).matrix y) t ξ y
  rw [hrestrict]
  have hc : (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 (z : E n) : fderiv ℝ (g t) z = ao_jetIntegral K w J t z := by
      rw [funext (h0 t)]
      exact (ao_jetIntegral_space_deriv hK hw hF ht z).fderiv
    have h2 : fderiv ℝ (fderiv ℝ (g t)) ξ = ao_jetIntegral K w H t ξ := by
      rw [funext h1]
      exact (ao_jetIntegral_space_deriv hK hw hJ ht ξ).fderiv
    have hJ' (z y : E n) : J ((t, z), y) =
        fderiv ℝ (fun v => chartKernel c (a i) t v y) z :=
      ao_spacePartial_eq_fderiv hF ht z y
    have hH' (y : E n) : H ((t, ξ), y) =
        fderiv ℝ (fderiv ℝ (fun v => chartKernel c (a i) t v y)) ξ := by
      change ao_spacePartial J ((t, ξ), y) = _
      rw [ao_spacePartial_eq_fderiv hJ ht ξ y, funext (fun z => hJ' z y)]
    simp only [iteratedDeriv_zero]
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_two_apply, h2, ContinuousMultilinearMap.integral_apply hwiK]
    let L : (E n →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (v 1)).comp
        (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (v 0))
    change L (ao_jetIntegral K w H t ξ) = _
    rw [ao_residual_map_integral hK hw hH ht ξ L]
    apply setIntegral_congr_fun hK.isClosed.measurableSet
    intro y _
    change w y • L (H ((t, ξ), y)) =
      (w y • modelMixedJet k c.boundary 2 0 ((a i).matrix y) t ξ y) v
    rw [_root_.smul_apply]
    apply congrArg (fun z : ℝ => w y • z)
    change H ((t, ξ), y) (v 0) (v 1) =
      modelMixedJet k c.boundary 2 0 ((a i).matrix y) t ξ y v
    rw [hH' y]
    simp only [modelMixedJet, iteratedDeriv_zero, iteratedFDeriv_two_apply, chartKernel]
  · have htime : deriv (fun s => g s ξ) t =
        ao_jetIntegral K w (ao_timePartial F) t ξ := by
      rw [funext (fun s => h0 s ξ)]
      exact (ao_jetIntegral_time_deriv hK hw hF ht ξ).deriv
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_zero_apply, iteratedDeriv_one, htime,
      ContinuousMultilinearMap.integral_apply hwiK]
    unfold ao_jetIntegral
    apply setIntegral_congr_fun hK.isClosed.measurableSet
    intro y _
    change w y • ao_timePartial F ((t, ξ), y) =
      (w y • modelMixedJet k c.boundary 0 1 ((a i).matrix y) t ξ y) v
    rw [_root_.smul_apply]
    apply congrArg (fun z : ℝ => w y • z)
    simp only [modelMixedJet, iteratedFDeriv_zero_apply, iteratedDeriv_one]
    exact (ao_timePartial_hasDerivAt hF ht ξ y).deriv.symm
/-- A chart jet of parabolic order two gains the Hölder half-power.
The unweighted term uses the previously established source-frozen mass bound. -/
 lemma ao_cancel_coordinate_jet_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (p q : ℕ) (hpq : p + 2 * q = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → HolderFinite Ω η f →
      ∀ ξ ∈ ao_workSet A i,
        ‖iteratedFDeriv ℝ p (fun z => iteratedDeriv q
          (fun s => chartApprox (A.chart i) (a i) (A.cutoff i) s f z) t) ξ‖ ≤
          C * t ^ (-1 + η / 2) * holderNorm Ω η f := by
  let c := A.chart i
  let D := modelDomain k c.boundary
  obtain ⟨G, d, hG, hd, hjet⟩ := ao_cancel_model_majorant hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper p q hpq
  obtain ⟨J, hJ, hweight⟩ := ao_cancel_holder_weight hΩ A i hη0 hη1
  obtain ⟨M, hM, hmom⟩ := ao_cancel_holder_moment (n := n) hd hη0 hη1
  obtain ⟨L, hL, hLip⟩ := extended_principal_lipschitz c (a i)
  obtain ⟨B, hB, hb⟩ := sourceFrozenMass_second_order_cancellation hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper
  let C := J * G * M + B * L
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (mul_nonneg hJ hG.le) hM)
    (mul_nonneg hB.le hL)
  refine ⟨C, hC, ?_⟩
  intro t ht f hf hfin ξ hξ
  let N := holderNorm Ω η f
  let w := chartCoordinateInput c (A.cutoff i) f
  let F (y : E n) := modelMixedJet k c.boundary p q ((a i).matrix y) t ξ y
  obtain ⟨hN, hwb, hinc⟩ := hweight f hf hfin
  have hblock : c.boundary = true → ∀ z, NormalMatrixBlock k ((a i).matrix z) :=
    fun h z => (a i).normal_block h z
  have hs := sourceFrozenMass_derivative_formula hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper hL (a i).matrix (a i).elliptic hblock hLip
    (p := p) (q := q) (by omega) ht.1 ξ
  have hi : IntegrableOn F D := hs.1
  have hw : IntegrableOn (fun y => w y • F y) D :=
    ao_cancel_weighted_integrable (ao_workSet_compact A i)
      (ao_model_measurable k c.boundary) inter_subset_right
      (ao_workInput_cont A i hf) (fun y hy hk => ao_workInput_zero A i f hy hk) hwb hi
  have hmass := hb L hL (a i).matrix (a i).elliptic hblock hLip t ht.1 ξ hξ.2
  have hmass' : ‖∫ y in D, F y‖ ≤ B * L * t ^ (-(1 : ℝ) / 2) := by
    change ‖∫ y in modelDomain k c.boundary,
      modelMixedJet k c.boundary p q ((a i).matrix y) t ξ y‖ ≤ _
    rw [← hs.2]
    have hc : (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [iteratedDeriv_zero]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans hmass
    · simp only [iteratedDeriv_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hmass
  let U (y : E n) := ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖ ^ η
  let P := J * N * (G * t ^ (-(1 : ℝ)))
  let T := t ^ (-1 + η / 2)
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hJ hN)
    (mul_nonneg hG.le (Real.rpow_nonneg ht.1.le _))
  obtain ⟨hUi, hUm⟩ := hmom t ht.1 ξ
  have hUi' : Integrable U := hUi
  have hUm' : (∫ y, U y) = M * t ^ (η / 2) := hUm
  have hmajor (y : E n) (hy : y ∈ D) : ‖(w y - w ξ) • F y‖ ≤ P * U y := by
    rw [norm_smul]
    calc
      _ ≤ (J * N * ‖ξ - y‖ ^ η) *
          (G * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t (ξ - y)) :=
        mul_le_mul (hinc ξ hξ y hy)
          (hjet ((a i).matrix y) ((a i).elliptic y) t ht.1 ξ hξ.2 y hy)
          (norm_nonneg _) (mul_nonneg (mul_nonneg hJ hN) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by dsimp only [P, U]; ring
  have hU0 (y : E n) : 0 ≤ P * U y :=
    mul_nonneg hP (mul_nonneg (ao_initialEnvelope_nonneg d ht.1 _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hcancel := ao_cancel_integral_bound (ao_model_measurable k c.boundary) hi hw ξ
    (hUi'.const_mul P) hU0 hmajor
  have hscale : t ^ (-(1 : ℝ)) * t ^ (η / 2) = T := by
    dsimp only [T]
    rw [← Real.rpow_add ht.1]
  have hscale' : t ^ (-(1 : ℝ) / 2) ≤ T :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith only [hη1])
  have hI : (∫ y : E n, P * U y) = J * G * M * T * N := by
    rw [integral_const_mul, hUm']
    calc
      _ = (J * G * M * N) * (t ^ (-(1 : ℝ)) * t ^ (η / 2)) := by
        dsimp only [P]
        ring
      _ = _ := by rw [hscale]; ring
  rw [ao_cancel_chart_jet_rep A a i hf ht.1 ξ p q hpq hw]
  change ‖∫ y in D, w y • F y‖ ≤ C * T * N
  calc
    _ ≤ (∫ y : E n, P * U y) + ‖w ξ‖ * ‖∫ y in D, F y‖ := hcancel
    _ ≤ J * G * M * T * N + N * (B * L * t ^ (-(1 : ℝ) / 2)) := by
      rw [hI]
      exact add_le_add le_rfl
        (mul_le_mul (hwb ξ hξ.2) hmass' (norm_nonneg _ ) hN)
    _ ≤ J * G * M * T * N + N * (B * L * T) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscale' (mul_nonneg hB.le hL)) hN)
    _ = _ := by dsimp only [C]; ring
/-- Lower spatial orders obey the same common upper bound, since time is
at most one and the Hölder exponent is at most one. -/
 lemma ao_cancel_coordinate_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → HolderFinite Ω η f →
      ∀ ξ ∈ ao_workSet A i,
        (∀ p : ℕ, p ≤ 2 →
          ‖iteratedFDeriv ℝ p (chartApprox (A.chart i) (a i) (A.cutoff i) t f) ξ‖ ≤
            C * t ^ (-1 + η / 2) * holderNorm Ω η f) ∧
        ‖deriv (fun s => chartApprox (A.chart i) (a i) (A.cutoff i) s f ξ) t‖ ≤
          C * t ^ (-1 + η / 2) * holderNorm Ω η f := by
  obtain ⟨B, hB, hb⟩ := ao_coordinate_spatial_bounds hn hΩ A a i
  obtain ⟨C₂, hC₂, h₂⟩ := ao_cancel_coordinate_jet_bound hn hΩ A a i hη0 hη1
    2 0 (by decide)
  obtain ⟨Ct, hCt, ht'⟩ := ao_cancel_coordinate_jet_bound hn hΩ A a i hη0 hη1
    0 1 (by decide)
  let C := B + C₂ + Ct
  refine ⟨C, add_nonneg (add_nonneg hB hC₂) hCt, ?_⟩
  intro t ht f hf hfin ξ hξ
  let T := t ^ (-1 + η / 2)
  let N := holderNorm Ω η f
  have hF0 : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hS0 : 0 ≤ holderSeminorm Ω η f := le_csSup hfin (Set.mem_insert 0 _)
  have hN : 0 ≤ N := add_nonneg hF0 hS0
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hmul {c : ℝ} (hc : c ≤ C) : c * T * N ≤ C * T * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hT) hN
  constructor
  · intro p hp
    by_cases hp₂ : p = 2
    · subst p
      have hh := h₂ t ht f hf hfin ξ hξ
      simp only [iteratedDeriv_zero] at hh
      exact hh.trans (hmul (by dsimp only [C]; linarith only [hB, hCt]))
    · have hp₁ : p ≤ 1 := by omega
      have hc : (p : ℝ) ≤ 1 := by exact_mod_cast hp₁
      have hpw : t ^ (-(p : ℝ) / 2) ≤ T :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith only [hc, hη1])
      calc
        _ ≤ B * t ^ (-(p : ℝ) / 2) * supNorm Ω f :=
          hb t ht.1 f hf ξ hξ.2 p (by omega)
        _ ≤ B * T * N := mul_le_mul (mul_le_mul_of_nonneg_left hpw hB)
          (le_add_of_nonneg_right hS0) hF0 (mul_nonneg hB hT)
        _ ≤ _ := hmul (by dsimp only [C]; linarith only [hC₂, hCt])
  · have hh := ht' t ht f hf hfin ξ hξ
    simp only [norm_iteratedFDeriv_zero, iteratedDeriv_one] at hh
    exact hh.trans (hmul (by dsimp only [C]; linarith only [hB, hC₂]))
/-- The usual product and composition bounds transfer the cancelled chart jets
to a patched spatial contribution. -/
 lemma ao_cancel_spatial_patch_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → HolderFinite Ω η f →
      ∀ x ∈ closure Ω, ∀ p : ℕ, p ≤ 2 →
        ‖iteratedFDeriv ℝ p
          (fun z => A.cutoff i z * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f z) x‖ ≤
          D * t ^ (-1 + η / 2) * holderNorm Ω η f := by
  let c := A.chart i
  let χ := A.cutoff i
  obtain ⟨C, hC, hcoord⟩ := ao_cancel_coordinate_bounds hn hΩ A a i hη0 hη1
  obtain ⟨L, hL, hcut, hchart⟩ := ao_spatial_chart_constants hΩ A i
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let D := 48 * L ^ 4 * C
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro t ht f hf hfin x hx p hp
  let G := chartApprox c (a i) χ t f
  let J : Scalar n := fun z => χ z * G (c.toChart z)
  let T := t ^ (-1 + η / 2)
  let N := holderNorm Ω η f
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hF0 : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hN : 0 ≤ N := add_nonneg hF0 (le_csSup hfin (Set.mem_insert 0 _))
  let W := C * T * N
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hC hT) hN
  change ‖iteratedFDeriv ℝ p J x‖ ≤ D * T * N
  by_cases hs : x ∈ tsupport χ
  · obtain ⟨z, hz, hzx⟩ := A.cutoff_working i hs
    have hzQ : z ∈ coordBox n c.radius := fun j => (hz j).trans (A.workRadius_lt i)
    have hzW : z ∈ closedCoordBox n (A.workRadius i) := fun j => (hz j).le
    have hxt : x ∈ c.target := A.cutoff_support i hs
    have hξ : c.toChart x ∈ modelDomain k c.boundary := by
      rw [← hzx, c.left_inv z hzQ]
      by_cases hb : c.boundary = true
      · rw [modelDomain, if_pos hb, coordinateHalfSpace]
        change 0 ≤ z k
        by_cases hxΩ : x ∈ Ω
        · exact ((c.boundary_domain hb z hzQ).mp (by rwa [hzx])).le
        · have hfr : x ∈ frontier Ω := ⟨hx, fun hh => hxΩ (interior_subset hh)⟩
          exact le_of_eq ((c.boundary_frontier hb z hzQ).mp (by rwa [hzx])).symm
      · simp [modelDomain, hb]
    have hG : ContDiff ℝ ∞ G := ao_chart_slice A a i hf ht.1
    have hξK : c.toChart x ∈ ao_workSet A i := by
      refine ⟨?_, hξ⟩
      rw [← hzx, c.left_inv z hzQ]
      exact hzW
    have houter (q : ℕ) (hq : q ≤ p) :
        ‖iteratedFDeriv ℝ q G (c.toChart x)‖ ≤ W :=
      (hcoord t ht f hf hfin (c.toChart x) hξK).1 q (hq.trans hp)
    have hinner (q : ℕ) (hq : q ≤ p) :
        ‖iteratedFDeriv ℝ q c.toChart x‖ ≤ L := by
      rw [← hzx]
      exact hchart q (by omega : q ≤ 3) z hzW
    have hcomp (q : ℕ) (hq : q ≤ p) :
        ‖iteratedFDerivWithin ℝ q (G ∘ c.toChart) c.target x‖ ≤ 6 * W * L ^ 3 := by
      have hout : ∀ j : ℕ, j ≤ q →
          ‖iteratedFDerivWithin ℝ j G univ (c.toChart x)‖ ≤ W := by
        intro j hj
        rw [iteratedFDerivWithin_univ]
        exact houter j (hj.trans hq)
      have hin : ∀ j : ℕ, 1 ≤ j → j ≤ q →
          ‖iteratedFDerivWithin ℝ j c.toChart c.target x‖ ≤ L ^ j := by
        intro j hj hjq
        rw [iteratedFDerivWithin_of_isOpen j c.target_open hxt]
        have hLj : L ≤ L ^ j := by
          simpa only [pow_one] using pow_le_pow_right₀ hL hj
        exact (hinner j (hjq.trans hq)).trans hLj
      have h := norm_iteratedFDerivWithin_comp_le
        (g := G) (f := c.toChart) (n := q) (x := x)
        (s := c.target) (t := univ) (C := W) (D := L)
        (contDiff_infty.mp hG q).contDiffOn (contDiffOn_infty.mp c.smooth_to q)
        le_rfl uniqueDiffOn_univ c.target_open.uniqueDiffOn
        (fun _ _ => mem_univ _) hxt hout hin
      have hq3 : q ≤ 3 := by omega
      have hfac : (q.factorial : ℝ) ≤ 6 := by
        interval_cases q <;> norm_num [Nat.factorial]
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hW)
        (pow_le_pow_right₀ hL hq3) (pow_nonneg hL0 _) (by positivity))
    have hprod := norm_iteratedFDerivWithin_mul_le
      (contDiff_infty.mp (A.cutoff_smooth i) p).contDiffOn
      (contDiffOn_infty.mp (ao_pulled_smooth A a i hf ht.1) p)
      c.target_open.uniqueDiffOn hxt le_rfl
    change ‖iteratedFDerivWithin ℝ p J c.target x‖ ≤
      ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) *
        ‖iteratedFDerivWithin ℝ j χ c.target x‖ *
          ‖iteratedFDerivWithin ℝ (p - j) (G ∘ c.toChart) c.target x‖ at hprod
    rw [iteratedFDerivWithin_of_isOpen p c.target_open hxt] at hprod
    have hsum :
        (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ)) = (2 : ℝ) ^ p := by
      exact_mod_cast Nat.sum_range_choose p
    have htwo : (2 : ℝ) ^ p ≤ 8 := by
      calc
        _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega : p ≤ 3)
        _ = _ := by norm_num
    calc
      _ ≤ _ := hprod
      _ ≤ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * L * (6 * W * L ^ 3) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjp : j ≤ p := by have hh := Finset.mem_range.mp hj; omega
        have hχj : ‖iteratedFDerivWithin ℝ j χ c.target x‖ ≤ L := by
          rw [iteratedFDerivWithin_of_isOpen j c.target_open hxt]
          exact hcut j (by omega) x hx
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hχj (Nat.cast_nonneg _))
          (hcomp (p - j) (Nat.sub_le _ _)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hL0)
      _ = (2 : ℝ) ^ p * L * (6 * W * L ^ 3) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
      _ ≤ 8 * L * (6 * W * L ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo hL0) (by positivity)
      _ = _ := by dsimp only [D, W]; ring
  · have he : J =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [ao_cutoff_zero_near hs] with y hy
      change χ y = 0 at hy
      change χ y * G (c.toChart y) = 0
      rw [hy, zero_mul]
    have he' := (he.iteratedFDeriv (𝕜 := ℝ) p).self_of_nhds
    rw [he']
    have hz : ‖iteratedFDeriv ℝ p (fun _ : E n => (0 : ℝ)) x‖ = 0 := by
      by_cases hp0 : p = 0
      · subst p
        rw [norm_iteratedFDeriv_zero, norm_zero]
      · rw [iteratedFDeriv_const_of_ne hp0, Pi.zero_apply, norm_zero]
    rw [hz]
    exact mul_nonneg (mul_nonneg hD hT) hN
/-- The time derivative of a chart slice is its ordinary scalar derivative. -/
 lemma ao_cancel_chart_time_deriv (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    HasDerivAt (fun s => chartApprox (A.chart i) (a i) (A.cutoff i) s f ξ)
      (deriv (fun s => chartApprox (A.chart i) (a i) (A.cutoff i) s f ξ) t) t := by
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) :=
    isOpen_Ioi.prod isOpen_univ
  have hmem : (t, ξ) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (E n)) :=
    ⟨ht, mem_univ _⟩
  have hc := (ao_chart_smooth A a i hf).contDiffAt (hO.mem_nhds hmem)
  have hs : ContDiffAt ℝ ∞ (fun s : ℝ => (s, ξ)) t :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  exact ((hc.comp t hs).differentiableAt (by simp)).hasDerivAt
/-- The patched time jet has the same cancelled exponent as the spatial jets. -/
 lemma ao_cancel_time_patch_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → HolderFinite Ω η f →
      ∀ x ∈ closure Ω,
        ‖A.cutoff i x * deriv (fun s =>
          pulledChartApprox (A.chart i) (a i) (A.cutoff i) s f x) t‖ ≤
            C * t ^ (-1 + η / 2) * holderNorm Ω η f := by
  obtain ⟨C, hC, hb⟩ := ao_cancel_coordinate_bounds hn hΩ A a i hη0 hη1
  refine ⟨C, hC, ?_⟩
  intro t ht f hf hfin x hx
  have hF0 : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hN : 0 ≤ holderNorm Ω η f := add_nonneg hF0
    (le_csSup hfin (Set.mem_insert 0 _))
  by_cases hz : A.cutoff i x = 0
  · rw [hz, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg ht.1.le _)) hN
  · obtain ⟨hxK, _⟩ := ao_initial_eval A i hx hz f
    have hh := (hb t ht f hf hfin ((A.chart i).toChart x) hxK).2
    rw [norm_mul]
    exact (mul_le_mul (ao_cutoff_unit A i hx) hh (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
/-- Spatial jets through order two and the time jet have a uniform cancelled
bound for Hölder inputs, including the Lipschitz endpoint. -/
theorem approxOp_cancelled_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → HolderFinite Ω η f →
        (∀ p : ℕ, p ≤ 2 →
          supNorm Ω (iteratedFDeriv ℝ p (approxOp A a t f)) ≤
            C * t ^ (-1 + η / 2) * holderNorm Ω η f) ∧
        supNorm Ω (timeApproxOp A a t f) ≤
          C * t ^ (-1 + η / 2) * holderNorm Ω η f := by
  classical
  choose B hB hb using (fun i : Fin A.count =>
    ao_cancel_spatial_patch_bounds hn hΩ A a i hη0 hη1)
  choose D hD hd using (fun i : Fin A.count =>
    ao_cancel_time_patch_bound hn hΩ A a i hη0 hη1)
  let C := 1 + (∑ i : Fin A.count, B i) + (∑ i : Fin A.count, D i)
  have hsumB : 0 ≤ ∑ i : Fin A.count, B i := Finset.sum_nonneg (fun i _ => hB i)
  have hsumD : 0 ≤ ∑ i : Fin A.count, D i := Finset.sum_nonneg (fun i _ => hD i)
  have hC : 0 < C := by dsimp only [C]; linarith only [hsumB, hsumD]
  have hBC : (∑ i, B i) ≤ C := by dsimp only [C]; linarith only [hsumD]
  have hDC : (∑ i, D i) ≤ C := by dsimp only [C]; linarith only [hsumB]
  refine ⟨C, hC, ?_⟩
  intro t ht f hf hfin
  let T := t ^ (-1 + η / 2)
  let N := holderNorm Ω η f
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hF0 : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hN : 0 ≤ N := add_nonneg hF0 (le_csSup hfin (Set.mem_insert 0 _))
  have hbound : 0 ≤ C * T * N := mul_nonneg (mul_nonneg hC.le hT) hN
  have hmul {b : ℝ} (hh : b ≤ C) : b * T * N ≤ C * T * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hT) hN
  constructor
  · intro p hp
    apply ao_sup_le hbound
    intro x hx
    unfold approxOp
    rw [iteratedFDeriv_fun_sum_apply
      (fun i _ => (contDiff_infty.mp (ao_spatial_patch_smooth A a i hf ht.1) p).contDiffAt)]
    calc
      _ ≤ ∑ i : Fin A.count, ‖iteratedFDeriv ℝ p
          (fun z => A.cutoff i z *
            pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f z) x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : Fin A.count, B i * T * N :=
        Finset.sum_le_sum (fun i _ => hb i t ht f hf hfin x hx p hp)
      _ = (∑ i, B i) * T * N := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := hmul hBC
  · apply ao_sup_le hbound
    intro x hx
    have htime : timeApproxOp A a t f x = ∑ i : Fin A.count, A.cutoff i x *
        deriv (fun s => pulledChartApprox (A.chart i) (a i) (A.cutoff i) s f x) t := by
      unfold timeApproxOp approxOp
      exact (HasDerivAt.fun_sum fun i _ =>
        (ao_cancel_chart_time_deriv A a i hf ht.1 ((A.chart i).toChart x)).const_mul
          (A.cutoff i x)).deriv
    rw [htime]
    calc
      _ ≤ ∑ i : Fin A.count, ‖A.cutoff i x * deriv (fun s =>
          pulledChartApprox (A.chart i) (a i) (A.cutoff i) s f x) t‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin A.count, D i * T * N :=
        Finset.sum_le_sum (fun i _ => hd i t ht f hf hfin x hx)
      _ = (∑ i, D i) * T * N := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := hmul hDC
/-- A contractive continuous linear evaluation does not enlarge derivative norms. -/
theorem residual_eval_fderiv_le {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Y →L[ℝ] Z) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    {g : E n → Y} {x : E n} (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun z => P (g z)) x‖ ≤ ‖fderiv ℝ g x‖ := by
  change ‖fderiv ℝ (⇑P ∘ g) x‖ ≤ ‖fderiv ℝ g x‖
  rw [(P.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖P (fderiv ℝ g x v)‖ ≤ _
  exact (hP _).trans ((fderiv ℝ g x).le_opNorm v)
/-- The derivative norm of a scalar product is controlled by its two Leibniz terms. -/
theorem residual_mul_fderiv_le {u v : Scalar n} {x : E n}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun z => u z * v z) x‖ ≤
      ‖u x‖ * ‖fderiv ℝ v x‖ + ‖v x‖ * ‖fderiv ℝ u x‖ := by
  rw [fderiv_fun_mul hu hv]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
/-- Differentiation followed by the triangle inequality for a finite sum. -/
theorem residual_sum_fderiv_le {ι : Type*} [Fintype ι]
    (g : ι → Scalar n) (x : E n) (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    ‖fderiv ℝ (fun z => ∑ i, g i z) x‖ ≤ ∑ i, ‖fderiv ℝ (g i) x‖ := by
  classical
  rw [fderiv_fun_sum (fun i _ => hg i)]
  exact norm_sum_le _ _
/-- The scalar residual kernel in evaluation and source coordinates. -/
 def ao_res_kernel (c : NormalChart Ω φ k) {r : ℝ}
    (a : ExtendedPrincipalCoefficients c r) (t : ℝ) (z y : E n) : ℝ :=
  (∑ j : Fin n, ∑ l : Fin n, (a.matrix y j l - chartA c z j l) *
    fderiv ℝ (fderiv ℝ (fun v => chartKernel c a t v y)) z
      (coordBasis n j) (coordBasis n l)) -
    ∑ j : Fin n, chartB c z j *
      fderiv ℝ (fun v => chartKernel c a t v y) z (coordBasis n j)
/-- The coordinate residual kernel is jointly smooth on the open chart box. -/
 lemma ao_res_kernel_smooth (c : NormalChart Ω φ k) {r : ℝ}
    (a : ExtendedPrincipalCoefficients c r) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun p : E n × E n => ao_res_kernel c a t p.1 p.2)
      (coordBox n c.radius ×ˢ univ) := by
  let S := coordBox n c.radius ×ˢ (univ : Set (E n))
  let F : (ℝ × E n) × E n → ℝ := fun p => chartKernel c a p.1.1 p.1.2 p.2
  have hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := ao_kernel_smooth c a
  have hmap : ContDiff ℝ ∞ (fun p : E n × E n => ((t, p.1), p.2)) := by fun_prop
  have hJ : ContDiff ℝ ∞
      (fun p : E n × E n => ao_spacePartial F ((t, p.1), p.2)) :=
    (ao_spacePartial_smooth hF).comp_contDiff hmap
      (fun _ => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩)
  have hH : ContDiff ℝ ∞
      (fun p : E n × E n => ao_spacePartial (ao_spacePartial F) ((t, p.1), p.2)) :=
    (ao_spacePartial_smooth (ao_spacePartial_smooth hF)).comp_contDiff hmap
      (fun _ => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩)
  have hJe (z y : E n) : ao_spacePartial F ((t, z), y) =
      fderiv ℝ (fun v => chartKernel c a t v y) z :=
    ao_spacePartial_eq_fderiv hF ht z y
  have hHe (z y : E n) : ao_spacePartial (ao_spacePartial F) ((t, z), y) =
      fderiv ℝ (fderiv ℝ (fun v => chartKernel c a t v y)) z := by
    rw [ao_spacePartial_eq_fderiv (ao_spacePartial_smooth hF) ht z y,
      funext (fun v => hJe v y)]
  have h1 (j : Fin n) : ContDiff ℝ ∞ (fun p : E n × E n =>
      fderiv ℝ (fun v => chartKernel c a t v p.2) p.1 (coordBasis n j)) := by
    have he : (fun p : E n × E n =>
        fderiv ℝ (fun v => chartKernel c a t v p.2) p.1 (coordBasis n j)) =
        fun p => ao_spacePartial F ((t, p.1), p.2) (coordBasis n j) := by
      funext p
      rw [hJe]
    rw [he]
    exact hJ.clm_apply contDiff_const
  have h2 (j l : Fin n) : ContDiff ℝ ∞ (fun p : E n × E n =>
      fderiv ℝ (fderiv ℝ (fun v => chartKernel c a t v p.2)) p.1
        (coordBasis n j) (coordBasis n l)) := by
    have he : (fun p : E n × E n =>
        fderiv ℝ (fderiv ℝ (fun v => chartKernel c a t v p.2)) p.1
          (coordBasis n j) (coordBasis n l)) =
        fun p => ao_spacePartial (ao_spacePartial F) ((t, p.1), p.2)
          (coordBasis n j) (coordBasis n l) := by
      funext p
      rw [hHe]
    rw [he]
    exact (hH.clm_apply contDiff_const).clm_apply contDiff_const
  have hA : ContDiffOn ℝ ∞ (fun p : E n × E n => chartA c p.1) S :=
    (chart_coefficients_smooth c).1.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hB : ContDiffOn ℝ ∞ (fun p : E n × E n => chartB c p.1) S :=
    (chart_coefficients_smooth c).2.1.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  have hM : ContDiffOn ℝ ∞ (fun p : E n × E n => a.matrix p.2) S :=
    (a.smooth.comp contDiff_snd).contDiffOn
  have hA' (j l : Fin n) : ContDiffOn ℝ ∞ (fun p : E n × E n =>
      a.matrix p.2 j l - chartA c p.1 j l) S :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp hM j) l).sub
      (contDiffOn_pi.mp (contDiffOn_pi.mp hA j) l)
  change ContDiffOn ℝ ∞ (fun p : E n × E n => ao_res_kernel c a t p.1 p.2) S
  unfold ao_res_kernel
  exact (ContDiffOn.sum (fun j _ => ContDiffOn.sum (fun l _ =>
    (hA' j l).mul (h2 j l).contDiffOn))).sub
      (ContDiffOn.sum (fun j _ => (contDiffOn_pi.mp hB j).mul (h1 j).contDiffOn))
/-- The derivative of a residual kernel has four terms, with the source/evaluation
matrix difference multiplying the third spatial derivative. -/
 lemma ao_res_kernel_fderiv_le (c : NormalChart Ω φ k) {r : ℝ}
    (a : ExtendedPrincipalCoefficients c r) {t : ℝ} (ht : 0 < t)
    (x y : E n) (hx : x ∈ coordBox n c.radius) :
    let g := fun z => chartKernel c a t z y
    ‖fderiv ℝ (fun z => ao_res_kernel c a t z y) x‖ ≤
      (n : ℝ) * (n : ℝ) *
        (‖a.matrix y - chartA c x‖ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ +
         ‖iteratedFDeriv ℝ 1 (chartA c) x‖ * ‖fderiv ℝ (fderiv ℝ g) x‖) +
      (n : ℝ) *
        (‖chartB c x‖ * ‖fderiv ℝ (fderiv ℝ g) x‖ +
         ‖fderiv ℝ (chartB c) x‖ * ‖fderiv ℝ g x‖) := by
  dsimp only
  let g : Scalar n := fun z => chartKernel c a t z y
  let D := fderiv ℝ g
  let H := fderiv ℝ D
  have hg : ContDiff ℝ ∞ g :=
    (ao_kernel_smooth c a).comp_contDiff
      (by fun_prop : ContDiff ℝ ∞ (fun z : E n => ((t, z), y)))
      (fun _ => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩)
  have hD : ContDiff ℝ ∞ D := hg.fderiv_right (by simp)
  have hH : ContDiff ℝ ∞ H := hD.fderiv_right (by simp)
  have hO : IsOpen (coordBox n c.radius) := by
    have he : coordBox n c.radius = ⋂ j : Fin n, {z : E n | |z j| < c.radius} := by
      ext z
      simp [coordBox]
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
  -- Use the explicit nested Pi type for the elementwise matrix norm.
  let Ac : E n → (Fin n → Fin n → ℝ) := fun z j l => chartA c z j l
  have hAc : ContDiffOn ℝ ∞ Ac (coordBox n c.radius) :=
    (chart_coefficients_smooth c).1
  have hAd : DifferentiableAt ℝ Ac x :=
    (hAc.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hBd : DifferentiableAt ℝ (chartB c) x :=
    ((chart_coefficients_smooth c).2.1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  let P (j l : Fin n) : (Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj j : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  let Q (j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let L (j l : Fin n) : (E n →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis n l)).comp
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (coordBasis n j))
  let M (j : Fin n) : (E n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (coordBasis n j)
  have hP (j l : Fin n) (V : Fin n → Fin n → ℝ) : ‖P j l V‖ ≤ ‖V‖ := by
    change ‖V j l‖ ≤ ‖V‖
    exact (norm_le_pi_norm (V j) l).trans (norm_le_pi_norm V j)
  have hQ (j : Fin n) (V : Fin n → ℝ) : ‖Q j V‖ ≤ ‖V‖ := norm_le_pi_norm V j
  have hL (j l : Fin n) (V : E n →L[ℝ] (E n →L[ℝ] ℝ)) : ‖L j l V‖ ≤ ‖V‖ := by
    change ‖V (coordBasis n j) (coordBasis n l)‖ ≤ ‖V‖
    have hj : ‖coordBasis n j‖ = 1 := by simp [coordBasis]
    have hl : ‖coordBasis n l‖ = 1 := by simp [coordBasis]
    simpa only [hj, hl, mul_one] using V.le_opNorm₂ (coordBasis n j) (coordBasis n l)
  have hM (j : Fin n) (V : E n →L[ℝ] ℝ) : ‖M j V‖ ≤ ‖V‖ := by
    change ‖V (coordBasis n j)‖ ≤ ‖V‖
    have he : ‖coordBasis n j‖ = 1 := by simp [coordBasis]
    simpa only [he, mul_one] using V.le_opNorm (coordBasis n j)
  let A₀ : E n → (Fin n → Fin n → ℝ) := fun z =>
    (fun j l => a.matrix y j l) - Ac z
  have hA₀ : DifferentiableAt ℝ A₀ x :=
    ((hasFDerivAt_const (fun j l : Fin n => a.matrix y j l) x).sub
      hAd.hasFDerivAt).differentiableAt
  have hA₀v : ‖A₀ x‖ = ‖a.matrix y - chartA c x‖ := rfl
  have hA₀e : ‖fderiv ℝ A₀ x‖ = ‖iteratedFDeriv ℝ 1 (chartA c) x‖ := by
    have hd : HasFDerivAt A₀ (-fderiv ℝ Ac x) x := by
      have hh := (hasFDerivAt_const (fun j l : Fin n => a.matrix y j l) x).sub
        hAd.hasFDerivAt
      have hsimpa := hh
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [zero_sub] at hsimpa ⊢; exact hsimpa)
    rw [hd.fderiv, norm_neg]
    change ‖fderiv ℝ Ac x‖ = ‖iteratedFDeriv ℝ 1 Ac x‖
    exact (norm_iteratedFDeriv_one Ac).symm
  let U (j l : Fin n) : Scalar n := fun z => P j l (A₀ z) * L j l (H z)
  let V (j : Fin n) : Scalar n := fun z => Q j (chartB c z) * M j (D z)
  have hU (j l : Fin n) : DifferentiableAt ℝ (U j l) x :=
    ((P j l).differentiableAt.comp x hA₀).mul
      ((L j l).differentiableAt.comp x (hH.differentiable (by simp) x))
  have hV (j : Fin n) : DifferentiableAt ℝ (V j) x :=
    ((Q j).differentiableAt.comp x hBd).mul
      ((M j).differentiableAt.comp x (hD.differentiable (by simp) x))
  let bA := ‖A₀ x‖ * ‖fderiv ℝ H x‖ + ‖iteratedFDeriv ℝ 1 (chartA c) x‖ * ‖H x‖
  let bB := ‖chartB c x‖ * ‖H x‖ + ‖fderiv ℝ (chartB c) x‖ * ‖D x‖
  have hUb (j l : Fin n) : ‖fderiv ℝ (U j l) x‖ ≤ bA := by
    refine (residual_mul_fderiv_le ((P j l).differentiableAt.comp x hA₀)
      ((L j l).differentiableAt.comp x (hH.differentiable (by simp) x))).trans ?_
    have ha := residual_eval_fderiv_le (P j l) (hP j l) hA₀
    rw [hA₀e] at ha
    calc
      _ ≤ ‖A₀ x‖ * ‖fderiv ℝ H x‖ + ‖H x‖ * ‖iteratedFDeriv ℝ 1 (chartA c) x‖ :=
        add_le_add (mul_le_mul (hP j l _) (residual_eval_fderiv_le (L j l) (hL j l)
          (hH.differentiable (by simp) x)) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (hL j l _) ha (norm_nonneg _) (norm_nonneg _))
      _ = bA := by dsimp only [bA]; ring
  have hVb (j : Fin n) : ‖fderiv ℝ (V j) x‖ ≤ bB := by
    refine (residual_mul_fderiv_le ((Q j).differentiableAt.comp x hBd)
      ((M j).differentiableAt.comp x (hD.differentiable (by simp) x))).trans ?_
    calc
      _ ≤ ‖chartB c x‖ * ‖H x‖ + ‖D x‖ * ‖fderiv ℝ (chartB c) x‖ :=
        add_le_add (mul_le_mul (hQ j _) (residual_eval_fderiv_le (M j) (hM j)
          (hD.differentiable (by simp) x)) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (hM j _) (residual_eval_fderiv_le (Q j) (hQ j) hBd)
            (norm_nonneg _) (norm_nonneg _))
      _ = bB := by dsimp only [bB]; ring
  have hsumU (j : Fin n) : DifferentiableAt ℝ (fun z => ∑ l, U j l z) x :=
    (HasFDerivAt.fun_sum fun l _ => (hU j l).hasFDerivAt).differentiableAt
  have he : (fun z => ao_res_kernel c a t z y) =
      fun z => (∑ j, ∑ l, U j l z) - ∑ j, V j z := rfl
  rw [he, fderiv_fun_sub
    (HasFDerivAt.fun_sum fun j _ => (hsumU j).hasFDerivAt).differentiableAt
    (HasFDerivAt.fun_sum fun j _ => (hV j).hasFDerivAt).differentiableAt]
  calc
    _ ≤ ‖fderiv ℝ (fun z => ∑ j, ∑ l, U j l z) x‖ +
        ‖fderiv ℝ (fun z => ∑ j, V j z) x‖ := norm_sub_le _ _
    _ ≤ (∑ j : Fin n, ∑ l : Fin n, ‖fderiv ℝ (U j l) x‖) +
        ∑ j : Fin n, ‖fderiv ℝ (V j) x‖ :=
      add_le_add ((residual_sum_fderiv_le _ x hsumU).trans
        (Finset.sum_le_sum fun j _ => residual_sum_fderiv_le _ x (hU j)))
        (residual_sum_fderiv_le V x hV)
    _ ≤ (∑ _j : Fin n, ∑ _l : Fin n, bA) + ∑ _j : Fin n, bB :=
      add_le_add (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hUb j l)
        (Finset.sum_le_sum fun j _ => hVb j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [bA, bB, H, D, g]
      rw [hA₀v]
      ring
/-- The differentiated residual kernel has a first-moment majorant, with
constants uniform in the evaluation point on the working box. -/
 lemma ao_res_kernel_gradient_majorant (hn : 0 < n)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ P Q d : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 < d ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ ao_workSet A i, ∀ y ∈ modelDomain k (A.chart i).boundary,
        ‖fderiv ℝ (fun z => ao_res_kernel (A.chart i) (a i) t z y) x‖ ≤
          P * t ^ (-(3 : ℝ) / 2) * (ao_initialEnvelope d t (x - y) * ‖x - y‖) +
          Q * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t (x - y) := by
  let c := A.chart i
  obtain ⟨G, d, hG, hd, hmajor⟩ := ao_spatial_model_majorants hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper
  obtain ⟨L, hL, hLip⟩ := extended_principal_lipschitz c (a i)
  obtain ⟨J₀, hJ₀, h0⟩ := atlas_coeff_bounds A 0
  obtain ⟨J₁, hJ₁, h1⟩ := atlas_coeff_bounds A 1
  let J := J₀ + J₁
  have hJ : 0 ≤ J := add_nonneg (zero_le_one.trans hJ₀) (zero_le_one.trans hJ₁)
  have h0J : J₀ ≤ J := le_add_of_nonneg_right (zero_le_one.trans hJ₁)
  have h1J : J₁ ≤ J := le_add_of_nonneg_left (zero_le_one.trans hJ₀)
  let P := (n : ℝ) * (n : ℝ) * L * G
  let Q := ((n : ℝ) * (n : ℝ) + 2 * (n : ℝ)) * J * G
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨P, Q, d, hP, hQ, hd, ?_⟩
  intro t ht x hx y hy
  let g : Scalar n := fun z => chartKernel c (a i) t z y
  let U := ao_initialEnvelope d t (x - y)
  let T := t ^ (-(1 : ℝ))
  let S := t ^ (-(3 : ℝ) / 2)
  have hU : 0 ≤ U := ao_initialEnvelope_nonneg d ht.1 _
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hS : 0 ≤ S := Real.rpow_nonneg ht.1.le _
  have hA₀ : ‖(a i).matrix y - chartA c x‖ ≤ L * ‖x - y‖ := by
    rw [← (a i).agrees hx.1, norm_sub_rev x y]
    exact hLip y x
  have hA₁ : ‖iteratedFDeriv ℝ 1 (chartA c) x‖ ≤ J :=
    ((h1 i x hx.1).2.2.1).trans h1J
  have hB₀ : ‖chartB c x‖ ≤ J := by
    have h := (h0 i x hx.1).2.2.2.1
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans h0J
  have hB₁ : ‖fderiv ℝ (chartB c) x‖ ≤ J := by
    have h := (h1 i x hx.1).2.2.2.1
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans h1J
  have hg₁ : ‖fderiv ℝ g x‖ ≤ G * T * U := by
    have h := hmajor ((a i).matrix y) ((a i).elliptic y) t ht.1 x hx.2 y hy 1 (by decide)
    rw [norm_iteratedFDeriv_one] at h
    have hb : ‖fderiv ℝ g x‖ ≤ G * t ^ (-(1 : ℝ) / 2) * U := by
      have hsimpa := h
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [Nat.cast_one] at hsimpa ⊢; exact hsimpa)
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)) hG.le) hU)
  have hg₂ : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ G * T * U := by
    have h := hmajor ((a i).matrix y) ((a i).elliptic y) t ht.1 x hx.2 y hy 2 (by decide)
    rw [ao_spatial_norm_two] at h
    have he : -((2 : ℕ) : ℝ) / 2 = -(1 : ℝ) := by norm_num
    rw [he] at h
    exact h
  have hg₃ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ ≤ G * S * U := by
    have h := hmajor ((a i).matrix y) ((a i).elliptic y) t ht.1 x hx.2 y hy 3 (by decide)
    rw [ao_spatial_norm_three] at h
    have he : -((3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 := by norm_num
    rw [he] at h
    exact h
  have hb := ao_res_kernel_fderiv_le c (a i) ht.1 x y (ao_workSet_box A i hx)
  dsimp only at hb
  refine hb.trans ?_
  calc
    _ ≤ (n : ℝ) * (n : ℝ) *
        ((L * ‖x - y‖) * (G * S * U) + J * (G * T * U)) +
        (n : ℝ) * (J * (G * T * U) + J * (G * T * U)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hA₀ hg₃ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)))
          (mul_le_mul hA₁ hg₂ (norm_nonneg _) hJ)) (by positivity))
        (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hB₀ hg₂ (norm_nonneg _) hJ)
            (mul_le_mul hB₁ hg₁ (norm_nonneg _) hJ)) (Nat.cast_nonneg _))
    _ = _ := by dsimp only [P, Q, U, T, S]; ring
/-- A compactly supported weighted residual integral can be differentiated
in its evaluation coordinate. The first Gaussian moment yields the time power -1. -/
 lemma ao_res_coordinate_gradient_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ ao_workSet A i,
        let I : Scalar n := fun z => ∫ y in modelDomain k (A.chart i).boundary,
          ao_res_kernel (A.chart i) (a i) t z y *
            chartCoordinateInput (A.chart i) (A.cutoff i) f y
        DifferentiableAt ℝ I x ∧
          ‖fderiv ℝ I x‖ ≤ C * t ^ (-(1 : ℝ)) * supNorm Ω f := by
  let c := A.chart i
  let K := ao_workSet A i
  let D := modelDomain k c.boundary
  obtain ⟨P, Q, d, hP, hQ, hd, hmajor⟩ := ao_res_kernel_gradient_majorant hn A a i
  obtain ⟨B, hB, hweight⟩ := ao_input_weight_bound hΩ A i
  obtain ⟨M₀, M₁, hM₀, hM₁, hmom⟩ := ao_initial_moments (n := n) hd
  let C := B * (P * M₁ + Q * M₀)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro t ht f hf x hx
  let w := chartCoordinateInput c (A.cutoff i) f
  let F : E n × E n → ℝ := fun p => ao_res_kernel c (a i) t p.1 p.2
  let I : Scalar n := fun z => ∫ y in D, F (z, y) * w y
  have hI : I = fun z => ∫ y in K, w y • F (z, y) := by
    funext z
    calc
      _ = ∫ y in K, F (z, y) * w y := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (ao_model_measurable k c.boundary) inter_subset_right
        intro y hy
        have hw0 : w y = 0 := ao_workInput_zero A i f hy.1 hy.2
        change F (z, y) * w y = 0
        rw [hw0, mul_zero]
      _ = _ := by simp only [smul_eq_mul, mul_comm]
  have hO : IsOpen (coordBox n c.radius) := by
    have he : coordBox n c.radius = ⋂ j : Fin n, {z : E n | |z j| < c.radius} := by
      ext z
      simp [coordBox]
    rw [he]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
  have hF : ContDiffOn ℝ ∞ F (coordBox n c.radius ×ˢ univ) :=
    ao_res_kernel_smooth c (a i) ht.1
  have hxQ := ao_workSet_box A i hx
  obtain ⟨_, hder⟩ := ao_compact_integral_deriv hO (ao_workSet_compact A i)
    (ao_workInput_cont A i hf) hF hxQ
  change DifferentiableAt ℝ I x ∧ ‖fderiv ℝ I x‖ ≤ C * t ^ (-(1 : ℝ)) * supNorm Ω f
  rw [hI]
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.fderiv]
  obtain ⟨hN, hw⟩ := hweight f hf
  let N := supNorm Ω f
  let U : E n → ℝ := fun y => ao_initialEnvelope d t (x - y)
  let V : E n → ℝ := fun y => U y * ‖x - y‖
  let T := t ^ (-(1 : ℝ))
  let S := t ^ (-(3 : ℝ) / 2)
  let b₁ := B * N * (P * S)
  let b₀ := B * N * (Q * T)
  have hb₁ : 0 ≤ b₁ :=
    mul_nonneg (mul_nonneg hB hN) (mul_nonneg hP (Real.rpow_nonneg ht.1.le _))
  have hb₀ : 0 ≤ b₀ :=
    mul_nonneg (mul_nonneg hB hN) (mul_nonneg hQ (Real.rpow_nonneg ht.1.le _))
  have hU (y : E n) : 0 ≤ U y := ao_initialEnvelope_nonneg d ht.1 _
  have hV (y : E n) : 0 ≤ V y := mul_nonneg (hU y) (norm_nonneg _)
  have hbound (y : E n) (hy : y ∈ K) :
      ‖w y • ao_partial F (x, y)‖ ≤ b₁ * V y + b₀ * U y := by
    have hp : (x, y) ∈ coordBox n c.radius ×ˢ (univ : Set (E n)) := ⟨hxQ, mem_univ _⟩
    have hdF : DifferentiableAt ℝ F (x, y) :=
      (hF.contDiffAt ((hO.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
    have he : fderiv ℝ (fun z => F (z, y)) x = ao_partial F (x, y) := by
      change fderiv ℝ (F ∘ fun z : E n => (z, y)) x =
        (fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ (E n) (E n))
      exact (hdF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv
    have hm := hmajor t ht x hx y hy.2
    change ‖fderiv ℝ (fun z => F (z, y)) x‖ ≤ P * S * V y + Q * T * U y at hm
    rw [he] at hm
    rw [norm_smul]
    calc
      _ ≤ (B * N) * (P * S * V y + Q * T * U y) :=
        mul_le_mul (hw y hy) hm (norm_nonneg _) (mul_nonneg hB hN)
      _ = _ := by dsimp only [b₁, b₀]; ring
  obtain ⟨hUi, hVi, hmU, hmV⟩ := hmom t ht.1 x
  have hUi' : Integrable U := hUi
  have hVi' : Integrable V := hVi
  have hMi : Integrable (fun y => b₁ * V y + b₀ * U y) :=
    (hVi'.const_mul b₁).add (hUi'.const_mul b₀)
  have hmU' : (∫ y, U y) = M₀ := hmU
  have hmV' : (∫ y, V y) = M₁ * Real.sqrt t := hmV
  have hscale : S * Real.sqrt t = T := by
    dsimp only [S, T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht.1]
    (congr 1; ring)
  calc
    _ ≤ ∫ y in K, b₁ * V y + b₀ * U y :=
      norm_integral_le_of_norm_le hMi.integrableOn
        (ae_restrict_of_forall_mem (ao_workSet_compact A i).isClosed.measurableSet hbound)
    _ ≤ ∫ y : E n, b₁ * V y + b₀ * U y :=
      setIntegral_le_integral hMi (ae_of_all _ fun y =>
        add_nonneg (mul_nonneg hb₁ (hV y)) (mul_nonneg hb₀ (hU y)))
    _ = b₁ * (M₁ * Real.sqrt t) + b₀ * M₀ := by
      rw [integral_add (hVi'.const_mul b₁) (hUi'.const_mul b₀),
        integral_const_mul, integral_const_mul, hmV', hmU']
    _ = B * N * (P * M₁ * (S * Real.sqrt t) + Q * M₀ * T) := by
      dsimp only [b₁, b₀]
      ring
    _ = _ := by rw [hscale]; dsimp only [C, N, T]; ring
/-- On a cutoff support, the pulled-back chart function has a controlled second
ordinary derivative; the unpatched chart is used only inside its open target. -/
 lemma ao_res_pulled_hessian_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, x ∈ tsupport (A.cutoff i) →
        ‖fderiv ℝ (fderiv ℝ (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f)) x‖ ≤
          C * t ^ (-(1 : ℝ)) * supNorm Ω f := by
  let c := A.chart i
  obtain ⟨B, hB, hcoord⟩ := ao_coordinate_spatial_bounds hn hΩ A a i
  obtain ⟨L, hL, _, hchart⟩ := ao_spatial_chart_constants hΩ A i
  refine ⟨2 * B * L ^ 2, by positivity, ?_⟩
  intro t ht f hf x hx hs
  obtain ⟨z, hz, hzx⟩ := A.cutoff_working i hs
  have hzQ : z ∈ coordBox n c.radius := fun j => (hz j).trans (A.workRadius_lt i)
  have hzW : z ∈ closedCoordBox n (A.workRadius i) := fun j => (hz j).le
  have hxt : x ∈ c.target := A.cutoff_support i hs
  have hξz : c.toChart x = z := by rw [← hzx, c.left_inv z hzQ]
  have hξ : c.toChart x ∈ modelDomain k c.boundary := by
    rw [hξz]
    by_cases hb : c.boundary = true
    · rw [modelDomain, if_pos hb, coordinateHalfSpace]
      change 0 ≤ z k
      by_cases hxΩ : x ∈ Ω
      · exact ((c.boundary_domain hb z hzQ).mp (by rwa [hzx])).le
      · have hfr : x ∈ frontier Ω := ⟨hx, fun hh => hxΩ (interior_subset hh)⟩
        exact le_of_eq ((c.boundary_frontier hb z hzQ).mp (by rwa [hzx])).symm
    · simp [modelDomain, hb]
  let G := chartApprox c (a i) (A.cutoff i) t f
  let W := B * t ^ (-(1 : ℝ)) * supNorm Ω f
  have hN : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg hB (Real.rpow_nonneg ht.1.le _)) hN
  have hG : ContDiff ℝ ∞ G := ao_chart_slice A a i hf ht.1
  have hout (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDerivWithin ℝ j G univ (c.toChart x)‖ ≤ W := by
    rw [iteratedFDerivWithin_univ]
    have hc : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have hp : t ^ (-(j : ℝ) / 2) ≤ t ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith only [hc])
    exact (hcoord t ht.1 f hf (c.toChart x) hξ j (by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB) hN)
  have hin (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) :
      ‖iteratedFDerivWithin ℝ j c.toChart c.target x‖ ≤ L ^ j := by
    rw [iteratedFDerivWithin_of_isOpen j c.target_open hxt, ← hzx]
    exact (hchart j (by omega) z hzW).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hL hj)
  have h := norm_iteratedFDerivWithin_comp_le
    (g := G) (f := c.toChart) (n := 2) (x := x)
    (s := c.target) (t := univ) (C := W) (D := L)
    (contDiff_infty.mp hG 2).contDiffOn (contDiffOn_infty.mp c.smooth_to 2)
    le_rfl uniqueDiffOn_univ c.target_open.uniqueDiffOn
    (fun _ _ => mem_univ _) hxt hout hin
  rw [iteratedFDerivWithin_of_isOpen 2 c.target_open hxt, ao_spatial_norm_two] at h
  have he : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [he] at h
  change ‖fderiv ℝ (fderiv ℝ (G ∘ c.toChart)) x‖ ≤ _
  exact h.trans_eq (by dsimp only [W]; ring)
/-- The residual integral's first spatial derivative and the pulled chart's
second derivative have the same integrable-kernel gain needed in P09. -/
theorem chartApprox_residual_first_order_support_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, x ∈ tsupport (A.cutoff i) →
        let c := A.chart i
        let I : Scalar n := fun v => ∫ y in modelDomain k c.boundary,
          ((∑ j : Fin n, ∑ l : Fin n, ((a i).matrix y j l - chartA c (c.toChart v) j l) *
            fderiv ℝ (fderiv ℝ (fun z => chartKernel c (a i) t z y)) (c.toChart v)
              (coordBasis n j) (coordBasis n l)) -
            ∑ j : Fin n, chartB c (c.toChart v) j *
              fderiv ℝ (fun z => chartKernel c (a i) t z y) (c.toChart v)
                (coordBasis n j)) * chartCoordinateInput c (A.cutoff i) f y
        DifferentiableAt ℝ I x ∧
          ‖fderiv ℝ I x‖ ≤ C * t ^ (-(1 : ℝ)) * supNorm Ω f ∧
          ‖fderiv ℝ (fderiv ℝ (pulledChartApprox c (a i) (A.cutoff i) t f)) x‖ ≤
            C * t ^ (-(1 : ℝ)) * supNorm Ω f := by
  let c := A.chart i
  obtain ⟨B, hB, hb⟩ := ao_res_coordinate_gradient_bound hn hΩ A a i
  obtain ⟨D, hD, hd⟩ := ao_res_pulled_hessian_bound hn hΩ A a i
  obtain ⟨L, hL, _, hchart⟩ := ao_spatial_chart_constants hΩ A i
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let C := B * L + D
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro t ht f hf x hx hs
  obtain ⟨z, hz, hzx⟩ := A.cutoff_working i hs
  have hzQ : z ∈ coordBox n c.radius := fun j => (hz j).trans (A.workRadius_lt i)
  have hzW : z ∈ closedCoordBox n (A.workRadius i) := fun j => (hz j).le
  have hxt : x ∈ c.target := A.cutoff_support i hs
  have hξz : c.toChart x = z := by rw [← hzx, c.left_inv z hzQ]
  have hξ : c.toChart x ∈ ao_workSet A i := by
    rw [hξz]
    refine ⟨hzW, ?_⟩
    change z ∈ modelDomain k c.boundary
    by_cases hc : c.boundary = true
    · rw [modelDomain, if_pos hc, coordinateHalfSpace]
      change 0 ≤ z k
      by_cases hxΩ : x ∈ Ω
      · exact ((c.boundary_domain hc z hzQ).mp (by rwa [hzx])).le
      · have hfr : x ∈ frontier Ω := ⟨hx, fun hh => hxΩ (interior_subset hh)⟩
        exact le_of_eq ((c.boundary_frontier hc z hzQ).mp (by rwa [hzx])).symm
    · simp [modelDomain, hc]
  obtain ⟨hId, hIb⟩ := hb t ht f hf (c.toChart x) hξ
  let I : Scalar n := fun v => ∫ y in modelDomain k c.boundary,
    ao_res_kernel c (a i) t v y * chartCoordinateInput c (A.cutoff i) f y
  have hId' : DifferentiableAt ℝ I (c.toChart x) := hId
  have hto : DifferentiableAt ℝ c.toChart x :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds hxt)).differentiableAt (by simp)
  have htoL : ‖fderiv ℝ c.toChart x‖ ≤ L := by
    rw [← hzx]
    have h := hchart 1 (by decide) z hzW
    rw [norm_iteratedFDeriv_one] at h
    exact h
  have hN : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hT : 0 ≤ t ^ (-(1 : ℝ)) := Real.rpow_nonneg ht.1.le _
  have hmul {q : ℝ} (hq : q ≤ C) :
      q * t ^ (-(1 : ℝ)) * supNorm Ω f ≤ C * t ^ (-(1 : ℝ)) * supNorm Ω f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hT) hN
  change DifferentiableAt ℝ (I ∘ c.toChart) x ∧
    ‖fderiv ℝ (I ∘ c.toChart) x‖ ≤ C * t ^ (-(1 : ℝ)) * supNorm Ω f ∧
    ‖fderiv ℝ (fderiv ℝ (pulledChartApprox c (a i) (A.cutoff i) t f)) x‖ ≤ _
  refine ⟨hId'.comp x hto, ?_, (hd t ht f hf x hx hs).trans
    (hmul (le_add_of_nonneg_left (mul_nonneg hB hL0)))⟩
  rw [(hId'.hasFDerivAt.comp x hto.hasFDerivAt).fderiv]
  calc
    _ ≤ ‖fderiv ℝ I (c.toChart x)‖ * ‖fderiv ℝ c.toChart x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (B * t ^ (-(1 : ℝ)) * supNorm Ω f) * L :=
      mul_le_mul hIb htoL (norm_nonneg _) (mul_nonneg (mul_nonneg hB hT) hN)
    _ = (B * L) * t ^ (-(1 : ℝ)) * supNorm Ω f := by ring
    _ ≤ _ := hmul (le_add_of_nonneg_right hD)
end
end Chemotaxis.HigherDim.Existence
end


