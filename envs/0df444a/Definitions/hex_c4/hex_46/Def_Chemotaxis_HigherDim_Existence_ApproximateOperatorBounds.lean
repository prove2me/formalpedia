-- Prove2me | Definitions.hex_c4.hex_46.Def_Chemotaxis_HigherDim_Existence_ApproximateOperatorBounds
-- name    : Chemotaxis_HigherDim_Existence_ApproximateOperatorBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:30:12.111339+00:00
-- url     : https://prove2.me/theorems/c446257a-7fad-5d3d-befc-f16f80e1d3f2
-- title:
--   Patched Gaussian approximate heat operator on a smooth bounded domain: smoothness, Neumann condition, initial convergence and time-derivative bounds
-- statement:
--   Throughout, $\Omega\subset\mathbb R^n$ is a smooth bounded domain with defining function $\varphi$, $\|f\|_\infty=\sup_{\overline\Omega}|f|$, and derivative norms are operator norms. The setting is a finite normal atlas, recalled and not defined here. It consists of charts $\Phi_i$ with inverses $\Psi_i$ on the open coordinate box $\{|z_j|<r_i\ \forall j\}$, smooth cutoffs $\chi_i$ forming a square partition on $\overline\Omega$ (so $|\chi_i|\le1$ there), a working radius $s_i<r_i$, and extended principal coefficients $a_i$, which are smooth, symmetric and uniformly elliptic with constants $0<\lambda_i\le\Lambda_i$. The model domain $\mathcal D_i$ is $\mathbb R^n$ for an interior chart and a closed half-space $\{\eta_k\ge0\}$ for a boundary chart. The source-frozen kernel $K_i(t,\xi,\eta)$ is the Gaussian with matrix $a_i(\eta)$, centered at the source $\eta$, together with its reflection in the $k$-th coordinate for a boundary chart. The coordinate input is $w_i(\eta)=\chi_i(\Psi_i\eta)f(\Psi_i\eta)$ on the open box and $0$ elsewhere. The local operator is $(S_i(t)f)(\xi)=\int_{\mathcal D_i}K_i(t,\xi,\eta)w_i(\eta)\,d\eta$. For $d>0$ and $t>0$ the Gaussian envelope is $E_d(t,z)=t^{-n/2}\exp(-d|z|^2/t)$, which is defined in this bundle.
--
--   The following objects are defined. The pulled-back local operator is $(S_i^{\Phi}(t)f)(x)=(S_i(t)f)(\Phi_i(x))$. The patched approximate heat operator, built from the square partition, is
--   $$
--   (P(t)f)(x)=\sum_i\chi_i(x)\,(S_i^{\Phi}(t)f)(x).
--   $$
--   Its pointwise time derivative is $(P_1(t)f)(x)=\frac{d}{dt}(P(t)f)(x)$, taken as the ordinary derivative in $t$ with the convention that it is $0$ where the derivative does not exist. The working region of chart $i$ is the compact set $W_i=\{|z_j|\le s_i\ \forall j\}\cap\mathcal D_i$. The patched kernel, which has the output cutoff built in, is
--   $$
--   F_i\bigl((t,x),y\bigr)=\chi_i(x)\,K_i\bigl(t,\Phi_i(x),y\bigr).
--   $$
--   For a compact set $K$, a weight $w$ and a kernel $F$ with values in a normed space $V$, the compact weighted integral with time and evaluation point as parameters is $\mathcal J(K,w,F)(t,x)=\int_K w(y)\,F((t,x),y)\,dy$. For a joint kernel $F$ on $X\times\mathbb R^n$ the first-variable derivative is the Fréchet derivative of $F$ composed with the inclusion of $X$. When $X=\mathbb R\times\mathbb R^n$ this is split into two pieces. The spatial partial $\partial_xF$ is the first-variable derivative restricted to the spatial input, and the time partial $\partial_tF$ is the first-variable derivative evaluated at the unit time direction. Two further kernels are $H_i=\partial_x\partial_xF_i$, the spatial Hessian kernel valued in bilinear forms, and $\partial_tF_i$, the scalar time-partial kernel. Finally the ordinary spatial Hessian slice is $D^2\bigl(P(u)f\bigr)$, the derivative of the derivative of $x\mapsto (P(u)f)(x)$.
--
--   The remaining statements are auxiliary facts, grouped by theme.
--
--   Elementary structure. The open coordinate boxes and the model domains are measurable, the model domains are closed, closed boxes are compact, the working region $W_i$ is compact and lies inside the open chart box, and a coordinate in the model domain and the open box represents a point of $\overline\Omega$. The cutoff vanishes identically near every point outside its topological support. For continuous $f$ on $\overline\Omega$ the coordinate input is continuous on $W_i$ and vanishes on $\mathcal D_i\setminus W_i$, so restricting the chart integral to $W_i$ changes no values.
--
--   Algebraic properties. For $n>0$, $t>0$ and $f$ continuous on $\overline\Omega$, the integrand of the chart integral is integrable on $\mathcal D_i$ for every evaluation point, so the chart integral is absolutely convergent. For $t>0$ and $f,g$ continuous on $\overline\Omega$, $P(t)(f+g)=P(t)f+P(t)g$, and for every real $r$ and every $t>0$, $P(t)(rf)=rP(t)f$.
--
--   Differentiation under the integral. For a smooth joint kernel $F$ on $U\times\mathbb R^n$ with $U$ open, the first-variable derivative is again smooth. If $K$ is compact and $w$ is continuous on $K$, then $x\mapsto\int_K w(y)F(x,y)\,dy$ has Fréchet derivative $\int_K w(y)\,\partial F(x,y)\,dy$ at every $x\in U$, with the weight $w$ never differentiated, and it is $C^m$ on $U$ for every finite $m$. The source-frozen kernel is jointly $C^\infty$ in $(t,\xi,\eta)$ on $t>0$, and so are the patched kernel, the Hessian kernel, the time-partial kernel, and the spatial and time partials of any smooth kernel. For $t>0$ the chart integral is jointly $C^\infty$ in $(t,\xi)$, its spatial slice is $C^\infty$, and the pulled-back chart function is $C^\infty$ on the chart target. For $t>0$ the spatial derivative of $\mathcal J(K,w,F)(t,\cdot)$ is $\mathcal J(K,w,\partial_xF)(t,\cdot)$ and its time derivative is $\mathcal J(K,w,\partial_tF)$. The joint partials agree with the ordinary derivatives with the other variables fixed. If $F$ is continuous on the positive-time locus and $K,S$ are compact, then for $t>0$ and $\eta>0$ there is a neighbourhood of $t$ on which $\|\mathcal J(K,w,F)(s,x)-\mathcal J(K,w,F)(t,x)\|\le\eta D$ for every $x$ in a given compact set and every continuous $w$ with $|w|\le D$ on $K$. Combining these, the approximate operator and its jets are finite sums of such integrals
--   $$
--   P(t)f=\sum_i\mathcal J(W_i,w_i,F_i)(t,\cdot),\quad D(P(t)f)=\sum_i\mathcal J(W_i,w_i,\partial_xF_i)(t,\cdot),\quad D^2(P(t)f)=\sum_i\mathcal J(W_i,w_i,H_i)(t,\cdot),
--   $$
--   $$
--   P_1(t)f=\sum_i\mathcal J(W_i,w_i,\partial_tF_i)(t,\cdot),
--   $$
--   where the representation of $P(t)f$ holds for every $t$ and the others for every $t>0$. For each $t>0$ the function $P(t)f$ and its first derivative are $C^\infty$. There is also a constant $B\ge0$ independent of $f$ with $|w_i|\le B\|f\|_\infty$ on $W_i$ for every $f$ continuous on $\overline\Omega$.
--
--   Smoothness and the Neumann condition. The map $(t,x)\mapsto(P(t)f)(x)$ is $C^\infty$ on $(0,\infty)\times\mathbb R^n$, including across the physical boundary. For $t>0$ the function $P(t)f$ satisfies the homogeneous Neumann condition, meaning that for every $x\in\partial\Omega$ the derivative of $P(t)f$ within $\overline\Omega$ at $x$ in the direction $\nabla\varphi(x)$ vanishes. Underlying this, on a boundary chart the chart integral has $\partial_{\xi_k}(S_i(t)f)(\xi)=0$ whenever $\xi_k=0$.
--
--   Initial convergence. The envelope is nonnegative for $t>0$ and decreases when the decay constant or the norm of its argument increases. For $0<\lambda\le\Lambda$ there are $C,d>0$ such that for all symmetric $M,N$ with ellipticity constants $\lambda,\Lambda$, all $t>0$ and all $\xi,y$ in the model domain, the model Gaussians satisfy
--   $$
--   |g_M^{\rm model}(t,\xi,y)|\le C\,E_d(t,\xi-y),\qquad |g_M^{\rm model}(t,\xi,y)-g_N^{\rm model}(t,\xi,y)|\le C\,\|M-N\|\,E_d(t,\xi-y),
--   $$
--   with the maximum entry norm on matrices. The radial Gaussian $\exp(-d|y|^2)$ and its first absolute moment are integrable. Whenever $\exp(-d|z|^2)|z|^m$ is integrable for an integer $m\ge0$, translation and parabolic scaling give integrability of $E_d(t,\xi-y)|\xi-y|^m$ and $\int E_d(t,\xi-y)|\xi-y|^m\,dy=t^{m/2}\int\exp(-d|z|^2)|z|^m\,dz$. There are $M_0,M_1\ge0$ depending only on $d$ with $\int E_d(t,\xi-y)\,dy=M_0$ and $\int E_d(t,\xi-y)|\xi-y|\,dy=M_1\sqrt t$ for all $t>0$ and $\xi$. For continuous $f$ the coordinate input is bounded on $\mathcal D_i$ by some $B_f$, and for every $e>0$ there is $L\ge0$ with $|w_i(y)-w_i(\xi)|\le e+L|\xi-y|$ for $\xi\in W_i$ and $y\in\mathcal D_i$. For every $\varepsilon>0$ there is $K_\varepsilon\ge0$ with $|(S_i(t)f)(\xi)-w_i(\xi)|\le\varepsilon+K_\varepsilon\sqrt t$ for all $t>0$ and $\xi\in W_i$, obtained by subtracting the frozen unit-mass integral rather than assuming unit mass. If $x\in\overline\Omega$ and $\chi_i(x)\ne0$ then $\Phi_i(x)\in W_i$ and $w_i(\Phi_i(x))=\chi_i(x)f(x)$. The consequence is strong initial convergence, namely that for every $f$ continuous on $\overline\Omega$,
--   $$
--   \sup_{x\in\overline\Omega}\bigl|(P(t)f)(x)-f(x)\bigr|\longrightarrow0\qquad(t\downarrow0).
--   $$
--   This is strong convergence for each fixed $f$ and not convergence in operator norm to the identity.
--
--   Time continuity of jets. For $n>0$, $t>0$ and $\varepsilon>0$ there is $\rho>0$ such that for all $s>0$ with $|s-t|<\rho$ and all $f$ continuous on $\overline\Omega$,
--   $$
--   \bigl\|P(s)f-P(t)f\bigr\|_{C^2(\overline\Omega)}+\sup_{\overline\Omega}\bigl|P_1(s)f-P_1(t)f\bigr|\le\varepsilon\,\|f\|_\infty ,
--   $$
--   where $\|\cdot\|_{C^2(\overline\Omega)}$ is the supremum norm plus the supremum norms of the first and second derivatives taken within $\overline\Omega$. This rests on three general facts about finite sums of compact weighted kernel integrals with smooth kernels on the positive-time locus, valid with values in any complete normed space. First, such a sum with the weights $w_i$ has, near each positive time $t$, a modulus in $s$ of the form $\|\sum_i\mathcal J(W_i,w_i,J_i)(s,x)-\sum_i\mathcal J(W_i,w_i,J_i)(t,x)\|\le\varepsilon\|f\|_\infty$ uniformly over $x\in\overline\Omega$ and over all continuous $f$. Second, if a family of functions is represented as such a sum at a time $u>0$ then its derivative in the evaluation variable is the sum with the spatial partials of the kernels. Third, applying this to a represented family gives for the spatial derivative a modulus of the same kind, uniform over continuous inputs. The Hessian slice has, at every positive time, the representation by the Hessian kernel, and the ordinary time derivative has the representation by the time-partial kernel. With these, at every positive time $t$ and for every $\varepsilon>0$ there is $\rho>0$ such that for $s>0$, $|s-t|<\rho$, every continuous $f$ and every $x\in\overline\Omega$,
--   $$
--   \bigl\|D^3(P(s)f)(x)-D^3(P(t)f)(x)\bigr\|\le\varepsilon\|f\|_\infty,\qquad \bigl\|DP_1(s)f(x)-DP_1(t)f(x)\bigr\|\le\varepsilon\|f\|_\infty .
--   $$
--   Finally, if two ambient functions are smooth with smooth first derivatives, then the first and second derivatives within $\overline\Omega$ of their difference are, on $\overline\Omega$, the ordinary differences of their first and second derivatives.
--
--   Time-derivative bounds. A Gaussian with fixed positive-determinant matrix is differentiable in time and its time derivative is smooth in space. For $n>0$ and $0<\lambda\le\Lambda$ there are $C,d>0$ such that for every symmetric $M$ with ellipticity constants $\lambda,\Lambda$, with $G(z)=\partial_t g^{\rm model}_M(t,z,y)$, $G$ is differentiable at $\xi$ and for $t>0$ and $\xi,y$ in the model domain $\|G(\xi)\|\le C\,t^{-1}E_d(t,\xi-y)$ and $\|DG(\xi)\|\le C\,t^{-3/2}E_d(t,\xi-y)$. At positive time the patched time partial equals $\chi_i(x)$ times the ordinary coordinate time derivative of the kernel at $\Phi_i(x)$. There are constants $C',d>0$ with, for all $t\in(0,1]$, $x\in\overline\Omega$ and $y\in W_i$,
--   $$
--   |\partial_tF_i((t,x),y)|\le C'\,t^{-1}E_d(t,\Phi_i(x)-y),\qquad \|\partial_x\partial_tF_i((t,x),y)\|\le C'\,t^{-3/2}E_d(t,\Phi_i(x)-y).
--   $$
--   If $K$ is compact, $|w|\le B$ on $K$, $\|F((t,x),y)\|\le D'\,E_d(t,\xi-y)$ for $y\in K$ and a base point $\xi$, and $\int E_d(t,\xi-y)\,dy=M$, then $\|\mathcal J(K,w,F)(t,x)\|\le B\,D'\,M$, independently of the size of $K$. Each chart contribution to the time jets is bounded by $C\,t^{-1}\|f\|_\infty$ for $\mathcal J(W_i,w_i,\partial_tF_i)(t,x)$ and by $C\,t^{-3/2}\|f\|_\infty$ for $\mathcal J(W_i,w_i,\partial_x\partial_tF_i)(t,x)$, with $C$ independent of $f$, $t\in(0,1]$ and $x$. Summing gives the uncancelled time estimate that there is $C>0$ with, for $t\in(0,1]$ and $f$ continuous on $\overline\Omega$,
--   $$
--   \sup_{\overline\Omega}|P_1(t)f|\le C\,t^{-1}\|f\|_\infty,\qquad \sup_{\overline\Omega}\|D P_1(t)f\|\le C\,t^{-3/2}\|f\|_\infty .
--   $$
--   Two general routine facts also appear, namely that nonnegative pointwise bounds pass to the supremum over $\overline\Omega$ and that a sum of $N$ differences each of norm at most $C$ has norm at most $NC$.
--
--   The mathematical role of this bundle is to construct and regularize the patched Gaussian approximate heat operator for the Neumann heat problem on a smooth bounded domain. It shows that the operator is linear on continuous data, jointly smooth for positive time across the boundary, exactly satisfies the homogeneous Neumann condition, converges strongly to the initial data, has norm-continuous second spatial and time jets at positive times, and obeys the parabolic derivative bounds for the time derivative and its spatial derivative. These properties are the inputs to the later treatment of the heat residual and to the Volterra correction.
-- source:
--   Chemotaxis/HigherDim/Existence/ApproximateOperatorBounds.lean, lines 22-2506, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6f.hex_2c.Def_Chemotaxis_HigherDim_Existence_ChartCoefficients
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
/-- Pull a local coordinate operator back to the ambient spatial variable. -/
def pulledChartApprox (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) (χ : Scalar n)
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  chartApprox c a χ t f (c.toChart x)
/-- The approximate heat operator constructed from the square partition. -/
def approxOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  ∑ i : Fin A.count,
    A.cutoff i x * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x
/-- Its pointwise time derivative; the derivative theorem proves that this
total Lean definition has its intended value at every positive time. -/
def timeApproxOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  deriv (fun s : ℝ => approxOp A a s f x) t
/-- The open coordinate source box is measurable. -/
 lemma ao_box_measurable (r : ℝ) : MeasurableSet (coordBox n r) := by
  have he : coordBox n r = ⋂ j : Fin n, {z : E n | |z j| < r} := by
    ext z
    simp [coordBox]
  rw [he]
  apply IsOpen.measurableSet
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
/-- Each model integration domain is measurable. -/
lemma ao_model_measurable (k : Fin n) (b : Bool) :
    MeasurableSet (modelDomain k b) := by
  by_cases hb : b = true
  · rw [modelDomain, if_pos hb, coordinateHalfSpace]
    exact (isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k)).measurableSet
  · simp [modelDomain, hb]
/-- A valid coordinate source in the model domain represents a point of the closed domain. -/
lemma ao_source_mem_closure (c : NormalChart Ω φ k) {η : E n}
    (hηQ : η ∈ coordBox n c.radius) (hηD : η ∈ modelDomain k c.boundary) :
    c.ofChart η ∈ closure Ω := by
  by_cases hb : c.boundary = true
  · have hη0 : 0 ≤ η k := by
      simpa only [modelDomain, if_pos hb, coordinateHalfSpace, mem_ofPred_eq] using hηD
    by_cases hz : η k = 0
    · exact frontier_subset_closure ((c.boundary_frontier hb η hηQ).2 hz)
    · have hηpos : 0 < η k := lt_of_le_of_ne hη0 (fun he => hz he.symm)
      exact subset_closure ((c.boundary_domain hb η hηQ).2 hηpos)
  · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
    exact subset_closure (c.interior_domain hb' (c.maps_of hηQ))
/-- P05: each local coordinate integral is absolutely integrable. -/
theorem chartApprox_integrable (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {t : ℝ} (ht : 0 < t)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) (ξ : E n) :
    IntegrableOn
      (fun η => chartKernel (A.chart i) (a i) t ξ η *
        chartCoordinateInput (A.chart i) (A.cutoff i) f η)
      (modelDomain k (A.chart i).boundary) := by
  classical
  let c := A.chart i
  let χ := A.cutoff i
  let Q := coordBox n c.radius
  let D := modelDomain k c.boundary
  let F (y : E n) := chartPhysicalKernel c (a i) χ t ξ y * f y
  let G (z : E n) := chartKernel c (a i) t ξ z * chartCoordinateInput c χ f z
  have hFint : IntegrableOn F Ω :=
    (chartApprox_eq_physical_integral hn hΩ A a i ht hf ξ).1
  have hFint' : IntegrableOn F (c.target ∩ Ω) :=
    hFint.mono_set inter_subset_right
  have hcov : IntegrableOn (fun z => chartJacobian c z * F (c.ofChart z)) (Q ∩ D) :=
    (chart_integral_change_of_variables hn hΩ c hFint').1
  have hQ : MeasurableSet Q := ao_box_measurable c.radius
  have hD : MeasurableSet D := ao_model_measurable k c.boundary
  have heq : EqOn G (fun z => chartJacobian c z * F (c.ofChart z)) (Q ∩ D) := by
    intro z hz
    have hzQ : z ∈ coordBox n c.radius := hz.1
    have hzt : c.ofChart z ∈ c.target := c.maps_of hzQ
    have hJ : chartJacobian c z ≠ 0 := (chartJacobian_pos c hzQ).ne'
    dsimp only [G, F]
    rw [chartCoordinateInput, if_pos hzQ, chartPhysicalKernel, if_pos hzt, c.left_inv z hzQ]
    field_simp [hJ]
  have hGint : IntegrableOn G (Q ∩ D) := hcov.congr_fun heq.symm (hQ.inter hD)
  have hI : IntegrableOn ((Q ∩ D).indicator G) D :=
    (hGint.integrable_indicator (hQ.inter hD)).integrableOn
  change IntegrableOn G D
  apply hI.congr_fun _ hD
  intro z hzD
  by_cases hzQ : z ∈ Q
  · exact Set.indicator_of_mem (s := Q ∩ D) ⟨hzQ, hzD⟩ G
  · have hz : z ∉ Q ∩ D := fun h => hzQ h.1
    have hzQ' : z ∉ coordBox n c.radius := hzQ
    simp [Set.indicator, hz, G, chartCoordinateInput, hzQ']
/-- P05: additivity, with integrability supplied by continuity on the compact
closed domain. -/
theorem approxOp_add (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f g : Scalar n}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)) :
    approxOp A a t (fun x => f x + g x) =
      fun x => approxOp A a t f x + approxOp A a t g x := by
  classical
  funext x
  unfold approxOp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let c := A.chart i
  let χ := A.cutoff i
  let D := modelDomain k c.boundary
  let ξ := c.toChart x
  let G (u : Scalar n) (η : E n) :=
    chartKernel c (a i) t ξ η * chartCoordinateInput c χ u η
  have hfint : IntegrableOn (G f) D := chartApprox_integrable hn hΩ A a i ht hf ξ
  have hgint : IntegrableOn (G g) D := chartApprox_integrable hn hΩ A a i ht hg ξ
  have he : G (fun y => f y + g y) = fun η => G f η + G g η := by
    funext η
    by_cases hη : η ∈ coordBox n c.radius
    · simp only [G, chartCoordinateInput, if_pos hη]
      ring
    · simp [G, chartCoordinateInput, hη]
  change χ x * (∫ η in D, G (fun y => f y + g y) η) =
    χ x * (∫ η in D, G f η) + χ x * (∫ η in D, G g η)
  rw [he, integral_add hfint hgint, mul_add]
/-- P05: homogeneity of the approximate operator. -/
theorem approxOp_smul (_hn : 0 < n)
    (_hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (_ht : 0 < t) {f : Scalar n}
    (_hf : ContinuousOn f (closure Ω)) (r : ℝ) :
    approxOp A a t (fun x => r * f x) =
      fun x => r * approxOp A a t f x := by
  classical
  funext x
  unfold approxOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let c := A.chart i
  let χ := A.cutoff i
  let D := modelDomain k c.boundary
  let ξ := c.toChart x
  let G (u : Scalar n) (η : E n) :=
    chartKernel c (a i) t ξ η * chartCoordinateInput c χ u η
  have he : G (fun y => r * f y) = fun η => r * G f η := by
    funext η
    by_cases hη : η ∈ coordBox n c.radius
    · simp only [G, chartCoordinateInput, if_pos hη]
      ring
    · simp [G, chartCoordinateInput, hη]
  change χ x * (∫ η in D, G (fun y => r * f y) η) =
    r * (χ x * (∫ η in D, G f η))
  rw [he, integral_const_mul]
  ring
/-- Closed working boxes are compact in the Euclidean coordinate space. -/
lemma ao_closed_box_compact (r : ℝ) : IsCompact (closedCoordBox n r) := by
  let e : E n ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  let K : Set (Fin n → ℝ) := {w | ∀ j, w j ∈ Icc (-r) r}
  have hK : IsCompact K := isCompact_pi_infinite (fun _ : Fin n => isCompact_Icc)
  have he : closedCoordBox n r = e.symm '' K := by
    ext z
    constructor
    · intro hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      intro j
      exact abs_le.mp (hz j)
    · rintro ⟨w, hw, rfl⟩
      intro j
      exact abs_le.mpr (hw j)
  rw [he]
  exact hK.image e.symm.continuous
/-- The model domain is closed, including for a boundary chart. -/
 lemma ao_model_closed (k : Fin n) (b : Bool) :
    IsClosed (modelDomain k b) := by
  by_cases hb : b = true
  · rw [modelDomain, if_pos hb, coordinateHalfSpace]
    exact isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k)
  · simp [modelDomain, hb]
/-- The actual source of the cutoff integral is a compact working region. -/
def ao_workSet (A : NormalAtlas Ω φ k) (i : Fin A.count) : Set (E n) :=
  closedCoordBox n (A.workRadius i) ∩ modelDomain k (A.chart i).boundary
/-- Compactness of the working region. -/
lemma ao_workSet_compact (A : NormalAtlas Ω φ k) (i : Fin A.count) :
    IsCompact (ao_workSet A i) :=
  (ao_closed_box_compact _).inter_right (ao_model_closed k (A.chart i).boundary)
/-- The working region lies strictly inside the coordinate source. -/
lemma ao_workSet_box (A : NormalAtlas Ω φ k) (i : Fin A.count) :
    ao_workSet A i ⊆ coordBox n (A.chart i).radius := by
  intro y hy
  exact closedCoordBox_subset_coordBox (A.workRadius_pos i).le
    (A.workRadius_lt i) hy.1
/-- The zero extension is continuous on the compact working region. -/
lemma ao_workInput_cont (A : NormalAtlas Ω φ k) (i : Fin A.count)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContinuousOn (chartCoordinateInput (A.chart i) (A.cutoff i) f)
      (ao_workSet A i) := by
  let c := A.chart i
  have ho : ContinuousOn c.ofChart (ao_workSet A i) :=
    c.smooth_of.continuousOn.mono (ao_workSet_box A i)
  have hm : MapsTo c.ofChart (ao_workSet A i) (closure Ω) :=
    fun y hy => ao_source_mem_closure c (ao_workSet_box A i hy) hy.2
  have hc : ContinuousOn (fun y => A.cutoff i (c.ofChart y) * f (c.ofChart y))
      (ao_workSet A i) :=
    ((A.cutoff_smooth i).continuous.comp_continuousOn ho).mul (hf.comp ho hm)
  refine hc.congr ?_
  intro y hy
  change chartCoordinateInput c (A.cutoff i) f y = _
  rw [chartCoordinateInput, if_pos (ao_workSet_box A i hy)]
/-- The coordinate input vanishes off the working region in the model domain. -/
lemma ao_workInput_zero (A : NormalAtlas Ω φ k) (i : Fin A.count)
    (f : Scalar n) {y : E n}
    (hy : y ∈ modelDomain k (A.chart i).boundary)
    (hK : y ∉ ao_workSet A i) :
    chartCoordinateInput (A.chart i) (A.cutoff i) f y = 0 := by
  classical
  let c := A.chart i
  by_cases hQ : y ∈ coordBox n c.radius
  · have hχ : A.cutoff i (c.ofChart y) = 0 := by
      by_contra hne
      have hs : c.ofChart y ∈ tsupport (A.cutoff i) := subset_closure hne
      obtain ⟨z, hz, he⟩ := A.cutoff_working i hs
      have hzQ : z ∈ coordBox n c.radius := by
        intro j
        exact (hz j).trans (A.workRadius_lt i)
      have hzy : z = y := by
        calc
          z = c.toChart (c.ofChart z) := (c.left_inv z hzQ).symm
          _ = c.toChart (c.ofChart y) := congrArg c.toChart he
          _ = y := c.left_inv y hQ
      subst z
      exact hK ⟨fun j => (hz j).le, hy⟩
    change chartCoordinateInput c (A.cutoff i) f y = 0
    rw [chartCoordinateInput, if_pos hQ, hχ, zero_mul]
  · change chartCoordinateInput c (A.cutoff i) f y = 0
    simp [chartCoordinateInput, hQ]
/-- Restricting the coordinate integral to the working region changes no values. -/
lemma ao_chart_restrict (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) (t : ℝ) (f : Scalar n) (ξ : E n) :
    chartApprox (A.chart i) (a i) (A.cutoff i) t f ξ =
      ∫ y in ao_workSet A i, chartCoordinateInput (A.chart i) (A.cutoff i) f y •
        chartKernel (A.chart i) (a i) t ξ y := by
  classical
  unfold chartApprox
  calc
    _ = ∫ y in ao_workSet A i,
        chartKernel (A.chart i) (a i) t ξ y *
          chartCoordinateInput (A.chart i) (A.cutoff i) f y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (ao_model_measurable k (A.chart i).boundary) inter_subset_right
      intro y hy
      rw [ao_workInput_zero A i f hy.1 hy.2, mul_zero]
    _ = _ := by simp only [smul_eq_mul, mul_comm]
/-- The derivative of a joint kernel in its first variable. -/
def ao_partial {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : X × E n → V)
    (p : X × E n) : X →L[ℝ] V :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X (E n))
/-- The first-variable derivative of a smooth joint kernel remains smooth. -/
 lemma ao_partial_smooth {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set X} (hU : IsOpen U)
    {F : X × E n → V} (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (ao_partial F) (U ×ˢ univ) := by
  have hOpen : IsOpen (U ×ˢ (univ : Set (E n))) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ univ) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hOpen).mp hF).2
  let L : ((X × E n) →L[ℝ] V) →L[ℝ] (X →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ X (X × E n) V).flip
      (ContinuousLinearMap.inl ℝ X (E n))
  exact L.contDiff.comp_contDiffOn hd
/-- Compact source and local compact parameter sets justify differentiation
under the weighted integral, without differentiating the source weight. -/
lemma ao_compact_integral_deriv {X V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set X} (hU : IsOpen U) {K : Set (E n)} (hK : IsCompact K)
    {w : E n → ℝ} (hw : ContinuousOn w K) {F : X × E n → V}
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) {x : X} (hx : x ∈ U) :
    IntegrableOn (fun y => w y • ao_partial F (x, y)) K ∧
      HasFDerivAt (fun v => ∫ y in K, w y • F (v, y))
        (∫ y in K, w y • ao_partial F (x, y)) x := by
  let G := ao_partial F
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ univ) := ao_partial_smooth hU hF
  have hOpen : IsOpen (U ×ˢ (univ : Set (E n))) := hU.prod isOpen_univ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hFc (v : X) (hv : v ∈ U) :
      ContinuousOn (fun y => w y • F (v, y)) K := by
    have hc : Continuous (fun y : E n => (v, y)) :=
      continuous_const.prodMk continuous_id
    exact hw.smul (hF.continuousOn.comp hc.continuousOn
      (fun _ _ => ⟨hv, mem_univ _⟩))
  have hGc (v : X) (hv : v ∈ U) :
      ContinuousOn (fun y => w y • G (v, y)) K := by
    have hc : Continuous (fun y : E n => (v, y)) :=
      continuous_const.prodMk continuous_id
    exact hw.smul (hG.continuousOn.comp hc.continuousOn
      (fun _ _ => ⟨hv, mem_univ _⟩))
  have hi : IntegrableOn (fun y => w y • G (x, y)) K :=
    (hGc x hx).integrableOn_compact hK
  refine ⟨hi, ?_⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let S := Metric.closedBall x (δ / 2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSn : S ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by linarith)
  have hSU : S ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hδU
  let N : X × E n → ℝ := fun p => ‖w p.2 • G p‖
  have hc : ContinuousOn N (S ×ˢ K) := by
    have hw' : ContinuousOn (fun p : X × E n => w p.2) (S ×ˢ K) :=
      hw.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have hg' : ContinuousOn G (S ×ˢ K) :=
      hG.continuousOn.mono (fun _ hp => ⟨hSU hp.1, mem_univ _⟩)
    exact (hw'.smul hg').norm
  obtain ⟨M, hM⟩ := (hS.prod hK).bddAbove_image hc
  have hMi : Integrable (fun _ : E n => M) (volume.restrict K) :=
    (continuousOn_const : ContinuousOn (fun _ : E n => M) K).integrableOn_compact hK
  have hBound : ∀ᵐ y ∂(volume.restrict K),
      ∀ v ∈ S, ‖w y • G (v, y)‖ ≤ M := by
    refine ae_restrict_of_forall_mem hKm ?_
    intro y hy v hv
    have hp : (v, y) ∈ S ×ˢ K := ⟨hv, hy⟩
    have hmem : N (v, y) ∈ N '' (S ×ˢ K) := ⟨(v, y), hp, rfl⟩
    change N (v, y) ≤ M
    exact hM hmem
  have hMeas : ∀ᶠ v in 𝓝 x,
      AEStronglyMeasurable (fun y => w y • F (v, y)) (volume.restrict K) := by
    filter_upwards [hU.mem_nhds hx] with v hv
    exact (hFc v hv).aestronglyMeasurable hKm
  have hFi : IntegrableOn (fun y => w y • F (x, y)) K :=
    (hFc x hx).integrableOn_compact hK
  have hDiff : ∀ᵐ y ∂(volume.restrict K), ∀ v ∈ S,
      HasFDerivAt (fun z : X => w y • F (z, y)) (w y • G (v, y)) v := by
    refine ae_restrict_of_forall_mem hKm ?_
    intro y _ v hv
    have hp : (v, y) ∈ U ×ˢ (univ : Set (E n)) := ⟨hSU hv, mem_univ _⟩
    have hd : DifferentiableAt ℝ F (v, y) :=
      ((contDiffOn_infty.mp hF 1).contDiffAt (hOpen.mem_nhds hp)).differentiableAt_one
    have hs := hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_left (𝕜 := ℝ) v y)
    exact hs.const_smul (w y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume.restrict K) (s := S) (x₀ := x)
    (F := fun v y => w y • F (v, y))
    (F' := fun v y => w y • G (v, y))
    (bound := fun _ => M) hSn hMeas hFi hi.aestronglyMeasurable hBound hMi hDiff
/-- Repeated differentiation of a compact weighted kernel integral gives
arbitrary finite smoothness. The induction is uniform in its target space. -/
 lemma ao_compact_integral_smooth {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {U : Set X} (hU : IsOpen U) {K : Set (E n)} (hK : IsCompact K)
    {w : E n → ℝ} (hw : ContinuousOn w K) :
    ∀ (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
      ∀ F : X × E n → V, ContDiffOn ℝ ∞ F (U ×ˢ univ) →
        ContDiffOn ℝ m (fun x => ∫ y in K, w y • F (x, y)) U := by
  intro m
  induction m with
  | zero =>
    intro V _ _ F hF
    apply contDiffOn_zero.mpr
    intro x hx
    exact (ao_compact_integral_deriv hU hK hw hF hx).2.continuousAt.continuousWithinAt
  | succ m ih =>
    intro V _ _ F hF
    let H : X → V := fun x => ∫ y in K, w y • F (x, y)
    let J : X → X →L[ℝ] V := fun x => ∫ y in K, w y • ao_partial F (x, y)
    have hd (x : X) (hx : x ∈ U) : HasFDerivAt H (J x) x :=
      (ao_compact_integral_deriv hU hK hw hF hx).2
    have hj : ContDiffOn ℝ m J U :=
      ih (X →L[ℝ] V) (ao_partial F) (ao_partial_smooth hU hF)
    have hf' : ContDiffOn ℝ m (fderiv ℝ H) U :=
      hj.congr (fun x hx => (hd x hx).fderiv)
    have hs : ContDiffOn ℝ ((m : ℕ∞ω) + 1) H U := by
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_, hf'⟩
      intro he
      have hne : (m : ℕ∞ω) ≠ ω := by simp
      exact (hne he).elim
    simpa only [Nat.cast_succ] using hs
/-- Source-frozen model kernels are smooth jointly in time, evaluation,
and source on the positive-time locus. -/
lemma ao_kernel_smooth (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) :
    ContDiffOn ℝ ∞
      (fun p : (ℝ × E n) × E n => chartKernel c a p.1.1 p.1.2 p.2)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let U : Set ((ℝ × E n) × E n) :=
    (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ
  have hcomp (v : E n → E n) (hv : ContDiff ℝ ∞ v) :
      ContDiffOn ℝ ∞ (fun p : (ℝ × E n) × E n =>
        matrixGaussian (a.matrix p.2) p.1.1 (p.1.2 - v p.2)) U := by
    let F : (ℝ × E n) × E n → KernelMatrix n × (ℝ × E n) :=
      fun p => (a.matrix p.2, (p.1.1, p.1.2 - v p.2))
    have hM : ContDiff ℝ ∞ (fun p : (ℝ × E n) × E n => a.matrix p.2) :=
      a.smooth.comp contDiff_snd
    have hT : ContDiff ℝ ∞ (fun p : (ℝ × E n) × E n => p.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hZ : ContDiff ℝ ∞ (fun p : (ℝ × E n) × E n => p.1.2 - v p.2) :=
      (contDiff_snd.comp contDiff_fst).sub (hv.comp contDiff_snd)
    have hF : ContDiff ℝ ∞ F := hM.prodMk (hT.prodMk hZ)
    have hmap : MapsTo F U {q | 0 < Matrix.det q.1 ∧ 0 < q.2.1} := by
      intro p hp
      exact ⟨matrixElliptic_det_pos a.lower_pos a.lower_le_upper (a.elliptic p.2), hp.1.1⟩
    exact matrixGaussian_joint_contDiff.comp hF.contDiffOn hmap
  by_cases hc : c.boundary = true
  · let P : E n →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k
    have hcoord : ContDiff ℝ ∞ (fun z : E n => z k) := by
      change ContDiff ℝ ∞ (⇑P)
      exact P.contDiff
    have hscalar : ContDiff ℝ ∞ (fun z : E n => 2 * z k) :=
      contDiff_const.mul hcoord
    have href : ContDiff ℝ ∞ (coordinateReflection k : E n → E n) := by
      unfold coordinateReflection
      exact contDiff_id.sub (hscalar.smul contDiff_const)
    simpa only [chartKernel, modelGaussian, if_pos hc, reflectedGaussian, id_eq] using
      (hcomp id contDiff_id).add (hcomp _ href)
  · simpa only [chartKernel, modelGaussian, if_neg hc, id_eq] using hcomp id contDiff_id
/-- The local approximate integral is jointly smooth for positive time. -/
lemma ao_chart_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => chartApprox (A.chart i) (a i) (A.cutoff i) q.1 f q.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  let U : Set (ℝ × E n) := Ioi 0 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hi := contDiffOn_infty.mpr
    (fun m => ao_compact_integral_smooth hU (ao_workSet_compact A i)
      (ao_workInput_cont A i hf) m ℝ
      (fun p : (ℝ × E n) × E n => chartKernel (A.chart i) (a i) p.1.1 p.1.2 p.2)
      (ao_kernel_smooth (A.chart i) (a i)))
  refine hi.congr ?_
  intro q _
  exact ao_chart_restrict A a i q.1 f q.2
/-- A positive-time spatial slice of the local coordinate operator is smooth. -/
lemma ao_chart_slice (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (chartApprox (A.chart i) (a i) (A.cutoff i) t f) := by
  have hm : ContDiff ℝ ∞ (fun y : E n => (t, y)) := by fun_prop
  exact (ao_chart_smooth A a i hf).comp_contDiff hm
    (fun _ => ⟨ht, mem_univ _⟩)
/-- The local coordinate integral has zero normal derivative on a boundary chart. -/
 lemma ao_chart_neumann (hn : 0 < n) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) (hb : (A.chart i).boundary = true)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) {t : ℝ} (ht : 0 < t)
    {ξ : E n} (hξ : ξ k = 0) :
    fderiv ℝ (chartApprox (A.chart i) (a i) (A.cutoff i) t f) ξ
      (coordBasis n k) = 0 := by
  let c := A.chart i
  let K := ao_workSet A i
  let w := chartCoordinateInput c (A.cutoff i) f
  let F : E n × E n → ℝ := fun p => chartKernel c (a i) t p.1 p.2
  have hmap : ContDiff ℝ ∞ (fun p : E n × E n => ((t, p.1), p.2)) := by fun_prop
  have hF : ContDiffOn ℝ ∞ F ((univ : Set (E n)) ×ˢ univ) := by
    apply (ao_kernel_smooth c (a i)).comp hmap.contDiffOn
    intro p _
    exact ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  obtain ⟨hi, hd⟩ := ao_compact_integral_deriv isOpen_univ
    (ao_workSet_compact A i) (ao_workInput_cont A i hf) hF (mem_univ ξ)
  have he : chartApprox c (a i) (A.cutoff i) t f =
      fun z => ∫ y in K, w y • F (z, y) :=
    funext (ao_chart_restrict A a i t f)
  have hfd : fderiv ℝ (chartApprox c (a i) (A.cutoff i) t f) ξ =
      ∫ y in K, w y • ao_partial F (ξ, y) := by
    rw [he]
    exact hd.fderiv
  rw [hfd, ContinuousLinearMap.integral_apply hi]
  have hzero (y : E n) : ao_partial F (ξ, y) (coordBasis n k) = 0 := by
    have hp : (ξ, y) ∈ (univ : Set (E n)) ×ˢ univ := ⟨mem_univ _, mem_univ _⟩
    have hO : IsOpen ((univ : Set (E n)) ×ˢ (univ : Set (E n))) :=
      isOpen_univ.prod isOpen_univ
    have hD : DifferentiableAt ℝ F (ξ, y) :=
      ((contDiffOn_infty.mp hF 1).contDiffAt (hO.mem_nhds hp)).differentiableAt_one
    have h := hD.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ξ y)
    have hfd : fderiv ℝ (fun z => chartKernel c (a i) t z y) ξ =
        ao_partial F (ξ, y) := h.fderiv
    rw [← hfd]
    change fderiv ℝ (fun z => modelGaussian k (A.chart i).boundary ((a i).matrix y) t z y) ξ
      (coordBasis n k) = 0
    simp only [modelGaussian, if_pos hb]
    exact reflectedGaussian_neumann hn k (a i).lower_pos (a i).lower_le_upper
      ((a i).elliptic y) ((a i).normal_block hb y) ht hξ y
  have hEq : (fun y => (w y • ao_partial F (ξ, y)) (coordBasis n k)) =
      fun _ => (0 : ℝ) := by
    funext y
    rw [_root_.smul_apply, hzero, smul_zero]
  rw [hEq, integral_zero]
/-- Pulling back a positive-time local integral is smooth on the chart target. -/
lemma ao_pulled_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f)
      (A.chart i).target :=
  (ao_chart_slice A a i hf ht).comp_contDiffOn (A.chart i).smooth_to
/-- Outside the topological support a cutoff is identically zero locally. -/
lemma ao_cutoff_zero_near {χ : Scalar n} {x : E n}
    (hx : x ∉ tsupport χ) : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  have hclosed : IsClosed (tsupport χ) := isClosed_closure
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
  by_contra hne
  exact hy (subset_closure hne)
/-- P05: the cutoff construction is smooth in the ambient variables at positive
times, including on both sides of the physical boundary. -/
theorem approxOp_joint_contDiff (_hn : 0 < n)
    (_hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => approxOp A a q.1 f q.2)
      (Ioi 0 ×ˢ univ) := by
  classical
  let U : Set (ℝ × E n) := Ioi 0 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  unfold approxOp
  apply ContDiffOn.sum
  intro i _
  let c := A.chart i
  let χ := A.cutoff i
  let J : ℝ × E n → ℝ := fun q => chartApprox c (a i) χ q.1 f (c.toChart q.2)
  intro q hq
  by_cases hx : q.2 ∈ c.target
  · have hto : ContDiffAt ℝ ∞ c.toChart q.2 :=
      c.smooth_to.contDiffAt (c.target_open.mem_nhds hx)
    have hmap : ContDiffAt ℝ ∞ (fun p : ℝ × E n => (p.1, c.toChart p.2)) q :=
      contDiff_fst.contDiffAt.prodMk (hto.comp q contDiff_snd.contDiffAt)
    have hmem : (q.1, c.toChart q.2) ∈ U := ⟨hq.1, mem_univ _⟩
    let L : ℝ × E n → ℝ := fun p => chartApprox c (a i) χ p.1 f p.2
    have houter : ContDiffAt ℝ ∞ L (q.1, c.toChart q.2) :=
      (ao_chart_smooth A a i hf).contDiffAt (hU.mem_nhds hmem)
    have hj : ContDiffAt ℝ ∞ J q := by
      change ContDiffAt ℝ ∞ (L ∘ (fun p : ℝ × E n => (p.1, c.toChart p.2))) q
      exact ContDiffAt.comp (g := L) (f := fun p : ℝ × E n => (p.1, c.toChart p.2))
        q houter hmap
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × E n => χ p.2) q :=
      ((A.cutoff_smooth i).comp contDiff_snd).contDiffAt
    exact (hc.mul hj).contDiffWithinAt
  · have hs : q.2 ∉ tsupport χ := fun h => hx (A.cutoff_support i h)
    have he : (fun p : ℝ × E n => χ p.2 * J p) =ᶠ[𝓝 q]
        (fun _ => (0 : ℝ)) := by
      have hnear := (ao_cutoff_zero_near hs).comp_tendsto
        (continuous_snd.tendsto q)
      filter_upwards [hnear] with p hp
      change χ p.2 = 0 at hp
      rw [hp, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
/-- P05: the reflected kernels and normal-flat cutoffs give the exact homogeneous
Neumann condition before the Volterra correction. -/
theorem approxOp_neumann (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) :
    NeumannBC Ω φ (approxOp A a t f) := by
  classical
  intro x hx
  have hxcl : x ∈ closure Ω := frontier_subset_closure hx
  have hu := uniqueDiffOn_closure hΩ x hxcl
  let v := gradient φ x
  let F (i : Fin A.count) : Scalar n := fun y =>
    A.cutoff i y * pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f y
  have hterm (i : Fin A.count) :
      DifferentiableAt ℝ (F i) x ∧ fderiv ℝ (F i) x v = 0 := by
    let c := A.chart i
    let χ := A.cutoff i
    let g := pulledChartApprox c (a i) χ t f
    by_cases hs : x ∈ tsupport χ
    · have hxt : x ∈ c.target := A.cutoff_support i hs
      have hb : c.boundary = true := by
        by_cases hb : c.boundary = true
        · exact hb
        · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
          have hxΩ := A.interior_support i hb' hs
          have hnot : x ∉ interior Ω := hx.2
          exact (hnot (by rwa [hΩ.isOpen.interior_eq])).elim
      let z := c.toChart x
      have hz : z ∈ coordBox n c.radius := c.maps_to hxt
      have hzx : c.ofChart z = x := c.right_inv x hxt
      have hzk : z k = 0 := (c.boundary_frontier hb z hz).mp (by rw [hzx]; exact hx)
      have hg := ao_pulled_smooth A a i hf ht
      have hgd : DifferentiableAt ℝ g x :=
        ((contDiffOn_infty.mp hg 1).contDiffAt
          (c.target_open.mem_nhds hxt)).differentiableAt_one
      have hχd : DifferentiableAt ℝ χ x := (A.cutoff_smooth i).differentiable (by simp) x
      have hχ0 : fderiv ℝ χ x v = 0 := by
        have h := A.cutoff_neumann i x hx
        rw [fderivWithin_eq_fderiv hu hχd] at h
        exact h
      have hQ : IsOpen (coordBox n c.radius) := by
        have he : coordBox n c.radius = ⋂ j : Fin n, {y : E n | |y j| < c.radius} := by
          ext y
          simp [coordBox]
        rw [he]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
      have he : (fun y => g (c.ofChart y)) =ᶠ[𝓝 z]
          chartApprox c (a i) χ t f := by
        filter_upwards [hQ.mem_nhds hz] with y hy
        change chartApprox c (a i) χ t f (c.toChart (c.ofChart y)) =
          chartApprox c (a i) χ t f y
        rw [c.left_inv y hy]
      have hnormal := normal_derivative_chart_pullback hΩ c hb
        (contDiffOn_infty.mp hg 1) hz hzk
      rw [hzx, he.fderiv_eq, ao_chart_neumann hn A a i hb hf ht hzk, neg_zero] at hnormal
      have hg0 : fderiv ℝ g x v = 0 := by
        by_cases hv : v = 0
        · rw [hv, map_zero]
        · have hscale : ‖v‖ • outwardNormal φ x = v := by
            change ‖v‖ • (‖v‖⁻¹ • v) = v
            rw [smul_smul, mul_inv_cancel₀ ((norm_pos_iff.mpr hv).ne'), one_smul]
          rw [← hscale, map_smul, hnormal, smul_zero]
      have hd := hχd.hasFDerivAt.mul hgd.hasFDerivAt
      refine ⟨hd.differentiableAt, ?_⟩
      change fderiv ℝ (fun y => χ y * g y) x v = 0
      have hfd : fderiv ℝ (fun y => χ y * g y) x =
          χ x • fderiv ℝ g x + g x • fderiv ℝ χ x := hd.fderiv
      rw [hfd]
      simp only [_root_.add_apply, _root_.smul_apply,
        hg0, hχ0, smul_zero, add_zero]
    · have he : F i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [ao_cutoff_zero_near hs] with y hy
        change χ y * g y = 0
        change χ y = 0 at hy
        rw [hy, zero_mul]
      have hd : HasFDerivAt (F i) (0 : E n →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he
      exact ⟨hd.differentiableAt, by rw [hd.fderiv]; rfl⟩
  have hd : HasFDerivAt (approxOp A a t f)
      (∑ i : Fin A.count, fderiv ℝ (F i) x) x :=
    HasFDerivAt.fun_sum fun i _ => (hterm i).1.hasFDerivAt
  rw [fderivWithin_eq_fderiv hu hd.differentiableAt, hd.fderiv]
  change (∑ i : Fin A.count, fderiv ℝ (F i) x) v = 0
  simp only [_root_.sum_apply]
  exact Finset.sum_eq_zero (fun i _ => (hterm i).2)
/-- The scalar envelope used to compare the frozen and source-frozen kernels. -/
def ao_initialEnvelope (d t : ℝ) (z : E n) : ℝ :=
  t ^ (-(n : ℝ) / 2) * Real.exp (-d * ‖z‖ ^ 2 / t)
/-- The envelope is nonnegative at positive times. -/
lemma ao_initialEnvelope_nonneg (d : ℝ) {t : ℝ} (ht : 0 < t) (z : E n) :
    0 ≤ ao_initialEnvelope d t z :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
/-- Larger decay and a larger distance both decrease the Gaussian envelope. -/
lemma ao_initialEnvelope_le {d e t : ℝ} (hd : 0 ≤ d) (hde : d ≤ e)
    (ht : 0 < t) {z w : E n} (hzw : ‖z‖ ≤ ‖w‖) :
    ao_initialEnvelope e t w ≤ ao_initialEnvelope d t z := by
  unfold ao_initialEnvelope
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ ht.le
  have hsq : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hzw 2
  simpa only [neg_mul] using (neg_le_neg (by
    calc
      d * ‖z‖ ^ 2 ≤ d * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hd
      _ ≤ e * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hde (sq_nonneg _)))
/-- Both scalar model kernels and their matrix differences have a common
source-independent envelope on the model domain. -/
lemma ao_initial_model_bounds (hn : 0 < n) (k : Fin n) (b : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ M N : KernelMatrix n, MatrixElliptic lam Λ M → MatrixElliptic lam Λ N →
      ∀ t : ℝ, 0 < t → ∀ ξ ∈ modelDomain k b, ∀ y ∈ modelDomain k b,
        ‖modelGaussian k b M t ξ y‖ ≤ C * ao_initialEnvelope d t (ξ - y) ∧
        ‖modelGaussian k b M t ξ y - modelGaussian k b N t ξ y‖ ≤
          C * ‖M - N‖ * ao_initialEnvelope d t (ξ - y) := by
  obtain ⟨C₀, d₀, hC₀, hd₀, h₀⟩ := gaussian_mixed_majorants (n := n) hn hlam hlamΛ
  obtain ⟨C₁, d₁, hC₁, hd₁, h₁⟩ :=
    gaussian_matrix_difference_majorant (n := n) hn hlam hlamΛ
  let C := C₀ + C₁
  let d := min d₀ d₁
  have hC : 0 < C := add_pos hC₀ hC₁
  have hd : 0 < d := lt_min hd₀ hd₁
  have hC0 : C₀ ≤ C := le_add_of_nonneg_right hC₁.le
  have hC1 : C₁ ≤ C := le_add_of_nonneg_left hC₀.le
  refine ⟨2 * C, d, by positivity, hd, ?_⟩
  intro M N hM hN t ht ξ hξ y hy
  have hg (z : E n) : ‖matrixGaussian M t z‖ ≤ C * ao_initialEnvelope d t z := by
    have hh := (h₀ M hM 0 0 (by decide) t ht z).2
    have hh' := (le_add_of_nonneg_right
      (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ
        (fun P : KernelMatrix n => gaussianMixedJet 0 0 P t z) M))).trans hh
    have hb : ‖matrixGaussian M t z‖ ≤ C₀ * ao_initialEnvelope d₀ t z := by
      simpa only [gaussianMixedJet, iteratedDeriv_zero, norm_iteratedFDeriv_zero,
        Nat.cast_zero, zero_div, sub_zero, ao_initialEnvelope, mul_assoc] using hh'
    exact hb.trans (mul_le_mul hC0
      (ao_initialEnvelope_le hd.le (min_le_left _ _) ht le_rfl)
      (ao_initialEnvelope_nonneg _ ht _) hC.le)
  have hdif (z : E n) : ‖matrixGaussian M t z - matrixGaussian N t z‖ ≤
      C * ‖M - N‖ * ao_initialEnvelope d t z := by
    have hj := h₁ M N hM hN 0 0 (by decide) t ht z
    have heval := (gaussianMixedJet 0 0 M t z - gaussianMixedJet 0 0 N t z).le_opNorm
      (fun _ : Fin 0 => (0 : E n))
    have heval' : ‖matrixGaussian M t z - matrixGaussian N t z‖ ≤
        ‖gaussianMixedJet 0 0 M t z - gaussianMixedJet 0 0 N t z‖ := by
      simpa only [_root_.sub_apply, gaussianMixedJet,
        iteratedDeriv_zero, iteratedFDeriv_zero_apply, Fintype.prod_empty, mul_one] using heval
    have hb : ‖matrixGaussian M t z - matrixGaussian N t z‖ ≤
        C₁ * ‖M - N‖ * ao_initialEnvelope d₁ t z := by
      have hh := heval'.trans hj
      simpa only [Nat.cast_zero, zero_div, sub_zero, ao_initialEnvelope, mul_assoc] using hh
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
      (ao_initialEnvelope_le hd.le (min_le_right _ _) ht le_rfl)
      (ao_initialEnvelope_nonneg _ ht _) (mul_nonneg hC.le (norm_nonneg _)))
  by_cases hb : b = true
  · have hξ' : ξ ∈ coordinateHalfSpace k := by simpa only [modelDomain, if_pos hb] using hξ
    have hy' : y ∈ coordinateHalfSpace k := by simpa only [modelDomain, if_pos hb] using hy
    have hdist := distance_le_reflected_distance k hξ' hy'
    have he := ao_initialEnvelope_le hd.le (le_refl d) ht hdist
    simp only [modelGaussian, if_pos hb, reflectedGaussian]
    constructor
    · calc
        _ ≤ ‖matrixGaussian M t (ξ - y)‖ +
            ‖matrixGaussian M t (ξ - coordinateReflection k y)‖ := norm_add_le _ _
        _ ≤ C * ao_initialEnvelope d t (ξ - y) +
            C * ao_initialEnvelope d t (ξ - y) :=
          add_le_add (hg _) ((hg _).trans (mul_le_mul_of_nonneg_left he hC.le))
        _ = _ := by ring
    · have heq :
          (matrixGaussian M t (ξ - y) + matrixGaussian M t (ξ - coordinateReflection k y)) -
              (matrixGaussian N t (ξ - y) +
                matrixGaussian N t (ξ - coordinateReflection k y)) =
            (matrixGaussian M t (ξ - y) - matrixGaussian N t (ξ - y)) +
              (matrixGaussian M t (ξ - coordinateReflection k y) -
                matrixGaussian N t (ξ - coordinateReflection k y)) := by ring
      rw [heq]
      calc
        _ ≤ _ + _ := norm_add_le _ _
        _ ≤ C * ‖M - N‖ * ao_initialEnvelope d t (ξ - y) +
            C * ‖M - N‖ * ao_initialEnvelope d t (ξ - y) :=
          add_le_add (hdif _) ((hdif _).trans
            (mul_le_mul_of_nonneg_left he (mul_nonneg hC.le (norm_nonneg _))))
        _ = _ := by ring
  · simp only [modelGaussian, if_neg hb]
    exact ⟨(hg _).trans (mul_le_mul_of_nonneg_right (by linarith only [hC])
      (ao_initialEnvelope_nonneg _ ht _)),
      (hdif _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hC]) (norm_nonneg _))
        (ao_initialEnvelope_nonneg _ ht _))⟩
/-- The Euclidean radial Gaussian is integrable, by the product Gaussian integral. -/
lemma ao_initial_radial_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : E n => Real.exp (-d * ‖y‖ ^ 2)) := by
  let F : (Fin n → ℝ) → ℝ := fun y => ∏ i, Real.exp (-d * (y i) ^ 2)
  have heq (y : E n) : Real.exp (-d * ‖y‖ ^ 2) = F (WithLp.ofLp y) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change Real.exp (-d * ∑ i, (y i) ^ 2) = ∏ i, Real.exp (-d * (y i) ^ 2)
    rw [Finset.mul_sum, Real.exp_sum]
  have hi : (∫ y : E n, Real.exp (-d * ‖y‖ ^ 2)) =
      ∏ i : Fin n, Real.sqrt (Real.pi / d) := by
    calc
      _ = ∫ y : E n, F (WithLp.ofLp y) := integral_congr_ae (ae_of_all _ heq)
      _ = ∫ y : Fin n → ℝ, F y :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' F
      _ = _ := by
        unfold F
        rw [integral_fintype_prod_volume_eq_prod
          (ι := Fin n) (E := fun _ => ℝ) (fun _ x => Real.exp (-d * x ^ 2))]
        apply Finset.prod_congr rfl
        intro i _
        exact integral_gaussian d
  apply Integrable.of_integral_ne_zero
  rw [hi]
  exact ne_of_gt (Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (div_pos Real.pi_pos hd))
/-- The first absolute moment is integrable as well, by absorbing the factor
of the radius into half of the Gaussian decay. -/
lemma ao_initial_radial_first {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : E n => Real.exp (-d * ‖y‖ ^ 2) * ‖y‖) := by
  let e := d / 2
  have he : 0 < e := by dsimp only [e]; linarith only [hd]
  have hG : Integrable (fun y : E n => Real.exp (-e * ‖y‖ ^ 2)) :=
    ao_initial_radial_integrable he
  have hcont : Continuous (fun y : E n => Real.exp (-d * ‖y‖ ^ 2) * ‖y‖) := by
    fun_prop
  refine (hG.const_mul (1 + e⁻¹)).mono' hcont.aestronglyMeasurable (ae_of_all _ ?_)
  intro y
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  let r := ‖y‖
  have hu : 0 ≤ e * r ^ 2 := mul_nonneg he.le (sq_nonneg _)
  have h1 : 1 ≤ Real.exp (e * r ^ 2) := Real.one_le_exp hu
  have h2 : e * r ^ 2 ≤ Real.exp (e * r ^ 2) := by
    linarith only [Real.add_one_le_exp (e * r ^ 2)]
  have h3 : r ^ 2 ≤ e⁻¹ * Real.exp (e * r ^ 2) := by
    calc
      _ = e⁻¹ * (e * r ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ he.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr he.le)
  have hr : r ≤ 1 + r ^ 2 := by nlinarith only [sq_nonneg (r - 1 / 2)]
  change Real.exp (-d * r ^ 2) * r ≤ (1 + e⁻¹) * Real.exp (-e * r ^ 2)
  calc
    _ ≤ Real.exp (-d * r ^ 2) * (1 + r ^ 2) :=
      mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
    _ ≤ Real.exp (-d * r ^ 2) *
        (Real.exp (e * r ^ 2) + e⁻¹ * Real.exp (e * r ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h3) (Real.exp_nonneg _)
    _ = (1 + e⁻¹) * (Real.exp (-d * r ^ 2) * Real.exp (e * r ^ 2)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      have heq : -d * r ^ 2 + e * r ^ 2 = -e * r ^ 2 := by
        dsimp only [e]
        ring
      rw [heq]
/-- Translation and parabolic scaling of an absolute moment of the envelope. -/
 lemma ao_initial_moment {d : ℝ} (m : ℕ)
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
    rw [hexp, mul_pow]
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
/-- The two uniform envelope moments needed for the initial trace. -/
lemma ao_initial_moments {d : ℝ} (hd : 0 < d) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      ∀ t : ℝ, 0 < t → ∀ ξ : E n,
        Integrable (fun y => ao_initialEnvelope d t (ξ - y)) ∧
        Integrable (fun y => ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖) ∧
        (∫ y : E n, ao_initialEnvelope d t (ξ - y)) = M₀ ∧
        (∫ y : E n, ao_initialEnvelope d t (ξ - y) * ‖ξ - y‖) =
          M₁ * Real.sqrt t := by
  let M₀ := ∫ z : E n, Real.exp (-d * ‖z‖ ^ 2)
  let M₁ := ∫ z : E n, Real.exp (-d * ‖z‖ ^ 2) * ‖z‖
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ => Real.exp_nonneg _
  have hM₁ : 0 ≤ M₁ := integral_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  refine ⟨M₀, M₁, hM₀, hM₁, ?_⟩
  intro t ht ξ
  have h0 := ao_initial_moment (n := n) (d := d) 0
    (by simpa only [pow_zero, mul_one] using ao_initial_radial_integrable (n := n) hd) ht ξ
  have h1 := ao_initial_moment (n := n) (d := d) 1
    (by simpa only [pow_one] using ao_initial_radial_first (n := n) hd) ht ξ
  exact ⟨by simpa only [pow_zero, mul_one] using h0.1,
    by simpa only [pow_one] using h1.1,
    by simpa only [pow_zero, mul_one, one_mul, M₀] using h0.2,
    by simpa only [pow_one, M₁, mul_comm] using h1.2⟩
/-- The zero-extended input is uniformly bounded on its model domain.
On the compact working set it admits an arbitrarily small constant error
plus a linear distance error against every source point. -/
 lemma ao_initial_weight (A : NormalAtlas Ω φ k) (i : Fin A.count)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    let D := modelDomain k (A.chart i).boundary
    let w := chartCoordinateInput (A.chart i) (A.cutoff i) f
    ∃ B : ℝ, 0 ≤ B ∧ (∀ y ∈ D, ‖w y‖ ≤ B) ∧
      ∀ e : ℝ, 0 < e → ∃ L : ℝ, 0 ≤ L ∧
        ∀ ξ ∈ ao_workSet A i, ∀ y ∈ D, ‖w y - w ξ‖ ≤ e + L * ‖ξ - y‖ := by
  dsimp only
  let c := A.chart i
  let D := modelDomain k c.boundary
  let K := ao_workSet A i
  let w := chartCoordinateInput c (A.cutoff i) f
  obtain ⟨B₀, hB₀⟩ := (ao_workSet_compact A i).bddAbove_image
    (ao_workInput_cont A i hf).norm
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hbound (y : E n) (hy : y ∈ D) : ‖w y‖ ≤ B := by
    by_cases hK : y ∈ K
    · exact (hB₀ (Set.mem_image_of_mem _ hK)).trans (le_max_right _ _)
    · change ‖chartCoordinateInput (A.chart i) (A.cutoff i) f y‖ ≤ B
      rw [ao_workInput_zero A i f hy hK, norm_zero]
      exact hB
  refine ⟨B, hB, hbound, ?_⟩
  intro e he
  let R := (A.workRadius i + c.radius) / 2
  have hRlo : A.workRadius i < R := by
    dsimp only [R, c]
    linarith only [A.workRadius_lt i]
  have hRhi : R < c.radius := by
    dsimp only [R, c]
    linarith only [A.workRadius_lt i]
  have hR : 0 < R := (A.workRadius_pos i).trans hRlo
  let P := closedCoordBox n R ∩ D
  have hP : IsCompact P := (ao_closed_box_compact R).inter_right
    (ao_model_closed k c.boundary)
  have hKP : K ⊆ P := by
    intro z hz
    exact ⟨fun j => (hz.1 j).trans hRlo.le, hz.2⟩
  have hPQ : P ⊆ coordBox n c.radius := fun z hz =>
    closedCoordBox_subset_coordBox hR.le hRhi hz.1
  have ho : ContinuousOn c.ofChart P := c.smooth_of.continuousOn.mono hPQ
  have hm : MapsTo c.ofChart P (closure Ω) :=
    fun z hz => ao_source_mem_closure c (hPQ hz) hz.2
  have hw : ContinuousOn w P := by
    apply (((A.cutoff_smooth i).continuous.comp_continuousOn ho).mul (hf.comp ho hm)).congr
    intro z hz
    change chartCoordinateInput c (A.cutoff i) f z =
      A.cutoff i (c.ofChart z) * f (c.ofChart z)
    rw [chartCoordinateInput, if_pos (hPQ hz)]
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hP.uniformContinuousOn_of_continuous hw) e he
  let δ := min δ₀ (R - A.workRadius i)
  have hδ : 0 < δ := lt_min hδ₀ (sub_pos.mpr hRlo)
  let L := 2 * B / δ
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (by norm_num) hB) hδ.le
  refine ⟨L, hL, ?_⟩
  intro ξ hξ y hy
  by_cases hnear : ‖ξ - y‖ < δ
  · have hyP : y ∈ P := by
      refine ⟨?_, hy⟩
      intro j
      have hj : |ξ j - y j| ≤ ‖ξ - y‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (ξ - y) j
      have hrad : ‖ξ - y‖ < R - A.workRadius i :=
        hnear.trans_le (min_le_right _ _)
      calc
        |y j| = |(y j - ξ j) + ξ j| := by rw [sub_add_cancel]
        _ ≤ |y j - ξ j| + |ξ j| := abs_add_le _ _
        _ ≤ ‖ξ - y‖ + A.workRadius i := by
          rw [abs_sub_comm (y j) (ξ j)]
          exact add_le_add hj (hξ.1 j)
        _ ≤ R := by linarith only [hrad]
    have hclose : dist y ξ < δ₀ := by
      rw [dist_comm y ξ, dist_eq_norm]
      exact hnear.trans_le (min_le_left _ _)
    have hsmall : ‖w y - w ξ‖ < e := by
      simpa only [dist_eq_norm] using hmod y hyP ξ (hKP hξ) hclose
    exact hsmall.le.trans (le_add_of_nonneg_right (mul_nonneg hL (norm_nonneg _)))
  · have hfar : δ ≤ ‖ξ - y‖ := le_of_not_gt hnear
    have heq : L * δ = 2 * B := div_mul_cancel₀ _ hδ.ne'
    calc
      ‖w y - w ξ‖ ≤ ‖w y‖ + ‖w ξ‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith only [hbound y hy, hbound ξ hξ.2]
      _ = L * δ := heq.symm
      _ ≤ L * ‖ξ - y‖ := mul_le_mul_of_nonneg_left hfar hL
      _ ≤ e + L * ‖ξ - y‖ := le_add_of_nonneg_left he.le
/-- Uniform local initial convergence follows by subtracting the genuinely
frozen unit-mass integral, rather than assuming unit source-frozen mass. -/
 lemma ao_initial_chart_error (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {f : Scalar n} (hf : ContinuousOn f (closure Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ ξ ∈ ao_workSet A i,
      ‖chartApprox (A.chart i) (a i) (A.cutoff i) t f ξ -
        chartCoordinateInput (A.chart i) (A.cutoff i) f ξ‖ ≤ ε + K * Real.sqrt t := by
  let c := A.chart i
  let D := modelDomain k c.boundary
  let w := chartCoordinateInput c (A.cutoff i) f
  obtain ⟨C, d, hC, hd, hmodel⟩ := ao_initial_model_bounds hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper
  obtain ⟨M₀, M₁, hM₀, hM₁, hmom⟩ := ao_initial_moments (n := n) hd
  obtain ⟨B, hB, hwb, hmod⟩ := ao_initial_weight A i hf
  obtain ⟨L, hL, hLip⟩ := extended_principal_lipschitz c (a i)
  let e := ε / (C * M₀ + 1)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨J, hJ, hmodJ⟩ := hmod e he
  have he' : C * e * M₀ ≤ ε := by
    have hh : e * (C * M₀ + 1) = ε :=
      div_mul_cancel₀ _ (by positivity)
    have hEq : C * e * M₀ + e = ε := by
      calc
        _ = e * (C * M₀ + 1) := by ring
        _ = ε := hh
    linarith only [hEq, he]
  let K := C * (J + L * B) * M₁
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro t ht ξ hξ
  have hξD : ξ ∈ D := hξ.2
  let U : E n → ℝ := fun y => ao_initialEnvelope d t (ξ - y)
  let V : E n → ℝ := fun y => U y * ‖ξ - y‖
  let G : E n → ℝ := fun y => modelGaussian k c.boundary ((a i).matrix y) t ξ y
  let F : E n → ℝ := fun y => modelGaussian k c.boundary ((a i).matrix ξ) t ξ y
  obtain ⟨hUi, hVi, hU, hV⟩ := hmom t ht ξ
  have hmajor (y : E n) (hy : y ∈ D) :
      ‖G y * w y - w ξ * F y‖ ≤ C * e * U y + C * (J + L * B) * V y := by
    obtain ⟨hg, hdif⟩ := hmodel ((a i).matrix y) ((a i).matrix ξ)
      ((a i).elliptic y) ((a i).elliptic ξ) t ht ξ hξD y hy
    have hg' : ‖G y‖ ≤ C * U y := hg
    have hdif' : ‖G y - F y‖ ≤ C * L * ‖ξ - y‖ * U y := by
      calc
        _ ≤ C * ‖(a i).matrix y - (a i).matrix ξ‖ * U y := hdif
        _ ≤ C * (L * ‖y - ξ‖) * U y := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLip y ξ) hC.le)
          (ao_initialEnvelope_nonneg _ ht _)
        _ = _ := by rw [norm_sub_rev y ξ]; ring
    have hU0 : 0 ≤ U y := ao_initialEnvelope_nonneg _ ht _
    have hdiffw : ‖w y - w ξ‖ ≤ e + J * ‖ξ - y‖ := hmodJ ξ hξ y hy
    have hval : ‖w ξ‖ ≤ B := hwb ξ hξD
    have heq : G y * w y - w ξ * F y =
        G y * (w y - w ξ) + (G y - F y) * w ξ := by ring
    rw [heq]
    calc
      _ ≤ ‖G y * (w y - w ξ)‖ + ‖(G y - F y) * w ξ‖ := norm_add_le _ _
      _ ≤ (C * U y) * (e + J * ‖ξ - y‖) +
          (C * L * ‖ξ - y‖ * U y) * B := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul hg' hdiffw (norm_nonneg _) (mul_nonneg hC.le hU0))
          (mul_le_mul hdif' hval (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hC.le hL) (norm_nonneg _)) hU0))
      _ = _ := by dsimp only [V]; ring
  have hgi : IntegrableOn (fun y => G y * w y) D volume :=
    chartApprox_integrable hn hΩ A a i ht hf ξ
  have hblock : c.boundary = true → NormalMatrixBlock k ((a i).matrix ξ) :=
    fun hb => (a i).normal_block hb ξ
  obtain ⟨hfi, hfm⟩ := modelGaussian_mass hn k c.boundary (a i).lower_pos
    (a i).lower_le_upper ((a i).elliptic ξ) hblock ht ξ
  have hfint : IntegrableOn F D volume := hfi
  have hfm' : (∫ y in D, F y) = 1 := hfm
  have hwi : IntegrableOn (fun y => w ξ * F y) D volume := hfint.const_mul (w ξ)
  have hmass : (∫ y in D, w ξ * F y) = w ξ := by
    rw [integral_const_mul, hfm', mul_one]
  have hMi : Integrable (fun y => C * e * U y + C * (J + L * B) * V y) volume :=
    (hUi.const_mul (C * e)).add (hVi.const_mul (C * (J + L * B)))
  have hMnonneg (y : E n) : 0 ≤ C * e * U y + C * (J + L * B) * V y := by
    have hU0 : 0 ≤ U y := ao_initialEnvelope_nonneg _ ht _
    have hV0 : 0 ≤ V y := mul_nonneg hU0 (norm_nonneg _)
    positivity
  change ‖(∫ y in D, G y * w y) - w ξ‖ ≤ ε + K * Real.sqrt t
  rw [← hmass, ← integral_sub hgi hwi]
  calc
    _ ≤ ∫ y in D, C * e * U y + C * (J + L * B) * V y :=
      norm_integral_le_of_norm_le hMi.integrableOn
        (ae_restrict_of_forall_mem (ao_model_measurable k c.boundary) hmajor)
    _ ≤ ∫ y : E n, C * e * U y + C * (J + L * B) * V y :=
      setIntegral_le_integral hMi (ae_of_all _ hMnonneg)
    _ = C * e * M₀ + K * Real.sqrt t := by
      rw [integral_add (hUi.const_mul (C * e)) (hVi.const_mul (C * (J + L * B))),
        integral_const_mul, integral_const_mul]
      change (∫ y : E n, U y) = M₀ at hU
      change (∫ y : E n, V y) = M₁ * Real.sqrt t at hV
      rw [hU, hV]
      dsimp only [K]
      ring
    _ ≤ _ := add_le_add_left he' _
/-- A nonzero output cutoff on the closure has evaluation coordinates in
the working model region, and its coordinate input is the physical input. -/
lemma ao_initial_eval (A : NormalAtlas Ω φ k) (i : Fin A.count)
    {x : E n} (hx : x ∈ closure Ω) (hχ : A.cutoff i x ≠ 0) (f : Scalar n) :
    (A.chart i).toChart x ∈ ao_workSet A i ∧
      chartCoordinateInput (A.chart i) (A.cutoff i) f ((A.chart i).toChart x) =
        A.cutoff i x * f x := by
  let c := A.chart i
  obtain ⟨z, hz, he⟩ := A.cutoff_working i (subset_closure hχ)
  have hzQ : z ∈ coordBox n c.radius := fun j => (hz j).trans (A.workRadius_lt i)
  have hzx : c.toChart x = z := by
    rw [← he, c.left_inv z hzQ]
  have hzD : z ∈ modelDomain k c.boundary := by
    by_cases hb : c.boundary = true
    · rw [modelDomain, if_pos hb, coordinateHalfSpace]
      change 0 ≤ z k
      by_cases h : x ∈ Ω
      · have h' : c.ofChart z ∈ Ω := by rw [he]; exact h
        exact ((c.boundary_domain hb z hzQ).mp h').le
      · have hfr : x ∈ frontier Ω := ⟨hx, fun hh => h (interior_subset hh)⟩
        have hfr' : c.ofChart z ∈ frontier Ω := by rw [he]; exact hfr
        exact le_of_eq ((c.boundary_frontier hb z hzQ).mp hfr').symm
    · simp [modelDomain, hb]
  change c.toChart x ∈ ao_workSet A i ∧
    chartCoordinateInput c (A.cutoff i) f (c.toChart x) = A.cutoff i x * f x
  rw [hzx]
  exact ⟨⟨fun j => (hz j).le, hzD⟩, by rw [chartCoordinateInput, if_pos hzQ, he]⟩
/-- P05: strong initial convergence for each continuous input. This is not
operator-norm convergence to the identity. -/
theorem approxOp_initial_tendsto (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    Tendsto
      (fun t : ℝ => supNorm Ω (fun x => approxOp A a t f x - f x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  classical
  apply tendsto_order.2
  constructor
  · intro l hl
    apply Eventually.of_forall
    intro t
    apply hl.trans_le
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  · intro ε hε
    let δ := ε / ((A.count : ℝ) + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hδcount : (A.count : ℝ) * δ < ε := by
      have he : δ * ((A.count : ℝ) + 1) = ε :=
        div_mul_cancel₀ _ (by positivity)
      have hEq : (A.count : ℝ) * δ + δ = ε := by
        calc
          _ = δ * ((A.count : ℝ) + 1) := by ring
          _ = ε := he
      linarith only [hEq, hδ]
    have hnear (i : Fin A.count) :
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ closure Ω,
          ‖A.cutoff i x * (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x -
            A.cutoff i x * f x)‖ ≤ δ := by
      obtain ⟨B₀, hB₀⟩ := (compact_closure hΩ).bddAbove_image
        (A.cutoff_smooth i).continuous.norm.continuousOn
      let B := max 0 B₀
      have hB : 0 ≤ B := le_max_left _ _
      have hχB (x : E n) (hx : x ∈ closure Ω) : ‖A.cutoff i x‖ ≤ B :=
        (hB₀ (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
      let e := δ / (2 * (B + 1))
      have he : 0 < e := div_pos hδ (by positivity)
      have heδ : B * e < δ := by
        have hh : e * (2 * (B + 1)) = δ := div_mul_cancel₀ _ (by positivity)
        have hEq : 2 * (B * e) + 2 * e = δ := by
          calc
            _ = e * (2 * (B + 1)) := by ring
            _ = δ := hh
        linarith only [hEq, he, mul_nonneg hB he.le]
      obtain ⟨K, hK, hlocal⟩ := ao_initial_chart_error hn hΩ A a i hf he
      have hc : Continuous (fun t : ℝ => B * (e + K * Real.sqrt t)) := by fun_prop
      have hlim : Tendsto (fun t : ℝ => B * (e + K * Real.sqrt t))
          (𝓝[>] 0) (𝓝 (B * e)) := by
        have h : ContinuousWithinAt (fun t : ℝ => B * (e + K * Real.sqrt t))
            (Ioi 0) 0 := hc.continuousAt.continuousWithinAt
        change Tendsto (fun u : ℝ => B * (e + K * Real.sqrt u))
          (𝓝[>] (0 : ℝ)) (𝓝 (B * (e + K * Real.sqrt 0))) at h
        simpa only [Real.sqrt_zero, mul_zero, add_zero] using h
      have hbnd : ∀ᶠ t in 𝓝[>] (0 : ℝ), B * (e + K * Real.sqrt t) < δ :=
        hlim (Iio_mem_nhds heδ)
      filter_upwards [self_mem_nhdsWithin, hbnd] with t ht hsmall
      intro x hx
      by_cases hz : A.cutoff i x = 0
      · rw [hz, zero_mul, norm_zero]
        exact hδ.le
      · obtain ⟨hxK, hxw⟩ := ao_initial_eval A i hx hz f
        have hl := hlocal t ht ((A.chart i).toChart x) hxK
        rw [hxw] at hl
        rw [norm_mul]
        change ‖A.cutoff i x‖ *
          ‖chartApprox (A.chart i) (a i) (A.cutoff i) t f ((A.chart i).toChart x) -
            A.cutoff i x * f x‖ ≤ δ
        exact (mul_le_mul (hχB x hx) hl (norm_nonneg _) hB).trans hsmall.le
    have hall := Filter.eventually_all.mpr hnear
    filter_upwards [hall] with t ht
    have hpt (x : E n) (hx : x ∈ closure Ω) :
        ‖approxOp A a t f x - f x‖ ≤ (A.count : ℝ) * δ := by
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
      rw [he]
      calc
        _ ≤ ∑ i : Fin A.count,
            ‖A.cutoff i x * (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x -
              A.cutoff i x * f x)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin A.count, δ := Finset.sum_le_sum (fun i _ => ht i x hx)
        _ = _ := by simp
    have hsup : supNorm Ω (fun x => approxOp A a t f x - f x) ≤
        (A.count : ℝ) * δ := by
      apply csSup_le ⟨0, Set.mem_insert 0 _⟩
      intro v hv
      change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖approxOp A a t f x - f x‖} at hv
      rcases Set.mem_insert_iff.mp hv with h | h
      · rw [h]
        exact mul_nonneg (Nat.cast_nonneg _) hδ.le
      · obtain ⟨x, hx, rfl⟩ := h
        exact hpt x hx
    exact hsup.trans_lt hδcount
/-- The cutoff in the output variable removes the chart-edge singularity. -/
 def ao_patched_kernel (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) (p : (ℝ × E n) × E n) : ℝ :=
  A.cutoff i p.1.2 * chartKernel (A.chart i) (a i) p.1.1
    ((A.chart i).toChart p.1.2) p.2
/-- The patched kernel is smooth jointly in positive time and both spatial variables. -/
 lemma ao_patched_kernel_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ContDiffOn ℝ ∞ (ao_patched_kernel A a i)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let c := A.chart i
  let χ := A.cutoff i
  let P := (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ (univ : Set (E n))
  have hP : IsOpen P := (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  let G : (ℝ × E n) × E n → (ℝ × E n) × E n :=
    fun p => ((p.1.1, c.toChart p.1.2), p.2)
  let X : (ℝ × E n) × E n → E n := fun p => p.1.2
  have hX : ContDiff ℝ ∞ X := contDiff_snd.comp contDiff_fst
  intro p hp
  by_cases hx : X p ∈ c.target
  · have hto := c.smooth_to.contDiffAt (c.target_open.mem_nhds hx)
    have hG : ContDiffAt ℝ ∞ G p := by
      exact ((contDiff_fst.comp contDiff_fst).contDiffAt.prodMk
        (hto.comp p hX.contDiffAt)).prodMk contDiff_snd.contDiffAt
    have hGp : G p ∈ P := ⟨⟨hp.1.1, mem_univ _⟩, mem_univ _⟩
    have houter := (ao_kernel_smooth c (a i)).contDiffAt (hP.mem_nhds hGp)
    have hkernel : ContDiffAt ℝ ∞
        (fun q => chartKernel c (a i) q.1.1 (c.toChart q.1.2) q.2) p :=
      houter.comp p hG
    have hχ : ContDiffAt ℝ ∞ (fun q => χ (X q)) p :=
      ((A.cutoff_smooth i).comp hX).contDiffAt
    exact (hχ.mul hkernel).contDiffWithinAt
  · have hs : X p ∉ tsupport χ := fun h => hx (A.cutoff_support i h)
    have he : ao_patched_kernel A a i =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      have hnear := (ao_cutoff_zero_near hs).comp_tendsto (hX.continuous.tendsto p)
      filter_upwards [hnear] with q hq
      change χ (X q) = 0 at hq
      change χ (X q) * chartKernel c (a i) q.1.1 (c.toChart (X q)) q.2 = 0
      rw [hq, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
/-- A compact weighted integral with time and evaluation point as parameters. -/
def ao_jetIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set (E n)) (w : E n → ℝ) (F : (ℝ × E n) × E n → V)
    (t : ℝ) (x : E n) : V :=
  ∫ y in K, w y • F ((t, x), y)
/-- Restrict the parameter derivative to its spatial input. -/
def ao_spacePartial {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (ℝ × E n) × E n → V) (p : (ℝ × E n) × E n) : E n →L[ℝ] V :=
  (ao_partial F p).comp (ContinuousLinearMap.inr ℝ ℝ (E n))
/-- Evaluate the parameter derivative in the unit time direction. -/
def ao_timePartial (F : (ℝ × E n) × E n → ℝ)
    (p : (ℝ × E n) × E n) : ℝ :=
  ao_partial F p (ContinuousLinearMap.inl ℝ ℝ (E n) 1)
/-- Spatial partial derivatives of the joint kernel remain jointly smooth. -/
lemma ao_spacePartial_smooth {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (ℝ × E n) × E n → V}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (ao_spacePartial F)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let L : ((ℝ × E n) →L[ℝ] V) →L[ℝ] (E n →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ (E n) (ℝ × E n) V).flip
      (ContinuousLinearMap.inr ℝ ℝ (E n))
  exact L.contDiff.comp_contDiffOn
    (ao_partial_smooth (isOpen_Ioi.prod isOpen_univ) hF)
/-- The time partial derivative is jointly smooth. -/
lemma ao_timePartial_smooth {F : (ℝ × E n) × E n → ℝ}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (ao_timePartial F)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  let L : ((ℝ × E n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inl ℝ ℝ (E n) 1)
  exact L.contDiff.comp_contDiffOn
    (ao_partial_smooth (isOpen_Ioi.prod isOpen_univ) hF)
/-- A spatial derivative of a compact weighted kernel integral is the integral
of the spatial partial derivative of the kernel. -/
lemma ao_jetIntegral_space_deriv {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {K : Set (E n)} (hK : IsCompact K) {w : E n → ℝ} (hw : ContinuousOn w K)
    {F : (ℝ × E n) × E n → V}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : E n) :
    HasFDerivAt (ao_jetIntegral K w F t)
      (ao_jetIntegral K w (ao_spacePartial F) t x) x := by
  obtain ⟨hi, hd⟩ := ao_compact_integral_deriv (isOpen_Ioi.prod isOpen_univ)
    hK hw hF (x := (t, x)) ⟨ht, mem_univ _⟩
  let L : ((ℝ × E n) →L[ℝ] V) →L[ℝ] (E n →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ (E n) (ℝ × E n) V).flip
      (ContinuousLinearMap.inr ℝ ℝ (E n))
  have he : L (∫ y in K, w y • ao_partial F ((t, x), y)) =
      ao_jetIntegral K w (ao_spacePartial F) t x := by
    calc
      _ = ∫ y in K, L (w y • ao_partial F ((t, x), y)) :=
        (L.integral_comp_comm hi).symm
      _ = _ := by
        unfold ao_jetIntegral
        apply setIntegral_congr_fun hK.isClosed.measurableSet
        intro y _
        change L (w y • ao_partial F ((t, x), y)) =
          w y • L (ao_partial F ((t, x), y))
        exact map_smul L (w y) (ao_partial F ((t, x), y))
  have hs := hd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  change HasFDerivAt (ao_jetIntegral K w F t)
    (L (∫ y in K, w y • ao_partial F ((t, x), y))) x at hs
  rw [he] at hs
  exact hs
/-- A time derivative of a compact weighted kernel integral is the integral
of the time partial derivative of the kernel. -/
lemma ao_jetIntegral_time_deriv
    {K : Set (E n)} (hK : IsCompact K) {w : E n → ℝ} (hw : ContinuousOn w K)
    {F : (ℝ × E n) × E n → ℝ}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : E n) :
    HasDerivAt (fun s => ao_jetIntegral K w F s x)
      (ao_jetIntegral K w (ao_timePartial F) t x) t := by
  obtain ⟨hi, hd⟩ := ao_compact_integral_deriv (isOpen_Ioi.prod isOpen_univ)
    hK hw hF (x := (t, x)) ⟨ht, mem_univ _⟩
  let L : ((ℝ × E n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (ContinuousLinearMap.inl ℝ ℝ (E n) 1)
  have he : L (∫ y in K, w y • ao_partial F ((t, x), y)) =
      ao_jetIntegral K w (ao_timePartial F) t x := by
    calc
      _ = ∫ y in K, L (w y • ao_partial F ((t, x), y)) :=
        (L.integral_comp_comm hi).symm
      _ = _ := by
        unfold ao_jetIntegral
        apply setIntegral_congr_fun hK.isClosed.measurableSet
        intro y _
        change L (w y • ao_partial F ((t, x), y)) =
          w y • L (ao_partial F ((t, x), y))
        exact map_smul L (w y) (ao_partial F ((t, x), y))
  have hs := (hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
  change HasDerivAt (fun s => ao_jetIntegral K w F s x)
    (L (∫ y in K, w y • ao_partial F ((t, x), y))) t at hs
  rw [he] at hs
  exact hs
/-- A uniform bound on the kernel difference over a compact source yields
a time-continuity modulus independent of the weight. -/
 lemma ao_jetIntegral_uniform {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {K S : Set (E n)} (hK : IsCompact K) (hS : IsCompact S)
    {F : (ℝ × E n) × E n → V}
    (hF : ContinuousOn F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ S, ∀ (w : E n → ℝ) (D : ℝ),
      ContinuousOn w K → 0 ≤ D → (∀ y ∈ K, ‖w y‖ ≤ D) →
      ‖ao_jetIntegral K w F s x - ao_jetIntegral K w F t x‖ ≤ η * D := by
  let T := Icc (t / 2) (t + t / 2)
  let P := (T ×ˢ S) ×ˢ K
  have hP : IsCompact P := (isCompact_Icc.prod hS).prod hK
  have hT : T ⊆ Ioi (0 : ℝ) := by
    intro u hu
    exact (by linarith only [ht] : 0 < t / 2).trans_le hu.1
  have hFc : ContinuousOn F P :=
    hF.mono (fun _ hp => ⟨⟨hT hp.1.1, mem_univ _⟩, mem_univ _⟩)
  let M : ℝ := ∫ y in K, (1 : ℝ)
  have hM : 0 ≤ M := integral_nonneg (fun _ => zero_le_one)
  let κ := η / (M + 1)
  have hκ : 0 < κ := div_pos hη (by linarith only [hM])
  have hκM : κ * M ≤ η := by
    have he : κ * (M + 1) = η := by
      dsimp only [κ]
      exact div_mul_cancel₀ _ (by linarith only [hM] : M + 1 ≠ 0)
    nlinarith only [he, hκ]
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hP.uniformContinuousOn_of_continuous hFc) κ hκ
  have htT : t ∈ T := ⟨by linarith only [ht], by linarith only [ht]⟩
  have hTn : T ∈ 𝓝 t := Icc_mem_nhds (by linarith only [ht]) (by linarith only [ht])
  filter_upwards [hTn, Metric.ball_mem_nhds t hδ] with s hs hdist
  intro x hx w D hw hD hwD
  have hpoint (y : E n) (hy : y ∈ K) :
      ‖F ((s, x), y) - F ((t, x), y)‖ ≤ κ := by
    have h := hmod ((s, x), y) ⟨⟨hs, hx⟩, hy⟩
      ((t, x), y) ⟨⟨htT, hx⟩, hy⟩
    have hdist' : dist ((s, x), y) ((t, x), y) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
        (Metric.mem_ball.mp hdist)
    have hlt : ‖F ((s, x), y) - F ((t, x), y)‖ < κ := by
      simpa only [dist_eq_norm] using h hdist'
    exact hlt.le
  have hc (u : ℝ) (hu : u ∈ T) :
      ContinuousOn (fun y => w y • F ((u, x), y)) K := by
    have hm : Continuous (fun y : E n => ((u, x), y)) :=
      continuous_const.prodMk continuous_id
    exact hw.smul (hFc.comp hm.continuousOn (fun y hy => ⟨⟨hu, hx⟩, hy⟩))
  have his : IntegrableOn (fun y => w y • F ((s, x), y)) K volume :=
    (hc s hs).integrableOn_compact hK
  have hit : IntegrableOn (fun y => w y • F ((t, x), y)) K volume :=
    (hc t htT).integrableOn_compact hK
  have hci : IntegrableOn (fun _ : E n => D * κ) K volume :=
    continuousOn_const.integrableOn_compact hK
  unfold ao_jetIntegral
  rw [← integral_sub his hit]
  calc
    _ ≤ ∫ _y in K, D * κ := by
      apply norm_integral_le_of_norm_le hci
      refine ae_restrict_of_forall_mem hK.isClosed.measurableSet ?_
      intro y hy
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hwD y hy) (hpoint y hy) (norm_nonneg _) hD
    _ = (D * κ) * M := by
      dsimp only [M]
      rw [← integral_const_mul]
      simp
    _ = D * (κ * M) := mul_assoc _ _ _
    _ ≤ D * η := mul_le_mul_of_nonneg_left hκM hD
    _ = η * D := mul_comm _ _
/-- The uniform spatial norm of the input bounds every cutoff weight. -/
lemma ao_input_weight_bound (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k) (i : Fin A.count) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        0 ≤ supNorm Ω f ∧ ∀ y ∈ ao_workSet A i,
          ‖chartCoordinateInput (A.chart i) (A.cutoff i) f y‖ ≤ B * supNorm Ω f := by
  obtain ⟨C, hC⟩ := (compact_closure hΩ).bddAbove_image
    (A.cutoff_smooth i).continuous.norm.continuousOn
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B, hB, ?_⟩
  intro f hf
  obtain ⟨N, hN⟩ := bounded_of_continuousOn hΩ hf
  have hb : ValuesBounded Ω f := by
    refine ⟨max 0 N, ?_⟩
    intro v hv
    change v ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖f x‖} at hv
    rcases Set.mem_insert_iff.mp hv with hv | hv
    · rw [hv]
      exact le_max_left _ _
    · obtain ⟨x, hx, rfl⟩ := hv
      exact (by simpa only [Real.norm_eq_abs] using hN x hx : ‖f x‖ ≤ N).trans
        (le_max_right _ _)
  have h0 : 0 ≤ supNorm Ω f := le_csSup hb (Set.mem_insert 0 _)
  refine ⟨h0, ?_⟩
  intro y hy
  have hyQ := ao_workSet_box A i hy
  have hx := ao_source_mem_closure (A.chart i) hyQ hy.2
  have hχ : ‖A.cutoff i ((A.chart i).ofChart y)‖ ≤ B :=
    (hC (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hval : ‖f ((A.chart i).ofChart y)‖ ≤ supNorm Ω f :=
    le_csSup hb (Set.mem_insert_of_mem 0 ⟨_, hx, rfl⟩)
  rw [chartCoordinateInput, if_pos hyQ, norm_mul]
  exact mul_le_mul hχ hval (norm_nonneg _) hB
/-- Nonnegative pointwise bounds pass to the concrete supremum. -/
lemma ao_sup_le {V : Type*} [NormedAddCommGroup V] {g : E n → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ closure Ω, ‖g x‖ ≤ C) :
    supNorm Ω g ≤ C := by
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro r hr
  change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
  rcases Set.mem_insert_iff.mp hr with he | he
  · rw [he]
    exact hC
  · obtain ⟨x, hx, rfl⟩ := he
    exact h x hx
/-- Summing a finite family of kernel-difference estimates. -/
 lemma ao_sum_diff_le {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    {P Q : ι → V} {C : ℝ} (h : ∀ i, ‖P i - Q i‖ ≤ C) :
    ‖(∑ i, P i) - (∑ i, Q i)‖ ≤ (Fintype.card ι : ℝ) * C := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖P i - Q i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp
/-- The four ordinary jets of the approximate operator are the corresponding
finite sums of compact weighted kernel integrals. -/
 lemma ao_jet_representations (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    let K := ao_workSet A
    let w := fun i => chartCoordinateInput (A.chart i) (A.cutoff i) f
    let F := ao_patched_kernel A a
    (∀ t x, approxOp A a t f x = ∑ i, ao_jetIntegral (K i) (w i) (F i) t x) ∧
      (∀ t, 0 < t → ∀ x, fderiv ℝ (approxOp A a t f) x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_spacePartial (F i)) t x) ∧
      (∀ t, 0 < t → ∀ x, fderiv ℝ (fderiv ℝ (approxOp A a t f)) x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_spacePartial (ao_spacePartial (F i))) t x) ∧
      (∀ t, 0 < t → ∀ x, timeApproxOp A a t f x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_timePartial (F i)) t x) := by
  dsimp only
  let K := ao_workSet A
  let w := fun i => chartCoordinateInput (A.chart i) (A.cutoff i) f
  let F := ao_patched_kernel A a
  have hK (i : Fin A.count) := ao_workSet_compact A i
  have hw (i : Fin A.count) := ao_workInput_cont A i hf
  have hF (i : Fin A.count) := ao_patched_kernel_smooth A a i
  have h0 (t : ℝ) (x : E n) :
      approxOp A a t f x = ∑ i, ao_jetIntegral (K i) (w i) (F i) t x := by
    unfold approxOp
    apply Finset.sum_congr rfl
    intro i _
    unfold pulledChartApprox
    rw [ao_chart_restrict A a i t f]
    change A.cutoff i x * (∫ y in K i, w i y •
      chartKernel (A.chart i) (a i) t ((A.chart i).toChart x) y) = _
    rw [← integral_const_mul]
    unfold ao_jetIntegral
    apply setIntegral_congr_fun (hK i).isClosed.measurableSet
    intro y _
    simp only [F, ao_patched_kernel, smul_eq_mul]
    ring
  have h1 (t : ℝ) (ht : 0 < t) (x : E n) :
      fderiv ℝ (approxOp A a t f) x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_spacePartial (F i)) t x := by
    rw [funext (h0 t)]
    exact (HasFDerivAt.fun_sum fun i _ =>
      ao_jetIntegral_space_deriv (hK i) (hw i) (hF i) ht x).fderiv
  refine ⟨h0, h1, ?_, ?_⟩
  · intro t ht x
    rw [funext (h1 t ht)]
    exact (HasFDerivAt.fun_sum fun i _ => ao_jetIntegral_space_deriv
      (hK i) (hw i) (ao_spacePartial_smooth (hF i)) ht x).fderiv
  · intro t ht x
    unfold timeApproxOp
    have he : (fun s => approxOp A a s f x) =
        fun s => ∑ i, ao_jetIntegral (K i) (w i) (F i) s x :=
      funext (fun s => h0 s x)
    rw [he]
    exact (HasDerivAt.fun_sum fun i _ =>
      ao_jetIntegral_time_deriv (hK i) (hw i) (hF i) ht x).deriv
/-- The positive-time spatial slice and its ordinary first derivative are smooth. -/
 lemma ao_slice_smooth (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (approxOp A a t f) ∧ ContDiff ℝ ∞ (fderiv ℝ (approxOp A a t f)) := by
  have hm : ContDiff ℝ ∞ (fun x : E n => (t, x)) := by fun_prop
  have hc : ContDiff ℝ ∞ (approxOp A a t f) :=
    (approxOp_joint_contDiff hn hΩ A a hf).comp_contDiff hm
      (fun _ => ⟨ht, mem_univ _⟩)
  exact ⟨hc, (contDiff_infty_iff_fderiv.mp hc).2⟩
/-- On the closure, differences of smooth ambient functions have the
ordinary differences of first and second derivatives as their within jets. -/
 lemma ao_within_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : Scalar n} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ContDiff ℝ ∞ (fderiv ℝ f)) (hg' : ContDiff ℝ ∞ (fderiv ℝ g)) :
    EqOn (dWithin Ω (fun x => f x - g x))
      (fun x => fderiv ℝ f x - fderiv ℝ g x) (closure Ω) ∧
      EqOn (d2Within Ω (fun x => f x - g x))
        (fun x => fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) (closure Ω) := by
  have hd (x : E n) (hx : x ∈ closure Ω) :
      dWithin Ω (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := by
    unfold dWithin
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
      ((hf.sub hg).differentiable (by simp) x)]
    exact fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  refine ⟨hd, ?_⟩
  intro x hx
  unfold d2Within
  rw [fderivWithin_congr' hd hx, fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
    ((hf'.sub hg').differentiable (by simp) x)]
  exact fderiv_fun_sub (hf'.differentiable (by simp) x) (hg'.differentiable (by simp) x)
/-- P06: positive-time continuity of the spatial second jet and time derivative
is uniform over inputs in a bounded sup-norm ball. -/
theorem approxOp_jet_time_continuity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        c2Norm Ω (fun x => approxOp A a s f x - approxOp A a t f x) +
          supNorm Ω (fun x => timeApproxOp A a s f x - timeApproxOp A a t f x) ≤
            ε * supNorm Ω f := by
  classical
  let K := ao_workSet A
  let F := ao_patched_kernel A a
  let η : ℝ := ε / (4 * ((A.count : ℝ) + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηcount : (A.count : ℝ) * η ≤ ε / 4 := by
    have he : η * (4 * ((A.count : ℝ) + 1)) = ε := by
      dsimp only [η]
      exact div_mul_cancel₀ _ (by positivity : 4 * ((A.count : ℝ) + 1) ≠ 0)
    nlinarith only [he, hη]
  have hS := compact_closure hΩ
  have hBex (i : Fin A.count) := ao_input_weight_bound hΩ A i
  choose B hB0 hB using hBex
  let ζ (i : Fin A.count) := η / (B i + 1)
  have hζ (i : Fin A.count) : 0 < ζ i := div_pos hη (by linarith only [hB0 i])
  have hζB (i : Fin A.count) : ζ i * B i ≤ η := by
    have he : ζ i * (B i + 1) = η := by
      dsimp only [ζ]
      exact div_mul_cancel₀ _ (by linarith only [hB0 i] : B i + 1 ≠ 0)
    nlinarith only [he, hζ i]
  have hnear (i : Fin A.count) :
      ∀ᶠ s in 𝓝 t, ∀ x ∈ closure Ω, ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (F i) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (F i) t x‖ ≤ η * supNorm Ω f ∧
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (F i)) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (F i)) t x‖ ≤ η * supNorm Ω f ∧
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (ao_spacePartial (F i))) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_spacePartial (ao_spacePartial (F i))) t x‖ ≤ η * supNorm Ω f ∧
        ‖ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_timePartial (F i)) s x -
          ao_jetIntegral (K i) (chartCoordinateInput (A.chart i) (A.cutoff i) f)
              (ao_timePartial (F i)) t x‖ ≤ η * supNorm Ω f := by
    have hc := ao_patched_kernel_smooth A a i
    have hc1 := ao_spacePartial_smooth hc
    have hc2 := ao_spacePartial_smooth hc1
    have hct := ao_timePartial_smooth hc
    have hK := ao_workSet_compact A i
    have h0 := ao_jetIntegral_uniform hK hS hc.continuousOn ht (hζ i)
    have h1 := ao_jetIntegral_uniform hK hS hc1.continuousOn ht (hζ i)
    have h2 := ao_jetIntegral_uniform hK hS hc2.continuousOn ht (hζ i)
    have h3 := ao_jetIntegral_uniform hK hS hct.continuousOn ht (hζ i)
    filter_upwards [h0, h1, h2, h3] with s hs0 hs1 hs2 hs3
    intro x hx f hf
    let w := chartCoordinateInput (A.chart i) (A.cutoff i) f
    let D := B i * supNorm Ω f
    obtain ⟨hval, hweight⟩ := hB i f hf
    have hw := ao_workInput_cont A i hf
    have hD : 0 ≤ D := mul_nonneg (hB0 i) hval
    have hb : ζ i * D ≤ η * supNorm Ω f := by
      dsimp only [D]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hζB i) hval
    exact ⟨(hs0 x hx w D hw hD hweight).trans hb,
      (hs1 x hx w D hw hD hweight).trans hb,
      (hs2 x hx w D hw hD hweight).trans hb,
      (hs3 x hx w D hw hD hweight).trans hb⟩
  have hall := Filter.eventually_all.mpr hnear
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨ρ, hρ, ?_⟩
  intro s hs hst f hf
  have hsball : s ∈ Metric.ball t ρ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hst
  have hlocal := hball hsball
  have hval : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := ao_jet_representations A a hf
  obtain ⟨hss, hss'⟩ := ao_slice_smooth hn hΩ A a hf hs
  obtain ⟨htt, htt'⟩ := ao_slice_smooth hn hΩ A a hf ht
  obtain ⟨hd1, hd2⟩ := ao_within_sub_jets hΩ hss htt hss' htt'
  let C := ε / 4 * supNorm Ω f
  have hC : 0 ≤ C := mul_nonneg (by linarith only [hε]) hval
  have hfinal : (Fintype.card (Fin A.count) : ℝ) * (η * supNorm Ω f) ≤ C := by
    rw [Fintype.card_fin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hηcount hval
  have hv (x : E n) (hx : x ∈ closure Ω) :
      ‖approxOp A a s f x - approxOp A a t f x‖ ≤ C := by
    rw [h0 s x, h0 t x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).1)).trans hfinal
  have hgrad (x : E n) (hx : x ∈ closure Ω) :
      ‖dWithin Ω (fun y => approxOp A a s f y - approxOp A a t f y) x‖ ≤ C := by
    rw [hd1 hx]
    change ‖fderiv ℝ (approxOp A a s f) x - fderiv ℝ (approxOp A a t f) x‖ ≤ C
    rw [h1 s hs x, h1 t ht x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).2.1)).trans hfinal
  have hhess (x : E n) (hx : x ∈ closure Ω) :
      ‖d2Within Ω (fun y => approxOp A a s f y - approxOp A a t f y) x‖ ≤ C := by
    rw [hd2 hx]
    change ‖fderiv ℝ (fderiv ℝ (approxOp A a s f)) x -
      fderiv ℝ (fderiv ℝ (approxOp A a t f)) x‖ ≤ C
    rw [h2 s hs x, h2 t ht x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).2.2.1)).trans hfinal
  have htime (x : E n) (hx : x ∈ closure Ω) :
      ‖timeApproxOp A a s f x - timeApproxOp A a t f x‖ ≤ C := by
    rw [h3 s hs x, h3 t ht x]
    exact (ao_sum_diff_le (fun i => (hlocal i x hx f hf).2.2.2)).trans hfinal
  have hv' := ao_sup_le hC hv
  have hg' := ao_sup_le hC hgrad
  have hh' := ao_sup_le hC hhess
  have ht' := ao_sup_le hC htime
  unfold c2Norm c1Norm
  dsimp only [C] at hv' hg' hh' ht'
  linarith only [hv', hg', hh', ht']
/-- A finite sum of compact weighted kernel integrals has a time modulus uniform
over continuous inputs, for any complete normed target space. -/
 lemma ao_weighted_sum_time_modulus {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (J : Fin A.count → (ℝ × E n) × E n → V)
    (hJ : ∀ i, ContDiffOn ℝ ∞ (J i)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω,
      ‖(∑ i, ao_jetIntegral (ao_workSet A i)
          (chartCoordinateInput (A.chart i) (A.cutoff i) f) (J i) s x) -
        (∑ i, ao_jetIntegral (ao_workSet A i)
          (chartCoordinateInput (A.chart i) (A.cutoff i) f) (J i) t x)‖ ≤
        ε * supNorm Ω f := by
  classical
  let δ : ℝ := ε / ((A.count : ℝ) + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδcount : (A.count : ℝ) * δ ≤ ε := by
    have he : δ * ((A.count : ℝ) + 1) = ε := by
      dsimp only [δ]
      exact div_mul_cancel₀ _ (by positivity : (A.count : ℝ) + 1 ≠ 0)
    nlinarith only [he, hδ]
  have hnear (i : Fin A.count) :
      ∀ᶠ s in 𝓝 t, ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        ∀ x ∈ closure Ω,
          ‖ao_jetIntegral (ao_workSet A i)
              (chartCoordinateInput (A.chart i) (A.cutoff i) f) (J i) s x -
            ao_jetIntegral (ao_workSet A i)
              (chartCoordinateInput (A.chart i) (A.cutoff i) f) (J i) t x‖ ≤
            δ * supNorm Ω f := by
    obtain ⟨B, hB, hb⟩ := ao_input_weight_bound hΩ A i
    let ζ := δ / (B + 1)
    have hζ : 0 < ζ := div_pos hδ (by linarith only [hB])
    have hζB : ζ * B ≤ δ := by
      have he : ζ * (B + 1) = δ := by
        dsimp only [ζ]
        exact div_mul_cancel₀ _ (by linarith only [hB] : B + 1 ≠ 0)
      nlinarith only [he, hζ]
    have hloc := ao_jetIntegral_uniform (ao_workSet_compact A i)
      (compact_closure hΩ) (hJ i).continuousOn ht hζ
    filter_upwards [hloc] with s hs
    intro f hf x hx
    obtain ⟨hval, hweight⟩ := hb f hf
    have h := hs x hx (chartCoordinateInput (A.chart i) (A.cutoff i) f)
      (B * supNorm Ω f) (ao_workInput_cont A i hf)
      (mul_nonneg hB hval) hweight
    apply h.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hζB hval
  have hall := Filter.eventually_all.mpr hnear
  filter_upwards [hall] with s hs
  intro f hf x hx
  have hval : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  have hb : (Fintype.card (Fin A.count) : ℝ) * (δ * supNorm Ω f) ≤
      ε * supNorm Ω f := by
    rw [Fintype.card_fin, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδcount hval
  exact (ao_sum_diff_le (fun i => hs i f hf x hx)).trans hb
/-- Differentiating a represented finite sum of weighted kernel integrals
gives the sum of the integrals of the spatial partials. The target space is
abstract so that the proof does not elaborate nested scalar derivatives. -/
 lemma ao_weighted_sum_space_fderiv {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : NormalAtlas Ω φ k) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω))
    (J : Fin A.count → (ℝ × E n) × E n → V)
    (hJ : ∀ i, ContDiffOn ℝ ∞ (J i)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    (g : E n → V) {u : ℝ} (hu : 0 < u)
    (hg : ∀ y : E n, g y =
      ∑ i : Fin A.count, ao_jetIntegral (ao_workSet A i)
        (chartCoordinateInput (A.chart i) (A.cutoff i) f) (J i) u y)
    (x : E n) :
    (fderiv ℝ g x : E n →L[ℝ] V) =
      ∑ i : Fin A.count, ao_jetIntegral (ao_workSet A i)
        (chartCoordinateInput (A.chart i) (A.cutoff i) f)
        (ao_spacePartial (V := V) (J i)) u x := by
  classical
  rw [funext hg]
  exact (HasFDerivAt.fun_sum fun i _ =>
    ao_jetIntegral_space_deriv (V := V) (ao_workSet_compact A i)
      (ao_workInput_cont A i hf) (hJ i) hu x).fderiv
/-- A positive-time family represented by smooth weighted kernels has a
spatial derivative with a time modulus uniform over continuous inputs.
The differentiation and comparison are performed in an abstract target
space, including when that space is itself a space of linear maps. -/
 lemma ao_weighted_sum_space_time_modulus {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (J : Fin A.count → (ℝ × E n) × E n → V)
    (hJ : ∀ i, ContDiffOn ℝ ∞ (J i)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    (G : ℝ → Scalar n → E n → V)
    (hrep : ∀ u : ℝ, 0 < u →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ y : E n,
        G u f y = ∑ i : Fin A.count, ao_jetIntegral (ao_workSet A i)
          (chartCoordinateInput (A.chart i) (A.cutoff i) f) (J i) u y)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        ‖(fderiv ℝ (G s f) x : E n →L[ℝ] V) -
          (fderiv ℝ (G t f) x : E n →L[ℝ] V)‖ ≤
          ε * supNorm Ω f := by
  classical
  let J' : Fin A.count → (ℝ × E n) × E n → (E n →L[ℝ] V) :=
    fun i => ao_spacePartial (V := V) (J i)
  have hJ' (i : Fin A.count) :
      ContDiffOn ℝ ∞ (J' i)
        ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) :=
    ao_spacePartial_smooth (V := V) (hJ i)
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp
    (ao_weighted_sum_time_modulus (V := E n →L[ℝ] V) hΩ A J' hJ' ht hε)
  refine ⟨ρ, hρ, ?_⟩
  intro s hs hst f hf x hx
  have hsball : s ∈ Metric.ball t ρ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hst
  have he (u : ℝ) (hu : 0 < u) :
      (fderiv ℝ (G u f) x : E n →L[ℝ] V) =
        ∑ i : Fin A.count, ao_jetIntegral (ao_workSet A i)
          (chartCoordinateInput (A.chart i) (A.cutoff i) f) (J' i) u x :=
    ao_weighted_sum_space_fderiv (V := V) A hf J hJ (G u f) hu
      (hrep u hu f hf) x
  rw [he s hs, he t ht]
  exact hb hsball f hf x hx
/-- The spatial Hessian kernel, with the two nested linear-map target spaces
specified explicitly. -/
 def ao_patched_hessian_kernel (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    (ℝ × E n) × E n → (E n →L[ℝ] (E n →L[ℝ] ℝ)) :=
  ao_spacePartial (V := E n →L[ℝ] ℝ)
    (ao_spacePartial (V := ℝ) (ao_patched_kernel A a i))
/-- The spatial Hessian kernel is smooth jointly at positive times. -/
 lemma ao_patched_hessian_kernel_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ContDiffOn ℝ ∞ (ao_patched_hessian_kernel A a i)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ ∞
      (ao_spacePartial (V := ℝ) (ao_patched_kernel A a i))
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) :=
    ao_spacePartial_smooth (V := ℝ) (ao_patched_kernel_smooth A a i)
  unfold ao_patched_hessian_kernel
  exact ao_spacePartial_smooth (V := E n →L[ℝ] ℝ) h₁
/-- The scalar time-partial kernel of the patched approximate operator. -/
 def ao_patched_time_kernel (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) : (ℝ × E n) × E n → ℝ :=
  ao_timePartial (ao_patched_kernel A a i)
/-- The scalar time-partial kernel is smooth jointly at positive times. -/
 lemma ao_patched_time_kernel_smooth (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ContDiffOn ℝ ∞ (ao_patched_time_kernel A a i)
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) := by
  unfold ao_patched_time_kernel
  exact ao_timePartial_smooth (ao_patched_kernel_smooth A a i)
/-- The ordinary spatial Hessian slice, with the types of the scalar slice
and its first derivative fixed before taking the second derivative. -/
 def ao_approxOp_hessian_slice (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (u : ℝ) (f : Scalar n) :
    E n → (E n →L[ℝ] (E n →L[ℝ] ℝ)) :=
  fderiv ℝ
    (fderiv ℝ (approxOp A a u f : E n → ℝ) :
      E n → (E n →L[ℝ] ℝ))
/-- The ordinary spatial Hessian slice has the weighted Hessian-kernel
representation at every positive time. -/
 lemma ao_approxOp_hessian_integral (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (u : ℝ) (hu : 0 < u) (f : Scalar n)
    (hf : ContinuousOn f (closure Ω)) (x : E n) :
    ao_approxOp_hessian_slice A a u f x =
      ∑ i : Fin A.count,
        ao_jetIntegral (V := E n →L[ℝ] (E n →L[ℝ] ℝ))
          (ao_workSet A i)
          (chartCoordinateInput (A.chart i) (A.cutoff i) f)
          (ao_patched_hessian_kernel A a i) u x := by
  obtain ⟨_, _, h₂, _⟩ := ao_jet_representations A a hf
  unfold ao_approxOp_hessian_slice ao_patched_hessian_kernel
  exact h₂ u hu x
/-- The ordinary time derivative has the weighted time-partial-kernel
representation at every positive time. -/
 lemma ao_timeApproxOp_integral (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (u : ℝ) (hu : 0 < u) (f : Scalar n)
    (hf : ContinuousOn f (closure Ω)) (x : E n) :
    timeApproxOp A a u f x =
      ∑ i : Fin A.count, ao_jetIntegral (V := ℝ) (ao_workSet A i)
        (chartCoordinateInput (A.chart i) (A.cutoff i) f)
        (ao_patched_time_kernel A a i) u x := by
  obtain ⟨_, _, _, ht⟩ := ao_jet_representations A a hf
  unfold ao_patched_time_kernel
  exact ht u hu x
/-- At positive time the spatial derivative of the ordinary Hessian has a
time modulus uniform over continuous inputs. Its kernel is the third spatial
partial of the patched kernel. -/
 lemma ao_third_spatial_jet_time_modulus
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        ‖(fderiv ℝ (ao_approxOp_hessian_slice A a s f) x :
            E n →L[ℝ] (E n →L[ℝ] (E n →L[ℝ] ℝ))) -
          (fderiv ℝ (ao_approxOp_hessian_slice A a t f) x :
            E n →L[ℝ] (E n →L[ℝ] (E n →L[ℝ] ℝ)))‖ ≤
          ε * supNorm Ω f := by
  exact ao_weighted_sum_space_time_modulus
    (V := E n →L[ℝ] (E n →L[ℝ] ℝ)) hΩ A
    (ao_patched_hessian_kernel A a) (ao_patched_hessian_kernel_smooth A a)
    (ao_approxOp_hessian_slice A a) (ao_approxOp_hessian_integral A a)
    ht hε
/-- At positive time the spatial derivative of the time derivative has a
time modulus uniform over continuous inputs. -/
 lemma ao_space_time_jet_time_modulus
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        ‖fderiv ℝ (timeApproxOp A a s f) x -
          fderiv ℝ (timeApproxOp A a t f) x‖ ≤ ε * supNorm Ω f := by
  exact ao_weighted_sum_space_time_modulus (V := ℝ) hΩ A
    (ao_patched_time_kernel A a) (ao_patched_time_kernel_smooth A a)
    (timeApproxOp A a) (ao_timeApproxOp_integral A a) ht hε
/-- At any positive time, the third spatial derivative and the spatial derivative
of the time derivative have time moduli uniform over continuous inputs. -/
theorem approxOp_high_jet_time_continuity
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (approxOp A a s f))) x -
          fderiv ℝ (fderiv ℝ (fderiv ℝ (approxOp A a t f))) x‖ ≤
          ε * supNorm Ω f ∧
        ‖fderiv ℝ (timeApproxOp A a s f) x -
          fderiv ℝ (timeApproxOp A a t f) x‖ ≤ ε * supNorm Ω f := by
  obtain ⟨ρ₃, hρ₃, hb₃⟩ := ao_third_spatial_jet_time_modulus hΩ A a ht hε
  obtain ⟨ρt, hρt, hbt⟩ := ao_space_time_jet_time_modulus hΩ A a ht hε
  refine ⟨min ρ₃ ρt, lt_min hρ₃ hρt, ?_⟩
  intro s hs hst f hf x hx
  constructor
  · exact hb₃ s hs (hst.trans_le (min_le_left ρ₃ ρt)) f hf x hx
  · exact hbt s hs (hst.trans_le (min_le_right ρ₃ ρt)) f hf x hx
/-- The joint time partial is the ordinary time derivative with fixed source
and evaluation point. -/
lemma ao_timePartial_hasDerivAt
    {F : (ℝ × E n) × E n → ℝ}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x y : E n) :
    HasDerivAt (fun s => F ((s, x), y)) (ao_timePartial F ((t, x), y)) t := by
  have hO : IsOpen ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ (univ : Set (E n))) :=
    (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  have hp : ((t, x), y) ∈ ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) :=
    ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  have hd : DifferentiableAt ℝ F ((t, x), y) :=
    ((contDiffOn_infty.mp hF 1).contDiffAt (hO.mem_nhds hp)).differentiableAt_one
  have h := hd.hasFDerivAt.comp (t, x)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (t, x) y)
  exact (h.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
/-- The joint spatial partial is the ordinary spatial derivative with fixed time
and source. -/
lemma ao_spacePartial_eq_fderiv {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (ℝ × E n) × E n → V}
    (hF : ContDiffOn ℝ ∞ F
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x y : E n) :
    ao_spacePartial F ((t, x), y) = fderiv ℝ (fun z => F ((t, z), y)) x := by
  have hO : IsOpen ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ (univ : Set (E n))) :=
    (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  have hp : ((t, x), y) ∈ ((Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ) :=
    ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  have hd : DifferentiableAt ℝ F ((t, x), y) :=
    ((contDiffOn_infty.mp hF 1).contDiffAt (hO.mem_nhds hp)).differentiableAt_one
  have h := hd.hasFDerivAt.comp (t, x)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (t, x) y)
  exact (h.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv.symm
/-- A fixed positive-determinant Gaussian is differentiable in time, and its
time derivative is smooth in the spatial argument. -/
 lemma ao_gaussian_time_regular (M : KernelMatrix n) (hM : 0 < Matrix.det M)
    {t : ℝ} (ht : 0 < t) :
    (∀ z : E n, DifferentiableAt ℝ (fun s => matrixGaussian M s z) t) ∧
      ContDiff ℝ ∞ (fun z : E n => deriv (fun s => matrixGaussian M s z) t) := by
  let F : (ℝ × E n) × E n → ℝ := fun p => matrixGaussian M p.1.1 p.1.2
  let P : Set ((ℝ × E n) × E n) :=
    (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) ×ˢ univ
  let L : (ℝ × E n) × E n → KernelMatrix n × (ℝ × E n) := fun p => (M, p.1)
  have hL : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_fst
  have hm : MapsTo L P {q | 0 < Matrix.det q.1 ∧ 0 < q.2.1} :=
    fun p hp => ⟨hM, hp.1.1⟩
  have hF : ContDiffOn ℝ ∞ F P :=
    matrixGaussian_joint_contDiff.comp hL.contDiffOn hm
  refine ⟨fun z => (ao_timePartial_hasDerivAt hF ht z 0).differentiableAt, ?_⟩
  have he : (fun z : E n => deriv (fun s => matrixGaussian M s z) t) =
      fun z => ao_timePartial F ((t, z), 0) :=
    funext fun z => (ao_timePartial_hasDerivAt hF ht z 0).deriv
  rw [he]
  have hc : ContDiff ℝ ∞ (fun z : E n => ((t, z), (0 : E n))) := by fun_prop
  exact (ao_timePartial_smooth hF).comp_contDiff hc
    (fun _ => ⟨⟨ht, mem_univ _⟩, mem_univ _⟩)
/-- The order (0,1) and (1,1) model jets have a common source-independent
Gaussian envelope; the reflected term has no larger envelope on the half-space. -/
lemma ao_time_model_majorants (hn : 0 < n) (k : Fin n) (b : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ M : KernelMatrix n, MatrixElliptic lam Λ M →
      ∀ t : ℝ, 0 < t → ∀ ξ ∈ modelDomain k b, ∀ y ∈ modelDomain k b,
        let G := fun z : E n => deriv (fun s => modelGaussian k b M s z y) t
        DifferentiableAt ℝ G ξ ∧
        ‖G ξ‖ ≤ C * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t (ξ - y) ∧
        ‖fderiv ℝ G ξ‖ ≤ C * t ^ (-(3 : ℝ) / 2) * ao_initialEnvelope d t (ξ - y) := by
  obtain ⟨C, d, hC, hd, hmaj⟩ := gaussian_mixed_majorants (n := n) hn hlam hlamΛ
  refine ⟨2 * C, d, by positivity, hd, ?_⟩
  intro M hM t ht ξ hξ y hy
  let g : E n → ℝ := fun z => deriv (fun s => matrixGaussian M s z) t
  let G : E n → ℝ := fun z => deriv (fun s => modelGaussian k b M s z y) t
  change DifferentiableAt ℝ G ξ ∧
    ‖G ξ‖ ≤ 2 * C * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t (ξ - y) ∧
    ‖fderiv ℝ G ξ‖ ≤ 2 * C * t ^ (-(3 : ℝ) / 2) * ao_initialEnvelope d t (ξ - y)
  obtain ⟨hdt, hg⟩ := ao_gaussian_time_regular M (matrixElliptic_det_pos hlam hlamΛ hM) ht
  have hg0 (z : E n) : ‖g z‖ ≤ C * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t z := by
    have h := (hmaj M hM 0 1 (by decide) t ht z).2
    have h' := (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg
      (fderiv ℝ (fun B : KernelMatrix n => gaussianMixedJet 0 1 B t z) M))).trans h
    have hb : ‖g z‖ ≤ C * t ^ (-(n : ℝ) / 2 - 1) *
        Real.exp (-d * ‖z‖ ^ 2 / t) := by
      simpa only [g, gaussianMixedJet, iteratedDeriv_one, norm_iteratedFDeriv_zero,
        Nat.cast_zero, Nat.cast_one, zero_div, sub_zero] using h'
    have hp : t ^ (-(n : ℝ) / 2 - 1) =
        t ^ (-(1 : ℝ)) * t ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_add ht]
      (congr 1; ring)
    exact hb.trans_eq (by rw [hp]; unfold ao_initialEnvelope; ring)
  have hg1 (z : E n) : ‖fderiv ℝ g z‖ ≤
      C * t ^ (-(3 : ℝ) / 2) * ao_initialEnvelope d t z := by
    have h := (hmaj M hM 1 1 (by decide) t ht z).2
    have h' := (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg
      (fderiv ℝ (fun B : KernelMatrix n => gaussianMixedJet 1 1 B t z) M))).trans h
    have hb : ‖fderiv ℝ g z‖ ≤ C * t ^ (-(n : ℝ) / 2 - 1 / 2 - 1) *
        Real.exp (-d * ‖z‖ ^ 2 / t) := by
      simpa only [g, gaussianMixedJet, iteratedDeriv_one, norm_iteratedFDeriv_one,
        Nat.cast_one] using h'
    have hp : t ^ (-(n : ℝ) / 2 - 1 / 2 - 1) =
        t ^ (-(3 : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_add ht]
      (congr 1; ring)
    exact hb.trans_eq (by rw [hp]; unfold ao_initialEnvelope; ring)
  have hshift (v : E n) :
      HasFDerivAt (fun z : E n => g (z - v)) (fderiv ℝ g (ξ - v)) ξ := by
    have hv : HasFDerivAt (fun z : E n => z - v)
        (ContinuousLinearMap.id ℝ (E n)) ξ := (hasFDerivAt_id ξ).sub_const v
    have hsimpa := ((hg.differentiable (by simp) (ξ - v)).hasFDerivAt.comp ξ hv)
    exact hsimpa
  by_cases hb : b = true
  · have hξ' : ξ ∈ coordinateHalfSpace k := by
      simpa only [modelDomain, if_pos hb] using hξ
    have hy' : y ∈ coordinateHalfSpace k := by
      simpa only [modelDomain, if_pos hb] using hy
    have henv := ao_initialEnvelope_le hd.le (le_refl d) ht
      (distance_le_reflected_distance k hξ' hy')
    have he : G = fun z => g (z - y) + g (z - coordinateReflection k y) := by
      funext z
      simp only [G, modelGaussian, if_pos hb, reflectedGaussian, g]
      exact ((hdt (z - y)).hasDerivAt.add
        (hdt (z - coordinateReflection k y)).hasDerivAt).deriv
    rw [he]
    have hder : HasFDerivAt
        (fun z : E n => g (z - y) + g (z - coordinateReflection k y))
        (fderiv ℝ g (ξ - y) + fderiv ℝ g (ξ - coordinateReflection k y)) ξ :=
      (hshift y).add (hshift (coordinateReflection k y))
    refine ⟨hder.differentiableAt, ?_, ?_⟩
    · calc
        _ ≤ ‖g (ξ - y)‖ + ‖g (ξ - coordinateReflection k y)‖ := norm_add_le _ _
        _ ≤ C * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t (ξ - y) +
            C * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t (ξ - y) :=
          add_le_add (hg0 _) ((hg0 _).trans
            (mul_le_mul_of_nonneg_left henv (by positivity)))
        _ = _ := by ring
    · rw [hder.fderiv]
      calc
        _ ≤ ‖fderiv ℝ g (ξ - y)‖ +
            ‖fderiv ℝ g (ξ - coordinateReflection k y)‖ := norm_add_le _ _
        _ ≤ C * t ^ (-(3 : ℝ) / 2) * ao_initialEnvelope d t (ξ - y) +
            C * t ^ (-(3 : ℝ) / 2) * ao_initialEnvelope d t (ξ - y) :=
          add_le_add (hg1 _) ((hg1 _).trans
            (mul_le_mul_of_nonneg_left henv (by positivity)))
        _ = _ := by ring
  · have he : G = fun z => g (z - y) := by
      funext z
      simp only [G, g, modelGaussian, if_neg hb]
    rw [he]
    refine ⟨(hshift y).differentiableAt, ?_, ?_⟩
    · exact (hg0 _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg ht.le _)) (ao_initialEnvelope_nonneg d ht _))
    · rw [(hshift y).fderiv]
      exact (hg1 _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg ht.le _)) (ao_initialEnvelope_nonneg d ht _))
/-- At positive time the patched time partial equals the output cutoff times
the ordinary coordinate time derivative, even off the chart target. -/
 lemma ao_patched_time_formula (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {t : ℝ} (ht : 0 < t) (x y : E n) :
    ao_timePartial (ao_patched_kernel A a i) ((t, x), y) =
      A.cutoff i x * deriv
        (fun s => chartKernel (A.chart i) (a i) s ((A.chart i).toChart x) y) t := by
  have h := ao_timePartial_hasDerivAt (ao_patched_kernel_smooth A a i) ht x y
  have h' := ao_timePartial_hasDerivAt (ao_kernel_smooth (A.chart i) (a i)) ht
    ((A.chart i).toChart x) y
  have hd := h'.differentiableAt.hasDerivAt.const_mul (A.cutoff i x)
  exact h.deriv.symm.trans hd.deriv
/-- Uniform time-jet envelopes after multiplying by the output cutoff and
pulling back by the chart. The spatial derivative vanishes off the support. -/
 lemma ao_patched_time_majorants (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 < d ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ x ∈ closure Ω, ∀ y ∈ ao_workSet A i,
        ‖ao_timePartial (ao_patched_kernel A a i) ((t, x), y)‖ ≤
          D * t ^ (-(1 : ℝ)) * ao_initialEnvelope d t ((A.chart i).toChart x - y) ∧
        ‖ao_spacePartial (ao_timePartial (ao_patched_kernel A a i)) ((t, x), y)‖ ≤
          D * t ^ (-(3 : ℝ) / 2) * ao_initialEnvelope d t ((A.chart i).toChart x - y) := by
  let c := A.chart i
  let χ := A.cutoff i
  let F := ao_patched_kernel A a i
  let J := ao_timePartial F
  have hJ := ao_timePartial_smooth (ao_patched_kernel_smooth A a i)
  obtain ⟨C, d, hC, hd, hG⟩ := ao_time_model_majorants hn k c.boundary
    (a i).lower_pos (a i).lower_le_upper
  obtain ⟨L₀, hL₀⟩ := (compact_closure hΩ).bddAbove_image
    (A.cutoff_smooth i).continuous.norm.continuousOn
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) :=
    (contDiff_infty_iff_fderiv.mp (A.cutoff_smooth i)).2
  obtain ⟨L₁, hL₁⟩ := (compact_closure hΩ).bddAbove_image
    hχ'.continuous.norm.continuousOn
  obtain ⟨L₂, hL₂, hAtlas⟩ := atlas_coeff_bounds A 1
  let L := max L₂ (max L₀ L₁)
  have hL : 0 ≤ L := (zero_le_one.trans hL₂).trans (le_max_left _ _)
  let D := L * C + L * (C * L)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D, d, hD, hd, ?_⟩
  intro t ht x hx y hy
  let G : E n → ℝ := fun z =>
    deriv (fun s => chartKernel c (a i) s z y) t
  let U := ao_initialEnvelope d t (c.toChart x - y)
  let T₁ := t ^ (-(1 : ℝ))
  let T₃ := t ^ (-(3 : ℝ) / 2)
  have hU : 0 ≤ U := ao_initialEnvelope_nonneg d ht.1 _
  have hT₁ : 0 ≤ T₁ := Real.rpow_nonneg ht.1.le _
  have hT₃ : 0 ≤ T₃ := Real.rpow_nonneg ht.1.le _
  have hT : T₁ ≤ T₃ := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
  have hformula (z : E n) : J ((t, z), y) = χ z * G (c.toChart z) :=
    ao_patched_time_formula A a i ht.1 z y
  change ‖J ((t, x), y)‖ ≤ D * T₁ * U ∧
    ‖ao_spacePartial J ((t, x), y)‖ ≤ D * T₃ * U
  rw [ao_spacePartial_eq_fderiv hJ ht.1 x y]
  by_cases hs : x ∈ tsupport χ
  · obtain ⟨z, hz, hzx⟩ := A.cutoff_working i hs
    have hzQ : z ∈ coordBox n c.radius :=
      fun j => (hz j).trans (A.workRadius_lt i)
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
    obtain ⟨hGd, hG0, hG1⟩ := hG ((a i).matrix y) ((a i).elliptic y)
      t ht.1 (c.toChart x) hξ y hy.2
    change DifferentiableAt ℝ G (c.toChart x) at hGd
    change ‖G (c.toChart x)‖ ≤ C * T₁ * U at hG0
    change ‖fderiv ℝ G (c.toChart x)‖ ≤ C * T₃ * U at hG1
    have hχL : ‖χ x‖ ≤ L :=
      (hL₀ (Set.mem_image_of_mem _ hx)).trans
        ((le_max_left L₀ L₁).trans (le_max_right L₂ _))
    have hχdL : ‖fderiv ℝ χ x‖ ≤ L :=
      (hL₁ (Set.mem_image_of_mem _ hx)).trans
        ((le_max_right L₀ L₁).trans (le_max_right L₂ _))
    have htoL : ‖fderiv ℝ c.toChart x‖ ≤ L := by
      rw [← hzx]
      have h := (hAtlas i z hzW).2.1
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_left _ _)
    have hχd : DifferentiableAt ℝ χ x := (A.cutoff_smooth i).differentiable (by simp) x
    have htod : DifferentiableAt ℝ c.toChart x :=
      ((contDiffOn_infty.mp c.smooth_to 1).contDiffAt
        (c.target_open.mem_nhds hxt)).differentiableAt_one
    have hprod := hχd.hasFDerivAt.mul (hGd.hasFDerivAt.comp x htod.hasFDerivAt)
    have hfd : fderiv ℝ (fun z => χ z * G (c.toChart z)) x =
        χ x • (fderiv ℝ G (c.toChart x)).comp (fderiv ℝ c.toChart x) +
          G (c.toChart x) • fderiv ℝ χ x := hprod.fderiv
    have hc : L * C ≤ D := le_add_of_nonneg_right (by positivity)
    have hcomp : ‖(fderiv ℝ G (c.toChart x)).comp (fderiv ℝ c.toChart x)‖ ≤
        (C * T₃ * U) * L := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hG1 htoL (norm_nonneg _) (by positivity))
    constructor
    · rw [hformula x, norm_mul]
      calc
        _ ≤ L * (C * T₁ * U) := mul_le_mul hχL hG0 (norm_nonneg _) hL
        _ = L * C * T₁ * U := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc hT₁) hU
    · rw [funext hformula, hfd]
      calc
        _ ≤ ‖χ x • (fderiv ℝ G (c.toChart x)).comp (fderiv ℝ c.toChart x)‖ +
            ‖G (c.toChart x) • fderiv ℝ χ x‖ := norm_add_le _ _
        _ ≤ L * ((C * T₃ * U) * L) + (C * T₁ * U) * L := by
          rw [norm_smul, norm_smul]
          exact add_le_add (mul_le_mul hχL hcomp (norm_nonneg _) hL)
            (mul_le_mul hG0 hχdL (norm_nonneg _) (by positivity))
        _ ≤ L * ((C * T₃ * U) * L) + (C * T₃ * U) * L :=
          add_le_add_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hC.le) hU) hL) _
        _ = _ := by dsimp only [D]; ring
  · have he : (fun z => J ((t, z), y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [ao_cutoff_zero_near hs] with z hz
      change χ z = 0 at hz
      rw [hformula z, hz, zero_mul]
    have he₀ : J ((t, x), y) = 0 := he.self_of_nhds
    have he₁ : HasFDerivAt (fun z => J ((t, z), y)) (0 : E n →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he
    rw [he₀, he₁.fderiv, norm_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩
/-- Integrating a compactly weighted kernel against an envelope is bounded by
the full-space envelope mass, independently of the working box. -/
lemma ao_weighted_envelope_integral_le {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set (E n)} (hK : IsCompact K) (w : E n → ℝ)
    (F : (ℝ × E n) × E n → V) (t : ℝ) (ht : 0 < t) (x ξ : E n)
    {d B D M : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : ∀ y ∈ K, ‖w y‖ ≤ B)
    (hF : ∀ y ∈ K, ‖F ((t, x), y)‖ ≤ D * ao_initialEnvelope d t (ξ - y))
    (hi : Integrable (fun y => ao_initialEnvelope d t (ξ - y)))
    (hm : (∫ y : E n, ao_initialEnvelope d t (ξ - y)) = M) :
    ‖ao_jetIntegral K w F t x‖ ≤ B * D * M := by
  have hmajor : Integrable (fun y => (B * D) * ao_initialEnvelope d t (ξ - y)) :=
    hi.const_mul (B * D)
  have hnonneg (y : E n) : 0 ≤ (B * D) * ao_initialEnvelope d t (ξ - y) :=
    mul_nonneg (mul_nonneg hB hD) (ao_initialEnvelope_nonneg d ht _)
  unfold ao_jetIntegral
  calc
    _ ≤ ∫ y in K, (B * D) * ao_initialEnvelope d t (ξ - y) := by
      apply norm_integral_le_of_norm_le hmajor.integrableOn
      refine ae_restrict_of_forall_mem hK.isClosed.measurableSet ?_
      intro y hy
      rw [norm_smul]
      calc
        _ ≤ B * (D * ao_initialEnvelope d t (ξ - y)) :=
          mul_le_mul (hw y hy) (hF y hy) (norm_nonneg _) hB
        _ = _ := by ring
    _ ≤ ∫ y : E n, (B * D) * ao_initialEnvelope d t (ξ - y) :=
      setIntegral_le_integral hmajor (ae_of_all _ hnonneg)
    _ = _ := by rw [integral_const_mul, hm]
/-- Each chart contribution to the ordinary time jets satisfies the expected
parabolic estimate with a constant independent of the input and time. -/
 lemma ao_time_integrals_bounds (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        ‖ao_jetIntegral (ao_workSet A i)
            (chartCoordinateInput (A.chart i) (A.cutoff i) f)
            (ao_timePartial (ao_patched_kernel A a i)) t x‖ ≤
          C * t ^ (-(1 : ℝ)) * supNorm Ω f ∧
        ‖ao_jetIntegral (ao_workSet A i)
            (chartCoordinateInput (A.chart i) (A.cutoff i) f)
            (ao_spacePartial (ao_timePartial (ao_patched_kernel A a i))) t x‖ ≤
          C * t ^ (-(3 : ℝ) / 2) * supNorm Ω f := by
  obtain ⟨D, d, hD, hd, hmajor⟩ := ao_patched_time_majorants hn hΩ A a i
  obtain ⟨B, hB, hweight⟩ := ao_input_weight_bound hΩ A i
  obtain ⟨M, _, hM, _, hmom⟩ := ao_initial_moments (n := n) hd
  refine ⟨B * D * M, by positivity, ?_⟩
  intro t ht f hf x hx
  obtain ⟨hnorm, hw⟩ := hweight f hf
  let ξ := (A.chart i).toChart x
  obtain ⟨hi, _, hm, _⟩ := hmom t ht.1 ξ
  have hK := ao_workSet_compact A i
  let w := chartCoordinateInput (A.chart i) (A.cutoff i) f
  let J := ao_timePartial (ao_patched_kernel A a i)
  have h0 := ao_weighted_envelope_integral_le hK w J t ht.1 x ξ
    (B := B * supNorm Ω f) (D := D * t ^ (-(1 : ℝ)))
    (mul_nonneg hB hnorm) (mul_nonneg hD (Real.rpow_nonneg ht.1.le _))
    hw (fun y hy => (hmajor t ht x hx y hy).1) hi hm
  have h1 := ao_weighted_envelope_integral_le hK w (ao_spacePartial J) t ht.1 x ξ
    (B := B * supNorm Ω f) (D := D * t ^ (-(3 : ℝ) / 2))
    (mul_nonneg hB hnorm) (mul_nonneg hD (Real.rpow_nonneg ht.1.le _))
    hw (fun y hy => (hmajor t ht x hx y hy).2) hi hm
  exact ⟨h0.trans_eq (by ring), h1.trans_eq (by ring)⟩
/-- P06: the uncancelled time derivative and its first spatial derivative. -/
theorem approxOp_time_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        supNorm Ω (timeApproxOp A a t f) ≤
            C * t ^ (-(1 : ℝ)) * supNorm Ω f ∧
        supNorm Ω (fderiv ℝ (timeApproxOp A a t f)) ≤
            C * t ^ (-(3 : ℝ) / 2) * supNorm Ω f := by
  classical
  choose C hC hlocal using (fun i : Fin A.count => ao_time_integrals_bounds hn hΩ A a i)
  let D := (∑ i : Fin A.count, C i) + 1
  have hsum : 0 ≤ ∑ i : Fin A.count, C i := Finset.sum_nonneg (fun i _ => hC i)
  have hD : 0 < D := by dsimp only [D]; linarith only [hsum]
  have hCD : (∑ i : Fin A.count, C i) ≤ D := le_add_of_nonneg_right zero_le_one
  refine ⟨D, hD, ?_⟩
  intro t ht f hf
  have hnrm : 0 ≤ supNorm Ω f := by
    unfold supNorm normValues
    exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
  obtain ⟨_, _, _, htime⟩ := ao_jet_representations A a hf
  let K := ao_workSet A
  let w := fun i => chartCoordinateInput (A.chart i) (A.cutoff i) f
  let J := fun i => ao_timePartial (ao_patched_kernel A a i)
  have hj (x : E n) :
      fderiv ℝ (timeApproxOp A a t f) x =
        ∑ i, ao_jetIntegral (K i) (w i) (ao_spacePartial (J i)) t x := by
    rw [funext (htime t ht.1)]
    exact (HasFDerivAt.fun_sum fun i _ =>
      ao_jetIntegral_space_deriv (ao_workSet_compact A i)
        (ao_workInput_cont A i hf)
        (ao_timePartial_smooth (ao_patched_kernel_smooth A a i)) ht.1 x).fderiv
  have h0 (x : E n) (hx : x ∈ closure Ω) :
      ‖timeApproxOp A a t f x‖ ≤ D * t ^ (-(1 : ℝ)) * supNorm Ω f := by
    rw [htime t ht.1 x]
    calc
      _ ≤ ∑ i, ‖ao_jetIntegral (K i) (w i) (J i) t x‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * t ^ (-(1 : ℝ)) * supNorm Ω f :=
        Finset.sum_le_sum (fun i _ => (hlocal i t ht f hf x hx).1)
      _ = (∑ i, C i) * t ^ (-(1 : ℝ)) * supNorm Ω f := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg ht.1.le _)) hnrm
  have h1 (x : E n) (hx : x ∈ closure Ω) :
      ‖fderiv ℝ (timeApproxOp A a t f) x‖ ≤ D * t ^ (-(3 : ℝ) / 2) * supNorm Ω f := by
    rw [hj x]
    calc
      _ ≤ ∑ i, ‖ao_jetIntegral (K i) (w i) (ao_spacePartial (J i)) t x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i, C i * t ^ (-(3 : ℝ) / 2) * supNorm Ω f :=
        Finset.sum_le_sum (fun i _ => (hlocal i t ht f hf x hx).2)
      _ = (∑ i, C i) * t ^ (-(3 : ℝ) / 2) * supNorm Ω f := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg ht.1.le _)) hnrm
  have hB₀ : 0 ≤ D * t ^ (-(1 : ℝ)) * supNorm Ω f :=
    mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg ht.1.le _)) hnrm
  have hB₁ : 0 ≤ D * t ^ (-(3 : ℝ) / 2) * supNorm Ω f :=
    mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg ht.1.le _)) hnrm
  exact ⟨ao_sup_le hB₀ h0, ao_sup_le hB₁ h1⟩
end
end Chemotaxis.HigherDim.Existence
end


