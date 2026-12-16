-- Prove2me | Definitions.hex_75.hex_5a.Def_Chemotaxis_HigherDim_Existence_HeatOperatorGraph
-- name    : Chemotaxis_HigherDim_Existence_HeatOperatorGraph
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:57:12.240752+00:00
-- url     : https://prove2.me/theorems/755a434b-ee73-5d5b-badd-35afbfc9a792
-- title:
--   Corrected local heat operator on a smooth domain, the moving-endpoint derivative of its Volterra correction term, and the space of compatible Neumann jets
-- statement:
--   Let $\Omega\subset\mathbb R^n$ be a set with closure $\overline\Omega$ and let $\varphi$ be a real function on $\mathbb R^n$ (the defining function of $\Omega$ whenever a smooth bounded domain is assumed). Let $K$ be the Banach space of bounded continuous real functions on $\overline\Omega$ with the supremum norm, and let $\mathcal L(K)$ be the space of bounded linear operators on $K$ with the operator norm $\|\cdot\|$. For $f\in K$ write $\bar f$ for its extension by zero to $\mathbb R^n$. First and second derivatives $D\bar f$ and $D^2\bar f$ are always taken within $\overline\Omega$. For a function $g$ the quantity $\|g\|_\infty$ is the supremum over $\overline\Omega$ of $\|g(x)\|$ with the value $0$ adjoined, so it is always nonnegative, and $\|g\|_{C^2}=\|g\|_\infty+\|Dg\|_\infty+\|D^2g\|_\infty$. The Hölder norm of exponent $\theta\in(0,1)$ is $\|g\|_{\theta}=\|g\|_\infty+[g]_\theta$, where $[g]_\theta$ is the supremum of $\|g(x)-g(y)\|/|x-y|^\theta$ over $x\ne y$ in $\overline\Omega$ with the value $0$ adjoined. An operator $A\in\mathcal L(K)$ is called Hölder-finite if every $\overline{Af}$ has finite Hölder seminorm and the numbers $\|\overline{Af}\|_\theta$, $\|f\|\le1$, are bounded, and then $\|A\|_\theta$ denotes the supremum of these numbers with $0$ adjoined.
--
--   The construction takes place on top of an approximation datum consisting of three families $Z,\dot Z,R\colon\mathbb R\to\mathcal L(K)$ and constants $T,C_Z,C_R$ with the following standing properties. One has $0<T\le1$ and $C_Z,C_R\ge0$. The families $Z$ and $\dot Z$ are norm continuous on $(0,\infty)$, and $\dot Z(t)$ is the operator-norm derivative of $Z$ at every $t>0$. For each $f\in K$ and $t>0$ the function $\overline{Z(t)f}$ is $C^2$ on $\overline\Omega$ with finite $C^2$ norm, depends continuously on $t>0$ in the $C^2$ norm, satisfies the homogeneous Neumann condition $D(\overline{Z(t)f})\,\nabla\varphi=0$ on $\partial\Omega$, and $Z(t)f\to f$ in $K$ as $t\to0^+$. The residual satisfies $\overline{R(t)f}=\overline{\dot Z(t)f}-\Delta\,\overline{Z(t)f}$ on $\overline\Omega$ and is norm continuous on $(0,\infty)$. For $t\in(0,T]$ one has $\|Z(t)\|\le C_Z$, $\|R(t)\|\le C_R\,t^{-1/2}$, $\|\overline{Z(t)f}\|_\infty+\|D\overline{Z(t)f}\|_\infty\le C_Zt^{-1/2}\|f\|$ and $\|Z(t)f\|_{C^2}+\|\dot Z(t)f\|\le C_Zt^{-1}\|f\|$, and for every $\theta\in(0,1)$ there is a constant $C\ge0$ such that, for all $t\in(0,T]$ and all $f$ with $\bar f$ of finite Hölder seminorm, $\|Z(t)f\|_{C^2}+\|\dot Z(t)f\|\le C\,t^{-1+\theta/2}\|\bar f\|_\theta$ and $\|Z(t)f-f\|\le C\,t^{\theta/2}\|\bar f\|_\theta$, while (with possibly another constant) $R(t)$ is Hölder-finite with $\|R(t)\|_\theta\le C\,t^{-(1+\theta)/2}$, and $s\mapsto\|R(s)-R(t)\|_\theta\to0$ as $s\to t$ within $(0,T]$. Convolution of operator families is $(A*B)(t)=\int_0^tA(t-s)B(s)\,ds$ as a Bochner integral in $\mathcal L(K)$, the Volterra correction is $Q=\sum_{k\ge0}Q_k$ with $Q_0=-R$ and $Q_{k+1}=-R*Q_k$, and the correction time is $\tau=\min\{T,(2(C_R+1)(\pi+1))^{-2}\}$, so that $C_R\,\pi\sqrt\tau<1$. The beta integral is $B(p,q)=\int_0^1(1-s)^{-p}s^{-q}\,ds$ for $p,q<1$.
--
--   Objects defined here. The corrected local heat operator is
--   $$H(t)=\begin{cases}\mathrm{Id}_K,& t=0,\\ Z(t)+(Z*Q)(t),& t\ne0,\end{cases}$$
--   and the explicit positive-time expression for its derivative is
--   $$\dot H(t)=\dot Z(t)+Q(t)+(\dot Z*Q)(t).$$
--   Here $\dot H$ is only defined by this formula, and no statement is made here that it is the derivative of $H$. For $t\in\mathbb R$ the open time triangle is $\Delta_t=\{(v,s)\colon 0<v<t,\ 0<s<v\}$, and for a function $F$ on $\mathbb R^2$ its extension by zero outside $\Delta_t$ is the indicator-weighted function $\mathbf 1_{\Delta_t}F$. The mixed kernel on two independent time coordinates is $k(v,s)=\dot Z(v-s)\,Q(s)\in\mathcal L(K)$. Next, $J_1$ is the space of bounded continuous functions on $\overline\Omega$ with values in $(\mathbb R^n)^*$, $J_2$ the corresponding space with values in the bilinear forms $\mathcal L(\mathbb R^n,\mathcal L(\mathbb R^n,\mathbb R))$, and the jet space is the product $\mathcal J=K\times J_1\times J_2$ with the product norm. A triple $a=(a_0,a_1,a_2)\in\mathcal J$ is called compatible if $\bar a_0$ is $C^2$ with finite supremum of $\bar a_0$, $D\bar a_0$ and $D^2\bar a_0$ over $\overline\Omega$, if $D\bar a_0(x)\,\nabla\varphi(x)=0$ for every $x\in\partial\Omega$, and if $a_1(x)=D\bar a_0(x)$ and $a_2(x)=D^2\bar a_0(x)$ for every $x\in\overline\Omega$. When $\Omega$ is a smooth bounded domain with defining function $\varphi$, meaning that $\Omega$ is open, bounded and connected, $\varphi$ is $C^\infty$, $\Omega=\{\varphi<0\}$ and $\nabla\varphi\ne0$ on $\{\varphi=0\}$, the set of compatible triples is defined to be a real linear subspace $\mathcal G\subset\mathcal J$, the graph space of Neumann jets. Its norm and normed-space structure are inherited from $\mathcal J$.
--
--   Auxiliary facts, nonnegativity. The supremum $\|g\|_\infty$ is nonnegative for every function $g$ with values in a normed group, and consequently $\|g\|_{C^2}\ge0$ for every scalar function $g$.
--
--   Auxiliary facts, estimates for the correction and the mixed kernel. There is $B\ge0$ such that $Q$ is norm continuous on $(0,\tau]$ and $\|Q(t)\|\le B\,t^{-1/2}$ for all $t\in(0,\tau]$. For each $\theta\in(0,1)$ and each $t\in(0,\tau]$, both $s\mapsto(t-s)^{-1+\theta/2}s^{-(1+\theta)/2}$ and $s\mapsto\dot Z(t-s)Q(s)$ are integrable on $(0,t)$. If $A$ is Hölder-finite of exponent $\theta$ and $\|f\|\le1$, then $\|\overline{Af}\|_\theta\le\|A\|_\theta$. For the Hölder exponent $\theta=1/2$ there is $M\ge0$ with
--   $$\|\dot Z(r)\,Q(s)\|\le M\,r^{-3/4}s^{-3/4}\qquad\text{for all }r,s\in(0,\tau].$$
--   For every $s\in(0,\tau]$, $Z(r)Q(s)\to Q(s)$ in operator norm as $r\to0^+$, so the initial trace holds in operator norm and not merely strongly after composition with a fixed correction operator. There is $B'\ge0$ such that for every $t\in(0,\tau]$ the map $s\mapsto\dot Z(t-s)Q(s)$ is integrable on $(0,t)$ and $\int_0^t\|\dot Z(t-s)Q(s)\|\,ds\le B'\,t^{-1/2}$. The mixed convolution $\dot Z*Q$ is norm continuous on $(0,\tau]$. The function $v\mapsto v^{-1/2}$ is integrable on $(0,t)$ for every $t>0$.
--
--   Auxiliary facts, the triangle and Fubini's theorem. The triangle $\Delta_t$ is open in $\mathbb R^2$. For $F$ on $\mathbb R^2$ with values in a vector space, the section $s\mapsto(\mathbf 1_{\Delta_t}F)(v,s)$ equals the indicator of $(0,v)$ times $F(v,\cdot)$ when $0<v<t$ and vanishes when $v\notin(0,t)$, and the section $v\mapsto(\mathbf 1_{\Delta_t}F)(v,s)$ equals the indicator of $(s,t)$ times $F(\cdot,s)$ when $0<s<t$ and vanishes when $s\notin(0,t)$. Taking norms commutes with these zero extensions. If $F$ is continuous on $\Delta_t$ with values in a normed group, then $\mathbf 1_{\Delta_t}F$ is almost everywhere strongly measurable for the product Lebesgue measure. The following two statements are conditional. First, let $V$ be a real Banach space, $F$ continuous on $\Delta_t$ with values in $V$, $g$ integrable on $(0,t)$, and suppose that for every $v\in(0,t)$ the function $s\mapsto F(v,s)$ is integrable on $(0,v)$ with $\int_0^v\|F(v,s)\|\,ds\le g(v)$. Then $\mathbf 1_{\Delta_t}F$ is Bochner integrable on $\mathbb R^2$. Second, let $\mathbf 1_{\Delta_t}F$ be integrable and let $H$ be a function with values in $V$ such that for every $s\in(0,t)$ for which $v\mapsto F(v,s)$ is integrable on $(s,t)$, one has $\int_s^tF(v,s)\,dv=H(s)$. Then
--   $$\int_0^t\Big(\int_0^vF(v,s)\,ds\Big)dv=\int_0^tH(s)\,ds.$$
--   The mixed kernel $k$ is continuous on $\Delta_t$ and $\mathbf 1_{\Delta_t}k$ is Bochner integrable on $\mathbb R^2$ for every $t\in(0,\tau]$.
--
--   Auxiliary facts, calculus lemmas. The map $v\mapsto v-s$ sends the right-neighbourhood filter of $s$ to that of $0$. If $Z$ is a family of operators on a normed space, $A$ a fixed operator, and $Z$ has derivative $B$ at $v-s$, then $u\mapsto Z(u-s)A$ has derivative $BA$ at $v$. For a real Banach space $X$, families $Z,\dot Z$ in $\mathcal L(X)$ with $Z$ differentiable with derivative $\dot Z(r)$ at every $r>0$, an operator $A$ with $Z(r)A\to A$ in operator norm as $r\to0^+$, and $s<t$ such that $v\mapsto\dot Z(v-s)A$ is integrable on $(s,t)$, one has
--   $$\int_s^t\dot Z(v-s)A\,dv=Z(t-s)A-A.$$
--   If $P,Q,C$ are integrable on $(0,t)$ with values in a Banach space, $t\ge0$, and $\int_0^tC=\int_0^t(P-Q)$, then $\int_0^tP=\int_0^t(Q+C)$.
--
--   Auxiliary facts, the identity and the derivative. For $t\in(0,\tau]$ and $s\in(0,t)$ such that $v\mapsto k(v,s)$ is integrable on $(s,t)$, one has $\int_s^tk(v,s)\,dv=Z(t-s)Q(s)-Q(s)$. For $t\in(0,\tau]$,
--   $$\int_0^t(\dot Z*Q)(v)\,dv=\int_0^t\big(Z(t-s)Q(s)-Q(s)\big)\,ds,$$
--   and the functions $s\mapsto Z(t-s)Q(s)$, $Q$ and $\dot Z*Q$ are all integrable on $(0,t)$. Consequently, for $t\in(0,\tau]$,
--   $$(Z*Q)(t)=\int_0^t\big(Q(v)+(\dot Z*Q)(v)\big)\,dv.$$
--   Finally, for every $t\in(0,\tau]$ the function $Z*Q$ has, within $[0,\tau]$ and in operator norm, the derivative
--   $$\frac{d}{dt}(Z*Q)(t)=Q(t)+(\dot Z*Q)(t).$$
--
--   Auxiliary facts, jets. The zero extension is additive and commutes with real scalar multiplication on $K$, and sends $0$ to $0$. Under the smooth bounded domain hypothesis, for $u,v\in K$ with $C^2$ regular zero extensions, the first and second derivatives within $\overline\Omega$ of $\overline{u+v}$ equal the sums of those of $\bar u$ and $\bar v$ on $\overline\Omega$, and those of $\overline{a u}$ equal $a$ times those of $\bar u$ for real $a$. As a consequence, the zero triple is compatible and the sum of two compatible triples and every real multiple of a compatible triple are compatible, which is what makes the set of compatible triples a linear subspace. The remaining statements register, for the product and for the subspace, the normed additive group, seminormed group, normed space, Hausdorff, continuous addition, continuous scalar multiplication, homogeneous norm and continuous extended-norm structures that the product norm and the inherited norm already provide.
--
--   This bundle supplies the corrected short-time heat operator $H(t)=Z(t)+(Z*Q)(t)$ with its explicit derivative expression $\dot Z+Q+\dot Z*Q$, and proves that the convolution term $Z*Q$ of the approximate operator with the Volterra correction is differentiable in operator norm on $(0,\tau]$ with derivative $Q+\dot Z*Q$, which are the two correction terms of the derivative expression. It also fixes the linear space of compatible Neumann jet triples on a smooth bounded domain, closed under addition and scaling, in which values together with first and second derivatives of Neumann-compatible $C^2$ functions are recorded.
-- source:
--   Chemotaxis/HigherDim/Existence/HeatOperatorGraph.lean, lines 20-1035, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_53.hex_77.Def_Chemotaxis_HigherDim_Existence_ParametrixCorrection
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- The corrected local heat operator, with its initial value assigned explicitly. -/
def correctedHeat (D : ParametrixData Ω φ) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  if t = 0 then ContinuousLinearMap.id ℝ (KFun Ω)
  else D.Z t + opConvolution D.Z (volterraQ D.R) t
/-- The explicit positive-time derivative of the corrected operator. -/
def correctedHeatDerivative (D : ParametrixData Ω φ) (t : ℝ) :
    KFun Ω →L[ℝ] KFun Ω :=
  D.Zd t + volterraQ D.R t + opConvolution D.Zd (volterraQ D.R) t
/-- The inserted zero makes each concrete supremum nonnegative. -/
lemma ho_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (g : E n → Y) :
    0 ≤ supNorm Ω g := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
/-- The concrete second-order norm is always nonnegative. -/
lemma ho_c2_nonneg (g : Scalar n) : 0 ≤ c2Norm Ω g :=
  add_nonneg (add_nonneg (ho_sup_nonneg g) (ho_sup_nonneg (dWithin Ω g)))
    (ho_sup_nonneg (d2Within Ω g))
/-- The correction series is continuous in operator norm and has a
nonnegative inverse-square-root majorant on its construction interval. -/
lemma ho_Q_data (D : ParametrixData Ω φ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ContinuousOn (volterraQ D.R) (Ioc 0 (correctionTime D.T D.CR)) ∧
      ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
        ‖volterraQ D.R t‖ ≤ B * t ^ (-(1 / 2 : ℝ)) := by
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, hsmall⟩ :=
    correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  let B := D.CR / (1 - D.CR * Real.pi * Real.sqrt τ)
  have hB : 0 ≤ B := div_nonneg D.bounds.CR_nonneg (sub_pos.mpr hsmall).le
  obtain ⟨hc, hb⟩ := volterraQ_spec hτ D.bounds.CR_nonneg
    (D.bounds.R_continuous.mono (fun _ ht => ht.1))
    (fun t ht => D.bounds.R_bound t ⟨ht.1, ht.2.trans hτT⟩) hsmall
  exact ⟨B, hB, hc, fun t ht => (hb t ht).1⟩
/-- P13: the second derivatives in the correction are controlled by an
integrable beta majorant. -/
theorem correction_second_derivative_integrable
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      IntegrableOn
        (fun s : ℝ => (t - s) ^ (-1 + θ / 2) *
          s ^ (-(1 + θ) / 2)) (Ioo 0 t) ∧
      IntegrableOn
        (fun s => (D.Zd (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) := by
  intro t ht
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have he₁ : -(1 - θ / 2) = -1 + θ / 2 := by ring
  have he₂ : -((1 + θ) / 2) = -(1 + θ) / 2 := by ring
  have hi : IntegrableOn
      (fun s : ℝ => (t - s) ^ (-1 + θ / 2) * s ^ (-(1 + θ) / 2))
      (Ioo 0 t) volume := by
    have h := singularBeta_scaling (p := 1 - θ / 2) (q := (1 + θ) / 2)
      (by linarith) (by linarith) (by linarith) (by linarith) ht.1
    simpa only [he₁, he₂] using h.1
  refine ⟨hi, ?_⟩
  obtain ⟨B, hB, hQ, _⟩ := ho_Q_data D
  obtain ⟨C, hC, hZ⟩ := D.bounds.Z_holder θ hθ0 hθ1
  obtain ⟨K, hK, hQθ⟩ := volterraQ_holder D hθ0 hθ1
  have hsτ (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioc 0 τ :=
    ⟨hs.1, hs.2.le.trans ht.2⟩
  have hrT (s : ℝ) (hs : s ∈ Ioo 0 t) : t - s ∈ Ioc 0 D.T :=
    ⟨sub_pos.mpr hs.2, by
      exact (sub_le_self t hs.1.le).trans (ht.2.trans hτT)⟩
  have hc : ContinuousOn (fun s => (D.Zd (t - s)).comp (volterraQ D.R s))
      (Ioo 0 t) := by
    have hdc : ContinuousOn (fun s : ℝ => D.Zd (t - s)) (Ioo 0 t) :=
      D.bounds.Zd_continuous.comp'
        (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hrT s hs).1)
    exact hdc.clm_comp (hQ.mono hsτ)
  have hmajor (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖(D.Zd (t - s)).comp (volterraQ D.R s)‖ ≤
        (C * K) * ((t - s) ^ (-1 + θ / 2) * s ^ (-(1 + θ) / 2)) := by
    let Q := volterraQ D.R s
    obtain ⟨hfin, hQb⟩ := hQθ s (hsτ s hs)
    have hb : BddAbove (insert 0 (holderOperatorValues Ω θ Q)) := by
      obtain ⟨b, hb⟩ := hfin.2
      refine ⟨max 0 b, ?_⟩
      intro v hv
      rcases Set.mem_insert_iff.mp hv with hzero | hv'
      · rw [hzero]
        exact le_max_left _ _
      · exact (hb hv').trans (le_max_right _ _)
    have hcoef : 0 ≤ C * (t - s) ^ (-1 + θ / 2) :=
      mul_nonneg hC (Real.rpow_nonneg (hrT s hs).1.le _)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
    · exact mul_nonneg (mul_nonneg hC hK)
        (mul_nonneg (Real.rpow_nonneg (hrT s hs).1.le _)
          (Real.rpow_nonneg hs.1.le _))
    · intro f hf
      have hunit : holderNorm Ω θ (ambient Ω (Q f)) ≤ holderOperatorNorm Ω θ Q :=
        le_csSup hb (Set.mem_insert_of_mem _ ⟨f, hf.le, rfl⟩)
      have hz := hZ (t - s) (hrT s hs) (Q f) (hfin.1 f)
      change ‖D.Zd (t - s) (Q f)‖ ≤ _
      calc
        _ ≤ c2Norm Ω (ambient Ω (D.Z (t - s) (Q f))) +
            ‖D.Zd (t - s) (Q f)‖ :=
          le_add_of_nonneg_left (ho_c2_nonneg _)
        _ ≤ C * (t - s) ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω (Q f)) := hz
        _ ≤ C * (t - s) ^ (-1 + θ / 2) * (K * s ^ (-(1 + θ) / 2)) :=
          mul_le_mul_of_nonneg_left (hunit.trans hQb) hcoef
        _ = _ := by ring
  let : SecondCountableTopologyEither ℝ (KFun Ω →L[ℝ] KFun Ω) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  have hm : AEStronglyMeasurable (fun s => (D.Zd (t - s)).comp (volterraQ D.R s))
      (volume.restrict (Ioo 0 t)) :=
    hc.aestronglyMeasurable measurableSet_Ioo
  exact (hi.const_mul (C * K)).mono' hm
    (ae_restrict_of_forall_mem measurableSet_Ioo hmajor)
/-- The Hölder operator norm controls the image of every unit vector. -/
lemma ho_holder_unit {θ : ℝ} {Q : KFun Ω →L[ℝ] KFun Ω}
    (hQ : HolderOperatorFinite Ω θ Q) {f : KFun Ω} (hf : ‖f‖ ≤ 1) :
    holderNorm Ω θ (ambient Ω (Q f)) ≤ holderOperatorNorm Ω θ Q := by
  obtain ⟨B, hB⟩ := hQ.2
  apply le_csSup (s := insert 0 (holderOperatorValues Ω θ Q))
  · refine ⟨max 0 B, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [h]
      exact le_max_left _ _
    · exact (hB h).trans (le_max_right _ _)
  · exact Set.mem_insert_of_mem _ ⟨f, hf, rfl⟩
/-- Two independently positive time arguments have an integrable mixed majorant.
The fixed Hölder exponent one half gives the two powers three quarters. -/
 lemma ho_mixed_bound (D : ParametrixData Ω φ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ r ∈ Ioc 0 (correctionTime D.T D.CR),
      ∀ s ∈ Ioc 0 (correctionTime D.T D.CR),
        ‖(D.Zd r).comp (volterraQ D.R s)‖ ≤
          M * (r ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
  obtain ⟨_, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  obtain ⟨C, hC, hZ⟩ := D.bounds.Z_holder (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hQ⟩ := volterraQ_holder D (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C * K, mul_nonneg hC hK, ?_⟩
  intro r hr s hs
  obtain ⟨hfinit, hQb⟩ := hQ s hs
  have he₁ : -1 + (1 / 2 : ℝ) / 2 = -(3 / 4 : ℝ) := by norm_num
  have he₂ : -(1 + (1 / 2 : ℝ)) / 2 = -(3 / 4 : ℝ) := by norm_num
  rw [he₂] at hQb
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · exact mul_nonneg (mul_nonneg hC hK)
      (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hs.1.le _))
  · intro f hf
    have hz := hZ r ⟨hr.1, hr.2.trans hτT⟩
      (volterraQ D.R s f) (hfinit.1 f)
    rw [he₁] at hz
    change ‖D.Zd r (volterraQ D.R s f)‖ ≤ _
    calc
      _ ≤ c2Norm Ω (ambient Ω (D.Z r (volterraQ D.R s f))) +
          ‖D.Zd r (volterraQ D.R s f)‖ :=
        le_add_of_nonneg_left (ho_c2_nonneg _)
      _ ≤ C * r ^ (-(3 / 4 : ℝ)) *
          holderNorm Ω (1 / 2) (ambient Ω (volterraQ D.R s f)) := hz
      _ ≤ C * r ^ (-(3 / 4 : ℝ)) * (K * s ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          ((ho_holder_unit hfinit hf.le).trans hQb)
          (mul_nonneg hC (Real.rpow_nonneg hr.1.le _))
      _ = _ := by ring
/-- After composition with a fixed correction operator, the initial trace
is convergence in operator norm, not just strong convergence. -/
 lemma ho_composed_initial (D : ParametrixData Ω φ) {s : ℝ}
    (hs : s ∈ Ioc 0 (correctionTime D.T D.CR)) :
    Tendsto (fun r => (D.Z r).comp (volterraQ D.R s))
      (𝓝[>] 0) (𝓝 (volterraQ D.R s)) := by
  obtain ⟨C, hC, hZ⟩ :=
    D.bounds.Z_holder_initial (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hQ⟩ := volterraQ_holder D (θ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hfin, hQb⟩ := hQ s hs
  let B := K * s ^ (-(1 + (1 / 2 : ℝ)) / 2)
  have hB : 0 ≤ B := mul_nonneg hK (Real.rpow_nonneg hs.1.le _)
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 D.T) :
      ‖(D.Z r).comp (volterraQ D.R s) - volterraQ D.R s‖ ≤
        C * r ^ (1 / 4 : ℝ) * B := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
    · exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hr.1.le _)) hB
    · intro f hf
      change ‖D.Z r (volterraQ D.R s f) - volterraQ D.R s f‖ ≤ _
      have hz := hZ r hr (volterraQ D.R s f) (hfin.1 f)
      have he : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
      rw [he] at hz
      exact hz.trans (mul_le_mul_of_nonneg_left
        ((ho_holder_unit hfin hf.le).trans hQb)
        (mul_nonneg hC (Real.rpow_nonneg hr.1.le _)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0),
      nhdsWithin_le_nhds (Iio_mem_nhds D.bounds.time_pos)] with r hr hrT
    exact hbound r ⟨hr, hrT.le⟩
  · have hc : Continuous (fun r : ℝ => C * r ^ (1 / 4 : ℝ) * B) :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).mul
        continuous_const
    have hlim := (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero, zero_mul]
      using hlim
/-- The norm of the mixed convolution integrand has an integrable outer
inverse-square-root bound, including for arbitrarily small positive times. -/
 lemma ho_mixed_integral_bound (D : ParametrixData Ω φ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
        IntegrableOn (fun s => (D.Zd (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) ∧
        (∫ s in Ioo 0 t, ‖(D.Zd (t - s)).comp (volterraQ D.R s)‖) ≤
          B * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨M, hM, hm⟩ := ho_mixed_bound D
  let b := singularBeta (3 / 4) (3 / 4)
  have hb : 0 ≤ b := by
    unfold b singularBeta
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun s hs => mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (Real.rpow_nonneg hs.1.le _)))
  refine ⟨M * b, mul_nonneg hM hb, ?_⟩
  intro t ht
  have hi := (correction_second_derivative_integrable D (θ := 1 / 2)
    (by norm_num) (by norm_num) t ht).2
  refine ⟨hi, ?_⟩
  have hβ := singularBeta_scaling (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht.1
  have hpow : 1 - (3 / 4 : ℝ) - 3 / 4 = -(1 / 2 : ℝ) := by norm_num
  calc
    _ ≤ ∫ s in Ioo 0 t, M * ((t - s) ^ (-(3 / 4 : ℝ)) *
        s ^ (-(3 / 4 : ℝ))) := by
      apply integral_mono_ae hi.norm (hβ.1.const_mul M)
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
      exact hm (t - s) ⟨sub_pos.mpr hs.2,
        (sub_le_self t hs.1.le).trans ht.2⟩ s ⟨hs.1, hs.2.le.trans ht.2⟩
    _ = _ := by rw [integral_const_mul, hβ.2, hpow]; dsimp only [b]; ring
/-- Rescaling to the fixed unit interval allows dominated convergence for the
mixed convolution, even though neither factor has a sufficient separate norm bound. -/
lemma ho_mixed_continuous (D : ParametrixData Ω φ) :
    ContinuousOn (opConvolution D.Zd (volterraQ D.R))
      (Ioc 0 (correctionTime D.T D.CR)) := by
  let τ := correctionTime D.T D.CR
  obtain ⟨M, hM, hm⟩ := ho_mixed_bound D
  obtain ⟨_, _, hQc, _⟩ := ho_Q_data D
  let F (t s : ℝ) := t ^ (3 / 2 : ℝ) •
    (D.Zd (t - t * s)).comp (volterraQ D.R (t * s))
  have hmem (t : ℝ) (ht : t ∈ Ioc 0 τ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      t - t * s ∈ Ioc 0 τ ∧ t * s ∈ Ioc 0 τ := by
    have hts : 0 < t * s := mul_pos ht.1 hs.1
    have hts' : t * s < t := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 ht.1
    exact ⟨⟨sub_pos.mpr hts', (sub_le_self t hts.le).trans ht.2⟩,
      ⟨hts, hts'.le.trans ht.2⟩⟩
  have hc (t : ℝ) (ht : t ∈ Ioc 0 τ) : ContinuousOn (F t) (Ioo 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => D.Zd (t - t * s)) (Ioo 0 1) :=
      D.bounds.Zd_continuous.comp' (by fun_prop) (fun s hs => (hmem t ht s hs).1.1)
    have h2 : ContinuousOn (fun s : ℝ => volterraQ D.R (t * s)) (Ioo 0 1) :=
      hQc.comp' (by fun_prop) (fun s hs => (hmem t ht s hs).2)
    exact (h1.clm_comp h2).const_smul (M := ℝ) _
  have htc (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ContinuousOn (fun t => F t s) (Ioc 0 τ) := by
    have h1 : ContinuousOn (fun t : ℝ => D.Zd (t - t * s)) (Ioc 0 τ) :=
      D.bounds.Zd_continuous.comp' (by fun_prop) (fun t ht => (hmem t ht s hs).1.1)
    have h2 : ContinuousOn (fun t : ℝ => volterraQ D.R (t * s)) (Ioc 0 τ) :=
      hQc.comp' (by fun_prop) (fun t ht => (hmem t ht s hs).2)
    exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).continuousOn.smul
      (h1.clm_comp h2)
  have hdom (t : ℝ) (ht : t ∈ Ioc 0 τ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ‖F t s‖ ≤ M * ((1 - s) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ))) := by
    have h := hmem t ht s hs
    have he : t - t * s = t * (1 - s) := by ring
    have he' : t ^ (3 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) *
        t ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]
      have hp : (3 / 2 : ℝ) + -(3 / 4 : ℝ) + -(3 / 4 : ℝ) = 0 := by norm_num
      rw [hp, Real.rpow_zero]
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc
      _ ≤ t ^ (3 / 2 : ℝ) * (M * ((t - t * s) ^ (-(3 / 4 : ℝ)) *
          (t * s) ^ (-(3 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hm _ h.1 _ h.2) (Real.rpow_nonneg ht.1.le _)
      _ = _ := by
        rw [he, Real.mul_rpow ht.1.le (sub_nonneg.mpr hs.2.le),
          Real.mul_rpow ht.1.le hs.1.le]
        calc
          _ = (t ^ (3 / 2 : ℝ) * t ^ (-(3 / 4 : ℝ)) *
              t ^ (-(3 / 4 : ℝ))) *
                (M * ((1 - s) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ)))) := by ring
          _ = _ := by rw [he', one_mul]
  have hi := (singularBeta_scaling (p := 3 / 4) (q := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one).1.const_mul M
  let : SecondCountableTopologyEither ℝ (KFun Ω →L[ℝ] KFun Ω) :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  have hcont : ContinuousOn (fun t => ∫ s in Ioo (0 : ℝ) 1, F t s) (Ioc 0 τ) :=
    continuousOn_of_dominated
      (fun t ht => (hc t ht).aestronglyMeasurable measurableSet_Ioo)
      (fun t ht => ae_restrict_of_forall_mem measurableSet_Ioo (hdom t ht))
      hi (ae_restrict_of_forall_mem measurableSet_Ioo htc)
  have hp : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 τ) :=
    continuous_id.continuousOn.rpow_const (fun _ ht => Or.inl ht.1.ne')
  apply (hp.smul hcont).congr
  intro t ht
  let g : ℝ → KFun Ω →L[ℝ] KFun Ω :=
    fun s => (D.Zd (t - s)).comp (volterraQ D.R s)
  have he : opConvolution D.Zd (volterraQ D.R) t =
      t • (∫ s in Ioo (0 : ℝ) 1, g (t * s)) := by
    change (∫ s in Ioo 0 t, g s) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g t).symm
  change opConvolution D.Zd (volterraQ D.R) t =
    t ^ (-(1 / 2 : ℝ)) • (∫ s in Ioo (0 : ℝ) 1, t ^ (3 / 2 : ℝ) • g (t * s))
  rw [he, integral_smul, smul_smul, ← Real.rpow_add ht.1]
  have hpow : -(1 / 2 : ℝ) + 3 / 2 = 1 := by norm_num
  rw [hpow, Real.rpow_one]
/-- The open time triangle for the moving-endpoint convolution. -/
 def ho_timeTriangle (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 t ∧ p.2 ∈ Ioo 0 p.1}
/-- The time triangle is open in the product topology. -/
 lemma ho_timeTriangle_isOpen (t : ℝ) : IsOpen (ho_timeTriangle t) := by
  change IsOpen ({p : ℝ × ℝ | p.1 ∈ Ioo 0 t} ∩
    ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1}))
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_fst))
/-- Extension of an integrand by zero outside the open time triangle. -/
 def ho_triangleIntegrand {V : Type*} [Zero V]
    (t : ℝ) (F : ℝ × ℝ → V) : ℝ × ℝ → V :=
  (ho_timeTriangle t).indicator F
/-- A section at a time inside the outer interval is an initial-interval indicator. -/
 lemma ho_triangle_row {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t v : ℝ} (hv : v ∈ Ioo 0 t) :
    (fun s => ho_triangleIntegrand t F (v, s)) =
      (Ioo 0 v).indicator (fun s => F (v, s)) := by
  funext s
  have he : (v, s) ∈ ho_timeTriangle t ↔ s ∈ Ioo 0 v :=
    ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  change (ho_timeTriangle t).indicator F (v, s) = _
  by_cases hs : s ∈ Ioo 0 v
  · rw [indicator_of_mem (he.mpr hs), indicator_of_mem hs]
  · rw [indicator_of_notMem (fun h => hs (he.mp h)), indicator_of_notMem hs]
/-- A section at a time outside the outer interval vanishes. -/
 lemma ho_triangle_row_zero {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t v : ℝ} (hv : v ∉ Ioo 0 t) :
    (fun s => ho_triangleIntegrand t F (v, s)) = fun _ => 0 := by
  funext s
  exact indicator_of_notMem
    (fun h : (v, s) ∈ ho_timeTriangle t => hv h.1) F
/-- At a source time inside the interval, the other section is supported
between the source time and the outer endpoint. -/
 lemma ho_triangle_column {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t s : ℝ} (hs : s ∈ Ioo 0 t) :
    (fun v => ho_triangleIntegrand t F (v, s)) =
      (Ioo s t).indicator (fun v => F (v, s)) := by
  funext v
  have he : (v, s) ∈ ho_timeTriangle t ↔ v ∈ Ioo s t := by
    constructor
    · intro h
      exact ⟨h.2.2, h.1.2⟩
    · intro h
      exact ⟨⟨hs.1.trans h.1, h.2⟩, ⟨hs.1, h.1⟩⟩
  change (ho_timeTriangle t).indicator F (v, s) = _
  by_cases hv : v ∈ Ioo s t
  · rw [indicator_of_mem (he.mpr hv), indicator_of_mem hv]
  · rw [indicator_of_notMem (fun h => hv (he.mp h)), indicator_of_notMem hv]
/-- No source time outside the outer interval contributes to the triangle. -/
 lemma ho_triangle_column_zero {V : Type*} [Zero V]
    (F : ℝ × ℝ → V) {t s : ℝ} (hs : s ∉ Ioo 0 t) :
    (fun v => ho_triangleIntegrand t F (v, s)) = fun _ => 0 := by
  funext v
  exact indicator_of_notMem
    (fun h : (v, s) ∈ ho_timeTriangle t => hs ⟨h.2.1, h.2.2.trans h.1.2⟩) F
/-- Taking the norm of a section commutes with its zero extension. -/
 lemma ho_triangle_row_norm {V : Type*} [NormedAddCommGroup V]
    (F : ℝ × ℝ → V) {t v : ℝ} (hv : v ∈ Ioo 0 t) :
    (fun s => ‖ho_triangleIntegrand t F (v, s)‖) =
      (Ioo 0 v).indicator (fun s => ‖F (v, s)‖) := by
  funext s
  have hh := congrFun (ho_triangle_row F hv) s
  rw [hh]
  by_cases hs : s ∈ Ioo 0 v
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero]
/-- A continuous integrand on the open triangle has a strongly measurable
zero extension, even when its target is not second countable. -/
 lemma ho_triangle_aestronglyMeasurable {V : Type*} [NormedAddCommGroup V]
    {t : ℝ} (F : ℝ × ℝ → V) (hF : ContinuousOn F (ho_timeTriangle t)) :
    AEStronglyMeasurable (ho_triangleIntegrand t F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let : SecondCountableTopologyEither (ℝ × ℝ) V :=
    ⟨Or.inl (inferInstance : SecondCountableTopology (ℝ × ℝ))⟩
  have hU : MeasurableSet (ho_timeTriangle t) := (ho_timeTriangle_isOpen t).measurableSet
  change AEStronglyMeasurable ((ho_timeTriangle t).indicator F)
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  exact (aestronglyMeasurable_indicator_iff hU).2 (hF.aestronglyMeasurable hU)
/-- Row integrability and an integrable bound on the row norm integrals
give Bochner integrability on the entire time triangle. -/
 lemma ho_triangle_integrable {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {t : ℝ} (F : ℝ × ℝ → V) (g : ℝ → ℝ)
    (hF : ContinuousOn F (ho_timeTriangle t))
    (hg : IntegrableOn g (Ioo 0 t))
    (hrows : ∀ v ∈ Ioo 0 t,
      IntegrableOn (fun s => F (v, s)) (Ioo 0 v) ∧
      (∫ s in Ioo 0 v, ‖F (v, s)‖) ≤ g v) :
    Integrable (ho_triangleIntegrand t F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  classical
  let μ : Measure ℝ := volume
  let J : ℝ × ℝ → V := ho_triangleIntegrand t F
  have hJm : AEStronglyMeasurable J (μ.prod μ) :=
    ho_triangle_aestronglyMeasurable F hF
  have hdomi : Integrable ((Ioo 0 t).indicator g) μ :=
    (integrable_indicator_iff measurableSet_Ioo).2 hg
  change Integrable J (μ.prod μ)
  apply (integrable_prod_iff hJm).2
  refine ⟨Eventually.of_forall ?_, ?_⟩
  · intro v
    change Integrable (fun s => ho_triangleIntegrand t F (v, s)) μ
    by_cases hv : v ∈ Ioo 0 t
    · rw [ho_triangle_row F hv]
      exact (integrable_indicator_iff measurableSet_Ioo).2 (hrows v hv).1
    · rw [ho_triangle_row_zero F hv]
      exact integrable_zero _ _ _
  · apply hdomi.mono' hJm.norm.integral_prod_right'
    apply Eventually.of_forall
    intro v
    change ‖(∫ s, ‖ho_triangleIntegrand t F (v, s)‖ ∂μ)‖ ≤
      (Ioo 0 t).indicator g v
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    by_cases hv : v ∈ Ioo 0 t
    · rw [indicator_of_mem hv, ho_triangle_row_norm F hv,
        integral_indicator measurableSet_Ioo]
      exact (hrows v hv).2
    · rw [indicator_of_notMem hv]
      have he : (fun s => ‖ho_triangleIntegrand t F (v, s)‖) =
          fun _ => (0 : ℝ) := by
        funext s
        rw [congrFun (ho_triangle_row_zero F hv) s, norm_zero]
      rw [he, integral_zero]
/-- Fubini on a Bochner-integrable time triangle, with the column integral
specified whenever that column is integrable. No pointwise integrability
of all columns is required. -/
 lemma ho_triangle_fubini {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {t : ℝ} (F : ℝ × ℝ → V) (H : ℝ → V)
    (hJi : Integrable (ho_triangleIntegrand t F)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hcolumn : ∀ s ∈ Ioo 0 t,
      IntegrableOn (fun v => F (v, s)) (Ioo s t) →
      ((∫ v in Ioo s t, F (v, s)) : V) = H s) :
    ((∫ v in Ioo 0 t, (∫ s in Ioo 0 v, F (v, s) : V)) : V) =
      ∫ s in Ioo 0 t, H s := by
  classical
  let μ : Measure ℝ := volume
  let J : ℝ × ℝ → V := ho_triangleIntegrand t F
  have hJ : Integrable J (μ.prod μ) := hJi
  have houter : (fun v => ((∫ s, J (v, s) ∂μ : V))) =
      (Ioo 0 t).indicator (fun v => ((∫ s in Ioo 0 v, F (v, s) : V))) := by
    funext v
    change (∫ s, ho_triangleIntegrand t F (v, s) ∂μ) = _
    by_cases hv : v ∈ Ioo 0 t
    · rw [ho_triangle_row F hv, integral_indicator measurableSet_Ioo, indicator_of_mem hv]
    · rw [ho_triangle_row_zero F hv, integral_zero, indicator_of_notMem hv]
  have hinner : (fun s => ((∫ v, J (v, s) ∂μ : V))) =ᵐ[μ]
      (Ioo 0 t).indicator H := by
    filter_upwards [hJ.prod_left_ae] with s hsi
    change Integrable (fun v => ho_triangleIntegrand t F (v, s)) μ at hsi
    change (∫ v, ho_triangleIntegrand t F (v, s) ∂μ) = _
    by_cases hs : s ∈ Ioo 0 t
    · rw [ho_triangle_column F hs] at hsi
      have hi : IntegrableOn (fun v => F (v, s)) (Ioo s t) :=
        (integrable_indicator_iff measurableSet_Ioo).1 hsi
      rw [ho_triangle_column F hs, integral_indicator measurableSet_Ioo, indicator_of_mem hs]
      exact hcolumn s hs hi
    · rw [ho_triangle_column_zero F hs, integral_zero, indicator_of_notMem hs]
  have hswap : ((∫ v, (∫ s, J (v, s) ∂μ) ∂μ) : V) =
      ∫ s, (∫ v, J (v, s) ∂μ) ∂μ :=
    (integral_prod J hJ).symm.trans (integral_prod_symm J hJ)
  rw [houter, integral_indicator measurableSet_Ioo, integral_congr_ae hinner,
    integral_indicator measurableSet_Ioo] at hswap
  exact hswap
/-- The inverse-square-root time singularity is integrable at zero. -/
 lemma ho_halfPower_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) (Ioo 0 t) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
  exact Chemotaxis.PDE.rpow_neg_intervalIntegrable (by norm_num)
/-- The mixed kernel on the two independent time coordinates. -/
 def ho_correctionKernel (D : ParametrixData Ω φ) :
    ℝ × ℝ → (KFun Ω →L[ℝ] KFun Ω) :=
  fun p => (D.Zd (p.1 - p.2)).comp (volterraQ D.R p.2)
/-- Both time arguments of the mixed kernel lie in their continuity domains
on the open triangle. -/
 lemma ho_correctionKernel_continuous (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ContinuousOn (ho_correctionKernel D) (ho_timeTriangle t) := by
  obtain ⟨_, _, hQc, _⟩ := ho_Q_data D
  have h1 : ContinuousOn
      (fun p : ℝ × ℝ => (D.Zd (p.1 - p.2) : KFun Ω →L[ℝ] KFun Ω))
      (ho_timeTriangle t) :=
    D.bounds.Zd_continuous.comp' (continuous_fst.sub continuous_snd).continuousOn
      (fun p hp => sub_pos.mpr hp.2.2)
  have h2 : ContinuousOn
      (fun p : ℝ × ℝ => (volterraQ D.R p.2 : KFun Ω →L[ℝ] KFun Ω))
      (ho_timeTriangle t) :=
    hQc.comp' continuous_snd.continuousOn
      (fun p hp => ⟨hp.2.1, hp.2.2.le.trans (hp.1.2.le.trans ht.2)⟩)
  unfold ho_correctionKernel
  exact h1.clm_comp h2
/-- The mixed kernel is Bochner integrable on the time triangle by its
inverse-square-root outer majorant. -/
 lemma ho_correctionKernel_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    Integrable (ho_triangleIntegrand t (ho_correctionKernel D))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  obtain ⟨M, _, hm⟩ := ho_mixed_integral_bound D
  apply ho_triangle_integrable (V := KFun Ω →L[ℝ] KFun Ω)
    (ho_correctionKernel D) (fun v => M * v ^ (-(1 / 2 : ℝ)))
    (ho_correctionKernel_continuous D ht) ((ho_halfPower_integrable ht.1).const_mul M)
  intro v hv
  exact hm v ⟨hv.1, hv.2.le.trans ht.2⟩
/-- Subtracting the left endpoint takes the right-hand filter to the
right-hand filter at zero. -/
 lemma ho_sub_tendsto_right (s : ℝ) :
    Tendsto (fun v : ℝ => v - s) (𝓝[>] s) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun v : ℝ => v - s) s :=
      continuous_id.continuousAt.sub continuousAt_const
    have hlim : Tendsto (fun v : ℝ => v - s) (𝓝[>] s) (𝓝 (s - s)) :=
      hc.continuousWithinAt
    simpa only [sub_self] using hlim
  · filter_upwards [self_mem_nhdsWithin] with v hv
    change s < v at hv
    change 0 < v - s
    exact sub_pos.mpr hv
/-- The derivative of an operator family translated in time and composed
on the right with a time-independent operator. -/
 lemma ho_comp_time_hasDerivAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Z : ℝ → (X →L[ℝ] X)) (A B : X →L[ℝ] X) {s v : ℝ}
    (hZ : HasDerivAt Z B (v - s)) :
    HasDerivAt (fun u : ℝ => ((Z (u - s)).comp A : X →L[ℝ] X))
      (B.comp A) v := by
  let L : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ X X X).flip A
  have ha : HasDerivAt (fun u : ℝ => u - s) 1 v :=
    (hasDerivAt_id' v).sub_const s
  have hb := hZ.scomp v ha
  have hc : HasDerivAt (fun u : ℝ => (Z (u - s) : X →L[ℝ] X)) B v := by
    simpa only [Function.comp_def, one_smul] using hb
  exact L.hasFDerivAt.comp_hasDerivAt v hc
/-- The fundamental theorem on an open time interval, using the composed
initial trace at its left endpoint and positive-time differentiability
at its right endpoint. -/
 lemma ho_comp_integral_eq_sub {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Z Zd : ℝ → (X →L[ℝ] X)) (A : X →L[ℝ] X) {s t : ℝ}
    (hst : s < t)
    (hZ : ∀ r : ℝ, 0 < r → HasDerivAt Z (Zd r) r)
    (hinit : Tendsto (fun r => (Z r).comp A) (𝓝[>] 0) (𝓝 A))
    (hi : IntegrableOn (fun v => (Zd (v - s)).comp A) (Ioo s t)) :
    ((∫ v in Ioo s t, (Zd (v - s)).comp A) : X →L[ℝ] X) =
      (Z (t - s)).comp A - A := by
  have hii : IntervalIntegrable
      (fun v : ℝ => ((Zd (v - s)).comp A : X →L[ℝ] X)) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).2 hi
  have hd (v : ℝ) (hv : v ∈ Ioo s t) :
      HasDerivAt (fun u : ℝ => ((Z (u - s)).comp A : X →L[ℝ] X))
        ((Zd (v - s)).comp A) v :=
    ho_comp_time_hasDerivAt Z A (Zd (v - s)) (hZ (v - s) (sub_pos.mpr hv.1))
  have hleft : Tendsto (fun v : ℝ => ((Z (v - s)).comp A : X →L[ℝ] X))
      (𝓝[>] s) (𝓝 A) :=
    hinit.comp (ho_sub_tendsto_right s)
  have hright : Tendsto (fun v : ℝ => ((Z (v - s)).comp A : X →L[ℝ] X))
      (𝓝[<] t) (𝓝 ((Z (t - s)).comp A)) :=
    (ho_comp_time_hasDerivAt Z A (Zd (t - s))
      (hZ (t - s) (sub_pos.mpr hst))).continuousAt.continuousWithinAt
  have he : ((∫ v in s..t, (Zd (v - s)).comp A) : X →L[ℝ] X) =
      (Z (t - s)).comp A - A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hst hd hii hleft hright
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
  exact he
/-- Each integrable column of the mixed kernel has the endpoint difference
given by the approximate operator and its composed initial trace. -/
 lemma ho_correction_column_integral (D : ParametrixData Ω φ) {t s : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) (hs : s ∈ Ioo 0 t)
    (hi : IntegrableOn (fun v => ho_correctionKernel D (v, s)) (Ioo s t)) :
    ((∫ v in Ioo s t, ho_correctionKernel D (v, s)) : KFun Ω →L[ℝ] KFun Ω) =
      (D.Z (t - s)).comp (volterraQ D.R s) - volterraQ D.R s := by
  have hsτ : s ∈ Ioc 0 (correctionTime D.T D.CR) :=
    ⟨hs.1, hs.2.le.trans ht.2⟩
  change IntegrableOn
    (fun v : ℝ => (D.Zd (v - s)).comp (volterraQ D.R s)) (Ioo s t) at hi
  change ((∫ v in Ioo s t, (D.Zd (v - s)).comp (volterraQ D.R s)) :
    KFun Ω →L[ℝ] KFun Ω) = _
  exact ho_comp_integral_eq_sub (X := KFun Ω) D.Z D.Zd (volterraQ D.R s)
    hs.2 D.bounds.Z_hasDeriv (ho_composed_initial D hsτ) hi
/-- Swapping the triangle integral gives the integral of the column
endpoint difference. -/
 lemma ho_correction_triangle_swap (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    ((∫ v in Ioo 0 t, opConvolution D.Zd (volterraQ D.R) v) :
      KFun Ω →L[ℝ] KFun Ω) =
      ∫ s in Ioo 0 t, (D.Z (t - s)).comp (volterraQ D.R s) - volterraQ D.R s := by
  change ((∫ v in Ioo 0 t, (∫ s in Ioo 0 v, ho_correctionKernel D (v, s) :
    KFun Ω →L[ℝ] KFun Ω)) : KFun Ω →L[ℝ] KFun Ω) = _
  exact ho_triangle_fubini (V := KFun Ω →L[ℝ] KFun Ω)
    (ho_correctionKernel D)
    (fun s => (D.Z (t - s)).comp (volterraQ D.R s) - volterraQ D.R s)
    (ho_correctionKernel_integrable D ht)
    (fun s hs hi => ho_correction_column_integral D ht hs hi)
/-- The un-differentiated operator convolution has an integrable source. -/
 lemma ho_correction_Z_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (fun s => (D.Z (t - s)).comp (volterraQ D.R s)) (Ioo 0 t) := by
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, _⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  obtain ⟨B, hB, hQc, hQb⟩ := ho_Q_data D
  have hZb (u : ℝ) (hu : u ∈ Ioc 0 τ) : ‖D.Z u‖ ≤ D.CZ * u ^ (-(0 : ℝ)) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using
      D.bounds.Z_bound u ⟨hu.1, hu.2.trans hτT⟩
  exact (opConvolution_integrable_bound (p := 0) (q := 1 / 2)
    hτ D.bounds.CZ_nonneg hB (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (D.bounds.Z_continuous.mono (fun _ hu => hu.1)) hQc hZb hQb t ht).1
/-- The correction operator itself is integrable on the initial interval. -/
 lemma ho_correction_Q_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (volterraQ D.R) (Ioo 0 t) := by
  obtain ⟨B, _, hQc, hQb⟩ := ho_Q_data D
  exact ((ho_halfPower_integrable ht.1).const_mul B).mono'
    ((hQc.mono (fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩)).aestronglyMeasurable
      measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun s hs => hQb s ⟨hs.1, hs.2.le.trans ht.2⟩))
/-- The mixed convolution is integrable as a function of its outer time. -/
 lemma ho_correction_mixed_integrable (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    IntegrableOn (opConvolution D.Zd (volterraQ D.R)) (Ioo 0 t) := by
  obtain ⟨M, _, hm⟩ := ho_mixed_integral_bound D
  apply ((ho_halfPower_integrable ht.1).const_mul M).mono'
    (((ho_mixed_continuous D).mono
      (fun _ hv => ⟨hv.1, hv.2.le.trans ht.2⟩)).aestronglyMeasurable measurableSet_Ioo)
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  change ‖((∫ s in Ioo 0 v, (D.Zd (v - s)).comp (volterraQ D.R s)) :
    KFun Ω →L[ℝ] KFun Ω)‖ ≤ M * v ^ (-(1 / 2 : ℝ))
  exact (norm_integral_le_integral_norm _).trans (hm v ⟨hv.1, hv.2.le.trans ht.2⟩).2
/-- An integral of a difference can be rearranged as an interval integral
of a sum when each of the three terms is Bochner integrable. -/
 lemma ho_integral_primitive_of_sub {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P Q C : ℝ → V) {t : ℝ} (ht : 0 ≤ t)
    (hPi : IntegrableOn P (Ioo 0 t)) (hQi : IntegrableOn Q (Ioo 0 t))
    (hCi : IntegrableOn C (Ioo 0 t))
    (hswap : ((∫ v in Ioo 0 t, C v) : V) =
      ∫ s in Ioo 0 t, P s - Q s) :
    ((∫ s in Ioo 0 t, P s) : V) = ∫ v in (0 : ℝ)..t, Q v + C v := by
  rw [integral_sub hPi hQi] at hswap
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    integral_add hQi hCi]
  exact (sub_eq_iff_eq_add.mp hswap.symm).trans (add_comm _ _)
/-- The moving-endpoint primitive identity follows by applying the fundamental
theorem to each source time and swapping the resulting triangular integral. -/
 lemma ho_correction_primitive (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) :
    opConvolution D.Z (volterraQ D.R) t =
      ∫ v in (0 : ℝ)..t, volterraQ D.R v + opConvolution D.Zd (volterraQ D.R) v := by
  let P : ℝ → (KFun Ω →L[ℝ] KFun Ω) :=
    fun s => (D.Z (t - s)).comp (volterraQ D.R s)
  let Q : ℝ → (KFun Ω →L[ℝ] KFun Ω) := volterraQ D.R
  let C : ℝ → (KFun Ω →L[ℝ] KFun Ω) := opConvolution D.Zd Q
  have hPi : IntegrableOn P (Ioo 0 t) := ho_correction_Z_integrable D ht
  have hQi : IntegrableOn Q (Ioo 0 t) := ho_correction_Q_integrable D ht
  have hCi : IntegrableOn C (Ioo 0 t) := ho_correction_mixed_integrable D ht
  have hswap : ((∫ v in Ioo 0 t, C v) : KFun Ω →L[ℝ] KFun Ω) =
      ∫ s in Ioo 0 t, P s - Q s :=
    ho_correction_triangle_swap D ht
  change ((∫ s in Ioo 0 t, P s) : KFun Ω →L[ℝ] KFun Ω) =
    ∫ v in (0 : ℝ)..t, Q v + C v
  exact ho_integral_primitive_of_sub (V := KFun Ω →L[ℝ] KFun Ω)
    P Q C ht.1.le hPi hQi hCi hswap
/-- P13: the moving-endpoint derivative, proved in operator norm using the
Hölder image of the correction at the moving endpoint. -/
theorem correction_hasDerivWithinAt
    (D : ParametrixData Ω φ) :
    ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
      HasDerivWithinAt
        (opConvolution D.Z (volterraQ D.R))
        (volterraQ D.R t + opConvolution D.Zd (volterraQ D.R) t)
        (Icc 0 (correctionTime D.T D.CR)) t := by
  intro t ht
  let τ := correctionTime D.T D.CR
  let Q := volterraQ D.R
  let G : ℝ → KFun Ω →L[ℝ] KFun Ω :=
    fun u => Q u + opConvolution D.Zd Q u
  obtain ⟨B, hB, hQc, hQb⟩ := ho_Q_data D
  obtain ⟨M, hM, hm⟩ := ho_mixed_integral_bound D
  have hGc : ContinuousOn G (Ioc 0 τ) := hQc.add (ho_mixed_continuous D)
  have hGi : IntegrableOn G (Ioo 0 t) := by
    have hpow : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).1
        (Chemotaxis.PDE.rpow_neg_intervalIntegrable (by norm_num))
    apply (hpow.const_mul (B + M)).mono'
      ((hGc.mono (fun _ hv => ⟨hv.1, hv.2.le.trans ht.2⟩)).aestronglyMeasurable
        measurableSet_Ioo)
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
    have hvt : v ∈ Ioc 0 τ := ⟨hv.1, hv.2.le.trans ht.2⟩
    have hconv : ‖opConvolution D.Zd Q v‖ ≤ M * v ^ (-(1 / 2 : ℝ)) :=
      (norm_integral_le_integral_norm _).trans (hm v hvt).2
    calc
      ‖G v‖ ≤ ‖Q v‖ + ‖opConvolution D.Zd Q v‖ := norm_add_le _ _
      _ ≤ B * v ^ (-(1 / 2 : ℝ)) + M * v ^ (-(1 / 2 : ℝ)) :=
        add_le_add (hQb v hvt) hconv
      _ = _ := by ring
  have hI : IntervalIntegrable G volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2 hGi
  have hev : Ioc (0 : ℝ) τ ∈ 𝓝[Icc 0 τ] t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)]
      with u hu hu0
    exact ⟨hu0, hu.2⟩
  have hc : ContinuousWithinAt G (Icc 0 τ) t := by
    apply (hGc t ht).mono_of_mem_nhdsWithin hev
  have hmeas : StronglyMeasurableAtFilter G (𝓝[Icc 0 τ] t) :=
    ⟨Ioc 0 τ, hev, hGc.aestronglyMeasurable measurableSet_Ioc⟩
  let : Fact (t ∈ Icc 0 τ) := ⟨⟨ht.1.le, ht.2⟩⟩
  have hd : HasDerivWithinAt (fun u => ∫ v in (0 : ℝ)..u, G v) (G t) (Icc 0 τ) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hI hmeas hc
  apply hd.congr_of_eventuallyEq
  · filter_upwards [hev] with u hu
    exact ho_correction_primitive D hu
  · exact ho_correction_primitive D ht
/-- The first jet trace on the compact closure. -/
abbrev ho_First (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ)
/-- The second jet trace on the compact closure. -/
abbrev ho_Second (Ω : Set (E n)) :=
  BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] (E n →L[ℝ] ℝ))
/-- The ambient Banach space of value, first-jet and second-jet traces. -/
abbrev ho_Jets (Ω : Set (E n)) := KFun Ω × ho_First Ω × ho_Second Ω
/-- Cache the existing product normed-group instance for the three jet traces. -/
local instance (priority := 2000) ho_jets_normedGroup (Ω : Set (E n)) :
    NormedAddCommGroup (ho_Jets Ω) :=
  Prod.normedAddCommGroup
/-- Cache the canonical seminormed product structure as well. -/
local instance (priority := 2000) ho_jets_seminormedGroup (Ω : Set (E n)) :
    SeminormedAddCommGroup (ho_Jets Ω) :=
  Prod.seminormedAddCommGroup
/-- Use the existing real product normed-space instance directly. -/
local instance (priority := 2000) ho_jets_normedSpace (Ω : Set (E n)) :
    NormedSpace ℝ (ho_Jets Ω) :=
  Prod.normedSpace
/-- Resolve metric separation before specializing to the concrete jet product. -/
 lemma ho_metric_t2 {X : Type*} [MetricSpace X] : T2Space X :=
  inferInstance
/-- Resolve continuity of addition on an abstract seminormed group. -/
 lemma ho_seminormed_continuousAdd {X : Type*} [SeminormedAddCommGroup X] :
    ContinuousAdd X :=
  inferInstance
/-- Resolve continuity of scalar multiplication on an abstract real normed space. -/
 lemma ho_normed_continuousSMul {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : ContinuousSMul ℝ X :=
  inferInstance
/-- The jet product is Hausdorff for its existing metric topology. -/
local instance (priority := 2000) ho_jets_t2 (Ω : Set (E n)) :
    T2Space (ho_Jets Ω) :=
  @ho_metric_t2 (ho_Jets Ω) (ho_jets_normedGroup Ω).toMetricSpace
/-- The zero extension commutes with addition. -/
 lemma ho_ambient_add (u v : KFun Ω) :
    ambient Ω (u + v) = fun x => ambient Ω u x + ambient Ω v x := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
/-- The zero extension commutes with scalar multiplication. -/
 lemma ho_ambient_smul (a : ℝ) (u : KFun Ω) :
    ambient Ω (a • u) = fun x => a • ambient Ω u x := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
/-- The zero extension of zero is zero. -/
 lemma ho_ambient_zero : ambient Ω (0 : KFun Ω) = 0 := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
/-- Compatible jet triples satisfying the homogeneous boundary condition. -/
def ho_good (φ : Scalar n) (a : ho_Jets Ω) : Prop :=
  C2Regular Ω (ambient Ω a.1) ∧
    NeumannBC Ω φ (ambient Ω a.1) ∧
    (∀ x : ↥(closure Ω), a.2.1 x = dWithin Ω (ambient Ω a.1) x) ∧
    (∀ x : ↥(closure Ω), a.2.2 x = d2Within Ω (ambient Ω a.1) x)
/-- Compatible first jets are additive. -/
 lemma ho_first_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {u v : KFun Ω} (hu : C2Regular Ω (ambient Ω u))
    (hv : C2Regular Ω (ambient Ω v)) :
    EqOn (dWithin Ω (ambient Ω (u + v)))
      (fun x => dWithin Ω (ambient Ω u) x + dWithin Ω (ambient Ω v) x)
      (closure Ω) := by
  intro x hx
  rw [ho_ambient_add]
  have hu' : ContDiffOn ℝ 1 (ambient Ω u) (closure Ω) := hu.1.of_le (by norm_num)
  have hv' : ContDiffOn ℝ 1 (ambient Ω v) (closure Ω) := hv.1.of_le (by norm_num)
  exact fderivWithin_fun_add (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) (hv'.differentiableOn_one x hx)
/-- Compatible second jets are additive. -/
 lemma ho_second_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {u v : KFun Ω} (hu : C2Regular Ω (ambient Ω u))
    (hv : C2Regular Ω (ambient Ω v)) :
    EqOn (d2Within Ω (ambient Ω (u + v)))
      (fun x => d2Within Ω (ambient Ω u) x + d2Within Ω (ambient Ω v) x)
      (closure Ω) := by
  intro x hx
  have hu' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω u)) (closure Ω) :=
    hu.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hv' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω v)) (closure Ω) :=
    hv.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  unfold d2Within
  rw [fderivWithin_congr' (𝕜 := ℝ) (ho_first_add hΩ hu hv) hx]
  exact fderivWithin_fun_add (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) (hv'.differentiableOn_one x hx)
/-- Compatible first jets commute with scalar multiplication. -/
 lemma ho_first_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (a : ℝ) {u : KFun Ω} (hu : C2Regular Ω (ambient Ω u)) :
    EqOn (dWithin Ω (ambient Ω (a • u)))
      (fun x => a • dWithin Ω (ambient Ω u) x) (closure Ω) := by
  intro x hx
  rw [ho_ambient_smul]
  have hu' : ContDiffOn ℝ 1 (ambient Ω u) (closure Ω) := hu.1.of_le (by norm_num)
  exact fderivWithin_fun_const_smul (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) a
/-- Compatible second jets commute with scalar multiplication. -/
 lemma ho_second_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (a : ℝ) {u : KFun Ω} (hu : C2Regular Ω (ambient Ω u)) :
    EqOn (d2Within Ω (ambient Ω (a • u)))
      (fun x => a • d2Within Ω (ambient Ω u) x) (closure Ω) := by
  intro x hx
  have hu' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω u)) (closure Ω) :=
    hu.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  unfold d2Within
  rw [fderivWithin_congr' (𝕜 := ℝ) (ho_first_smul hΩ a hu) hx]
  exact fderivWithin_fun_const_smul (uniqueDiffOn_closure hΩ x hx)
    (hu'.differentiableOn_one x hx) a
/-- The zero triple has compatible jets and zero boundary derivative. -/
 lemma ho_good_zero (hΩ : IsSmoothBoundedDomain Ω φ) :
    ho_good φ (0 : ho_Jets Ω) := by
  have hr : C2Regular Ω (ambient Ω (0 : KFun Ω)) := by
    apply c2Regular_of_contDiffOn hΩ
    rw [ho_ambient_zero]
    exact contDiffOn_const
  have h1 : dWithin Ω (ambient Ω (0 : KFun Ω)) = 0 := by
    rw [ho_ambient_zero]
    change fderivWithin ℝ (0 : E n → ℝ) (closure Ω) = 0
    exact fderivWithin_zero
  have h2 : d2Within Ω (ambient Ω (0 : KFun Ω)) = 0 := by
    unfold d2Within
    rw [h1]
    change fderivWithin ℝ (0 : E n → (E n →L[ℝ] ℝ)) (closure Ω) = 0
    exact fderivWithin_zero
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (0 : KFun Ω)) x (gradient φ x) = 0
    rw [h1]
    simp
  · intro x
    change (0 : ho_First Ω) x = dWithin Ω (ambient Ω (0 : KFun Ω)) x
    (rw [h1]; rfl)
  · intro x
    change (0 : ho_Second Ω) x = d2Within Ω (ambient Ω (0 : KFun Ω)) x
    (rw [h2]; rfl)
/-- Compatible triples with zero normal derivative are closed under addition. -/
 lemma ho_good_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {a b : ho_Jets Ω} (ha : ho_good φ a) (hb : ho_good φ b) :
    ho_good φ (a + b) := by
  have h1 := ho_first_add hΩ ha.1 hb.1
  have h2 := ho_second_add hΩ ha.1 hb.1
  have hr : C2Regular Ω (ambient Ω (a.1 + b.1)) := by
    apply c2Regular_of_contDiffOn hΩ
    rw [ho_ambient_add]
    exact ha.1.1.add hb.1.1
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (a.1 + b.1)) x (gradient φ x) = 0
    rw [h1 (frontier_subset_closure hx), _root_.add_apply]
    have ha' : dWithin Ω (ambient Ω a.1) x (gradient φ x) = 0 := ha.2.1 x hx
    have hb' : dWithin Ω (ambient Ω b.1) x (gradient φ x) = 0 := hb.2.1 x hx
    rw [ha', hb', add_zero]
  · intro x
    change a.2.1 x + b.2.1 x = dWithin Ω (ambient Ω (a.1 + b.1)) x
    rw [ha.2.2.1 x, hb.2.2.1 x, h1 x.2]
  · intro x
    change a.2.2 x + b.2.2 x = d2Within Ω (ambient Ω (a.1 + b.1)) x
    rw [ha.2.2.2 x, hb.2.2.2 x, h2 x.2]
/-- Compatible triples with zero normal derivative are closed under scaling. -/
 lemma ho_good_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : ℝ) {a : ho_Jets Ω} (ha : ho_good φ a) : ho_good φ (c • a) := by
  have h1 := ho_first_smul hΩ c ha.1
  have h2 := ho_second_smul hΩ c ha.1
  have hr : C2Regular Ω (ambient Ω (c • a.1)) := by
    apply c2Regular_of_contDiffOn hΩ
    rw [ho_ambient_smul]
    exact ha.1.1.const_smul c
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro x hx
    change dWithin Ω (ambient Ω (c • a.1)) x (gradient φ x) = 0
    rw [h1 (frontier_subset_closure hx), _root_.smul_apply]
    have hb : dWithin Ω (ambient Ω a.1) x (gradient φ x) = 0 := ha.2.1 x hx
    rw [hb, smul_zero]
  · intro x
    change c • a.2.1 x = dWithin Ω (ambient Ω (c • a.1)) x
    rw [ha.2.2.1 x, h1 x.2]
  · intro x
    change c • a.2.2 x = d2Within Ω (ambient Ω (c • a.1)) x
    rw [ha.2.2.2 x, h2 x.2]
/-- The linear subspace of compatible Neumann jet triples. -/
def ho_graph (hΩ : IsSmoothBoundedDomain Ω φ) : Submodule ℝ (ho_Jets Ω) where
  carrier := {a | ho_good φ a}
  zero_mem' := ho_good_zero hΩ
  add_mem' := fun ha hb => ho_good_add hΩ ha hb
  smul_mem' := fun c _ ha => ho_good_smul hΩ c ha
/-- Select the standard additive group of the compatible submodule directly. -/
local instance (priority := 2000) ho_graph_addGroup (hΩ : IsSmoothBoundedDomain Ω φ) :
    AddCommGroup (ho_graph hΩ) :=
  Submodule.addCommGroup (ho_graph hΩ)
/-- Select the standard real module of the compatible submodule directly. -/
local instance (priority := 2000) ho_graph_module (hΩ : IsSmoothBoundedDomain Ω φ) :
    Module ℝ (ho_graph hΩ) :=
  Submodule.module (ho_graph hΩ)
/-- The graph inherits the standard normed additive group of a submodule. -/
local instance (priority := 2000) ho_graph_normedGroup (hΩ : IsSmoothBoundedDomain Ω φ) :
    NormedAddCommGroup (ho_graph hΩ) :=
  AddSubgroupClass.normedAddCommGroup (ho_graph hΩ)
/-- The standard restricted seminorm is cached independently of the full metric. -/
local instance (priority := 2000) ho_graph_seminormedGroup
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    SeminormedAddCommGroup (ho_graph hΩ) :=
  AddSubgroupClass.seminormedAddCommGroup (ho_graph hΩ)
/-- The compatible submodule inherits the ambient real normed-space structure. -/
local instance (priority := 2000) ho_graph_normedSpace (hΩ : IsSmoothBoundedDomain Ω φ) :
    NormedSpace ℝ (ho_graph hΩ) :=
  Submodule.normedSpace (ho_graph hΩ)
/-- Addition is continuous in the inherited norm topology. -/
local instance (priority := 2000) ho_graph_continuousAdd
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContinuousAdd (ho_graph hΩ) :=
  @ho_seminormed_continuousAdd (ho_graph hΩ) (ho_graph_seminormedGroup hΩ)
/-- Real scalar multiplication is continuous in the inherited norm topology. -/
local instance (priority := 2000) ho_graph_continuousSMul
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContinuousSMul ℝ (ho_graph hΩ) :=
  @ho_normed_continuousSMul (ho_graph hΩ) (ho_graph_seminormedGroup hΩ)
    (ho_graph_normedSpace hΩ)
/-- The inherited real norm is homogeneous. -/
local instance (priority := 2000) ho_graph_normSMul
    (hΩ : IsSmoothBoundedDomain Ω φ) : NormSMulClass ℝ (ho_graph hΩ) :=
  NormedSpace.toNormSMulClass
/-- The inherited extended norm is continuous. -/
local instance (priority := 2000) ho_graph_continuousENorm
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContinuousENorm (ho_graph hΩ) := by
  letI := ho_graph_seminormedGroup hΩ
  infer_instance
end Chemotaxis.HigherDim.Existence
end
end


