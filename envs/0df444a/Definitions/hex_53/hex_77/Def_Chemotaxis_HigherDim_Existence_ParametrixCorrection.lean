-- Prove2me | Definitions.hex_53.hex_77.Def_Chemotaxis_HigherDim_Existence_ParametrixCorrection
-- name    : Chemotaxis_HigherDim_Existence_ParametrixCorrection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:29.963528+00:00
-- url     : https://prove2.me/theorems/5377f678-b19d-54ec-8f48-39e18178bf4d
-- title:
--   Reflected Neumann heat parametrices and Volterra correction
-- statement:
--   On a smooth bounded domain $\Omega\subset\mathbb R^n$ with $n>0$ and defining function $\phi$, the parametrix data consist of a reflected approximate heat operator for the homogeneous Neumann condition, its time derivative, its heat residual, and short-time estimate constants. The construction interval has endpoint $0<T\le1$, and the common bound for the approximate operator is nonnegative. For each normal atlas, each choice of extended principal coefficients on its chart working regions, and the associated reflected kernel operators, there exist constants furnishing the parametrix estimates for those same operators. Such data exist for every domain under the stated hypotheses.
--
--   For a residual family $\mathcal R$ of bounded linear operators, the correction is defined by signed time convolutions, independently of the summability assertion.
--
--   $$
--   V_0(t)=-\mathcal R(t),\qquad V_{j+1}(t)=-(\mathcal R*V_j)(t),\qquad \mathcal Q(t)=\sum_{j=0}^{\infty}V_j(t).
--   $$
--
--   Let $\tau>0$ and $c\ge0$. If $\mathcal R$ is continuous in operator norm on $(0,\tau]$, if $\|\mathcal R(t)\|\le c\,t^{-1/2}$ for every $t\in(0,\tau]$, and if $q=c\pi\sqrt\tau<1$, then each convolution term is continuous there, the series is summable at each such time, and
--
--   $$
--   \sqrt t\,\|V_j(t)\|\le c q^j\qquad\text{for every }j\ge0\text{ and every }t\in(0,\tau],\qquad \sum_{j=0}^{\infty}c q^j=\frac{c}{1-q}.
--   $$
--
--   Auxiliary facts concern continuity and subtraction of representatives on $\overline\Omega$, invariance of the supremum norm, the full second-jet norm, and Hölder finiteness and norms under agreement on $\overline\Omega$, and nonnegativity of the relevant finite norms. A nonnegative uniform Hölder bound on the closed unit ball, together with Hölder finiteness of every image, yields the corresponding operator bound. A homogeneous Hölder bound with the same finiteness property also suffices. Further auxiliary material concerns the short correction time and Hölder estimates for the correction through pointwise differences.
--
--   The parametrix data retain the estimates for the specific reflected kernel operators. The Volterra series supplies the time-convolution correction for their heat residual, with summability controlled on the short interval by the inverse-square-root residual bound.
-- source:
--   Chemotaxis/HigherDim/Existence/ParametrixCorrection.lean, lines 24-861, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b4.hex_b5.Def_Chemotaxis_HigherDim_Existence_ApproximateBounds
import Definitions.hex_df.hex_6b.Def_Chemotaxis_HigherDim_Existence_HeatInterface
import Definitions.hex_ad.hex_2f.Def_Chemotaxis_HigherDim_Existence_SingularConvolution
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ}
/-- The estimates for the concrete P05 approximate operator and its P09 error. -/
structure ParametrixBounds (Ω : Set (E n)) (φ : E n → ℝ)
    (Z Zd R : ℝ → KFun Ω →L[ℝ] KFun Ω) (T CZ CR : ℝ) : Prop where
  /-- A positive construction interval. -/
  time_pos : 0 < T
  /-- The short-time estimates are stated below one. -/
  time_le_one : T ≤ 1
  /-- A nonnegative approximate-operator bound. -/
  CZ_nonneg : 0 ≤ CZ
  /-- A nonnegative error bound. -/
  CR_nonneg : 0 ≤ CR
  /-- Positive-time norm continuity of the approximate operator. -/
  Z_continuous : ContinuousOn Z (Ioi 0)
  /-- Positive-time norm continuity of its derivative. -/
  Zd_continuous : ContinuousOn Zd (Ioi 0)
  /-- The derivative is the actual operator-norm derivative. -/
  Z_hasDeriv : ∀ t, 0 < t → HasDerivAt Z (Zd t) t
  /-- Classical spatial jets for the approximate operator. -/
  Z_classical : ∀ f, C2TimeContinuous Ω (Ioi 0) (fun t => Z t f)
  /-- The approximate operator already satisfies the boundary condition. -/
  Z_neumann : ∀ t, 0 < t → ∀ f, NeumannBC Ω φ (ambient Ω (Z t f))
  /-- The initial trace is strong, not operator-norm convergence to the identity. -/
  Z_initial : ∀ f, Tendsto (fun t => Z t f) (𝓝[>] 0) (𝓝 f)
  /-- The error is the actual heat residual. -/
  residual : ∀ t, 0 < t → ∀ f, ∀ x ∈ closure Ω,
    ambient Ω (R t f) x =
      ambient Ω (Zd t f) x - heatLaplacian Ω (ambient Ω (Z t f)) x
  /-- The error is norm-continuous at positive times. -/
  R_continuous : ContinuousOn R (Ioi 0)
  /-- Uniform sup-norm boundedness of the approximate family. -/
  Z_bound : ∀ t ∈ Ioc 0 T, ‖Z t‖ ≤ CZ
  /-- Its first-derivative smoothing bound. -/
  Z_first : ∀ t ∈ Ioc 0 T, ∀ f,
    c1Norm Ω (ambient Ω (Z t f)) ≤ CZ * t ^ (-(1 / 2 : ℝ)) * ‖f‖
  /-- Its second-derivative and time-derivative bound. -/
  Z_second : ∀ t ∈ Ioc 0 T, ∀ f,
    c2Norm Ω (ambient Ω (Z t f)) + ‖Zd t f‖ ≤ CZ * t ^ (-1 : ℝ) * ‖f‖
  /-- The cancellation gain for Hölder inputs. -/
  Z_holder : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (Z t f)) + ‖Zd t f‖ ≤
        C * t ^ (-1 + θ / 2) * holderNorm Ω θ (ambient Ω f)
  /-- The quantitative initial trace on Hölder inputs. -/
  Z_holder_initial : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ f,
      HolderFinite Ω θ (ambient Ω f) →
      ‖Z t f - f‖ ≤ C * t ^ (θ / 2) * holderNorm Ω θ (ambient Ω f)
  /-- The error loses only half a time power. -/
  R_bound : ∀ t ∈ Ioc 0 T, ‖R t‖ ≤ CR * t ^ (-(1 / 2 : ℝ))
  /-- The Hölder mapping bound for the error. -/
  R_holder : ∀ θ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T,
      HolderOperatorFinite Ω θ (R t) ∧
        holderOperatorNorm Ω θ (R t) ≤ C * t ^ (-(1 + θ) / 2)
  /-- Positive-time continuity of the error in the stronger operator norm. -/
  R_holder_continuous : ∀ θ, 0 < θ → θ < 1 → ∀ t ∈ Ioc 0 T,
    Tendsto (fun s => holderOperatorNorm Ω θ (R s - R t))
      (𝓝[Ioc 0 T] t) (𝓝 0)
/-- All data used by the correction, with the estimates already proved. -/
structure ParametrixData (Ω : Set (E n)) (φ : E n → ℝ) where
  /-- The approximate operator. -/
  Z : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Its time derivative. -/
  Zd : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- Its heat residual. -/
  R : ℝ → KFun Ω →L[ℝ] KFun Ω
  /-- The short construction time. -/
  T : ℝ
  /-- A common approximate-operator bound. -/
  CZ : ℝ
  /-- The error bound. -/
  CR : ℝ
  /-- The P05--P10 conclusions. -/
  bounds : ParametrixBounds Ω φ Z Zd R T CZ CR
/-- The ambient representative is continuous on the closed domain. -/
 lemma pc_ambient_cont {Ω : Set (E n)} (f : KFun Ω) :
    ContinuousOn (ambient Ω f) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(closure Ω) => ambient Ω f x)
  have he : (fun x : ↥(closure Ω) => ambient Ω f x) = fun x => f x :=
    funext fun x => ambient_apply f x.property
  rw [he]
  exact f.continuous
/-- The ambient representative preserves subtraction. -/
 lemma pc_ambient_sub_from_89aac9b769 {Ω : Set (E n)} (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]
/-- Representatives agreeing on the closure have equal value suprema. -/
 lemma pc_sup_congr {Ω : Set (E n)} {Y : Type*} [NormedAddCommGroup Y]
    {f g : E n → Y} (h : EqOn f g (closure Ω)) :
    supNorm Ω f = supNorm Ω g := by
  have he : normValues Ω f = normValues Ω g := by
    ext r
    simp only [normValues, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (hr | ⟨x, hx, hr⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨x, hx, hr.trans (congrArg (fun z : Y => ‖z‖) (h hx))⟩
    · rintro (hr | ⟨x, hx, hr⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨x, hx, hr.trans (congrArg (fun z : Y => ‖z‖) (h hx).symm)⟩
  unfold supNorm
  rw [he]
/-- Equality on the closure preserves the full within second-jet norm. -/
 lemma pc_c2_congr {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f g : Scalar n}
    (h : EqOn f g (closure Ω)) : c2Norm Ω f = c2Norm Ω g := by
  obtain ⟨h1, h2⟩ := within_jets_congr hΩ h
  unfold c2Norm c1Norm
  rw [pc_sup_congr h, pc_sup_congr h1, pc_sup_congr h2]
/-- Equality on the closure preserves Hölder finiteness and the full norm. -/
 lemma pc_holder_congr {Ω : Set (E n)} {θ : ℝ} {f g : Scalar n}
    (h : EqOn f g (closure Ω)) :
    (HolderFinite Ω θ f ↔ HolderFinite Ω θ g) ∧
      holderNorm Ω θ f = holderNorm Ω θ g := by
  have he : holderValues Ω θ f = holderValues Ω θ g := by
    ext r
    simp only [holderValues, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (hr | ⟨x, hx, y, hy, hxy, hr⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨x, hx, y, hy, hxy, by
          simpa only [h hx, h hy] using hr⟩
    · rintro (hr | ⟨x, hx, y, hy, hxy, hr⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨x, hx, y, hy, hxy, by
          simpa only [← h hx, ← h hy] using hr⟩
  constructor
  · unfold HolderFinite
    rw [he]
  · unfold holderNorm holderSeminorm
    rw [pc_sup_congr h, he]
/-- Pointwise representative equalities pass to differences. -/
 lemma pc_sub_rep {Ω : Set (E n)} {u v : KFun Ω} {f g : Scalar n}
    (hu : EqOn (ambient Ω u) f (closure Ω))
    (hv : EqOn (ambient Ω v) g (closure Ω)) :
    EqOn (ambient Ω (u - v)) (fun x => f x - g x) (closure Ω) := by
  intro x hx
  change ambient Ω (u - v) x = f x - g x
  rw [_root_.Chemotaxis.HigherDim.Existence.pc_ambient_sub_from_89aac9b769, Pi.sub_apply, hu hx, hv hx]
/-- Inserting zero into a bounded-above real set preserves boundedness. -/
 lemma pc_insert_bdd {S : Set ℝ} (hS : BddAbove S) :
    BddAbove (insert 0 S) := by
  obtain ⟨C, hC⟩ := hS
  refine ⟨max 0 C, ?_⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with hr | hr
  · exact hr.le.trans (le_max_left _ _)
  · exact (hC hr).trans (le_max_right _ _)
/-- All finite value suprema are nonnegative because zero is included. -/
 lemma pc_sup_nonneg_from_89aac9b769 {Ω : Set (E n)} {Y : Type*} [NormedAddCommGroup Y]
    {f : E n → Y} (hf : ValuesBounded Ω f) : 0 ≤ supNorm Ω f :=
  le_csSup hf (Set.mem_insert 0 _)
/-- The second-jet norm is nonnegative on its regularity class. -/
 lemma pc_c2_nonneg {Ω : Set (E n)} {f : Scalar n} (hf : C2Regular Ω f) :
    0 ≤ c2Norm Ω f := by
  unfold c2Norm c1Norm
  exact add_nonneg (add_nonneg (_root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_89aac9b769 hf.2.1)
    (_root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_89aac9b769 hf.2.2.1)) (_root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_89aac9b769 hf.2.2.2)
/-- A finite Hölder operator has nonnegative operator norm. -/
 lemma pc_holder_op_nonneg {Ω : Set (E n)} {θ : ℝ}
    {A : KFun Ω →L[ℝ] KFun Ω} (hA : HolderOperatorFinite Ω θ A) :
    0 ≤ holderOperatorNorm Ω θ A :=
  le_csSup (pc_insert_bdd hA.2) (Set.mem_insert 0 _)
/-- Bounds on the closed unit ball suffice for the concrete Hölder operator norm. -/
 lemma pc_holder_op_of_unit {Ω : Set (E n)} {θ C : ℝ}
    {A : KFun Ω →L[ℝ] KFun Ω} (hC : 0 ≤ C)
    (hf : ∀ f, HolderFinite Ω θ (ambient Ω (A f)))
    (hb : ∀ f : KFun Ω, ‖f‖ ≤ 1 → holderNorm Ω θ (ambient Ω (A f)) ≤ C) :
    HolderOperatorFinite Ω θ A ∧ holderOperatorNorm Ω θ A ≤ C := by
  have hb' : ∀ r ∈ holderOperatorValues Ω θ A, r ≤ C := by
    rintro r ⟨f, hfn, rfl⟩
    exact hb f hfn
  refine ⟨⟨hf, ⟨C, hb'⟩⟩, ?_⟩
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with hr | hr
  · exact hr.le.trans hC
  · exact hb' r hr
/-- A homogeneous bound supplies both the Hölder operator guard and its norm bound. -/
 lemma pc_holder_op_of_bound {Ω : Set (E n)} {θ C : ℝ}
    {A : KFun Ω →L[ℝ] KFun Ω} (hC : 0 ≤ C)
    (h : ∀ f, HolderFinite Ω θ (ambient Ω (A f)) ∧
      holderNorm Ω θ (ambient Ω (A f)) ≤ C * ‖f‖) :
    HolderOperatorFinite Ω θ A ∧ holderOperatorNorm Ω θ A ≤ C := by
  apply pc_holder_op_of_unit hC (fun f => (h f).1)
  intro f hf
  exact (h f).2.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hC)
/-- P05--P10 packaged for the particular operators defined by the reflected kernels. -/
theorem parametrix_bounds_from_operators {Ω : Set (E n)} {φ : Scalar n}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) :
    ∃ CZ CR : ℝ, ParametrixBounds Ω φ O.Z O.Zd O.E 1 CZ CR := by
  obtain ⟨C, hC, hb⟩ := parametrixOperators_basic_bounds hn hΩ A a O
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨hZc, hZdc, hEc⟩ := parametrixOperators_continuous hn hΩ A a O
  have hZ (t : ℝ) (ht : 0 < t) (f : KFun Ω) :
      EqOn (ambient Ω (O.Z t f)) (approxOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    exact (ambient_apply (O.Z t f) hx).trans (O.z_representation t ht f ⟨x, hx⟩)
  have hZd (t : ℝ) (ht : 0 < t) (f : KFun Ω) :
      EqOn (ambient Ω (O.Zd t f)) (timeApproxOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    exact (ambient_apply (O.Zd t f) hx).trans (O.zd_representation t ht f ⟨x, hx⟩)
  have hE (t : ℝ) (ht : 0 < t) (f : KFun Ω) :
      EqOn (ambient Ω (O.E t f)) (errorOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    exact (ambient_apply (O.E t f) hx).trans (O.e_representation t ht f ⟨x, hx⟩)
  have hreg (t : ℝ) (ht : 0 < t) (f : KFun Ω) :
      C2Regular Ω (ambient Ω (O.Z t f)) :=
    c2Regular_of_contDiffOn hΩ
      (parametrixOperators_spatial_regular hn hΩ A a O ht f).1
  have he : (-(1 / 2 : ℝ)) = -(1 : ℝ) / 2 := by ring
  refine ⟨C, C, {
    time_pos := zero_lt_one
    time_le_one := le_rfl
    CZ_nonneg := hC0
    CR_nonneg := hC0
    Z_continuous := hZc
    Zd_continuous := hZdc
    Z_hasDeriv := fun t ht => parametrixOperators_hasDerivAt hn hΩ A a O ht
    Z_classical := ?_
    Z_neumann := fun t ht f => (parametrixOperators_spatial_regular hn hΩ A a O ht f).2
    Z_initial := fun f => parametrixOperators_initial hn hΩ A a O f
    residual := ?_
    R_continuous := hEc
    Z_bound := fun t ht => (hb t ht).1
    Z_first := ?_
    Z_second := fun t ht f => ((hb t ht).2.2.2 f).2
    Z_holder := ?_
    Z_holder_initial := ?_
    R_bound := ?_
    R_holder := ?_
    R_holder_continuous := ?_ }⟩
  · intro f
    refine ⟨fun t ht => hreg t ht f, ?_⟩
    intro t ht
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    have hε' : 0 < ε / (‖f‖ + 1) := div_pos hε (by positivity)
    obtain ⟨ρ, hρ, hjet⟩ := approxOp_jet_time_continuity hn hΩ A a ht hε'
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hst
    have habs : |s - t| < ρ := by simpa only [Real.dist_eq] using hst
    have hjet' := hjet s hs habs (ambient Ω f) (pc_ambient_cont f)
    have hZrep := pc_sub_rep (hZ s hs f) (hZ t ht f)
    have hZdrep := pc_sub_rep (hZd s hs f) (hZd t ht f)
    rw [← pc_c2_congr hΩ hZrep, ← pc_sup_congr hZdrep,
      (supNorm_ambient Ω (O.Zd s f - O.Zd t f)).2,
      (supNorm_ambient Ω f).2] at hjet'
    have hdiff : C2Regular Ω (ambient Ω (O.Z s f - O.Z t f)) := by
      apply c2Regular_of_contDiffOn hΩ
      rw [_root_.Chemotaxis.HigherDim.Existence.pc_ambient_sub_from_89aac9b769]
      exact (hreg s hs f).1.sub (hreg t ht f).1
    have hsmall : ε / (‖f‖ + 1) * ‖f‖ < ε := by
      calc
        _ = (ε * ‖f‖) / (‖f‖ + 1) := by ring
        _ < ε := (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hε])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pc_c2_nonneg hdiff)]
    exact ((le_add_of_nonneg_right (norm_nonneg (O.Zd s f - O.Zd t f))).trans
      hjet').trans_lt hsmall
  · intro t ht f x hx
    simpa only [heatLaplacian, coordBasis] using
      parametrixOperators_residual_identity hn hΩ A a O ht f hx
  · intro t ht f
    rw [he]
    exact ((hb t ht).2.2.2 f).1
  · intro θ hθ0 hθ1
    obtain ⟨K, hK, hk⟩ := parametrixOperators_holder_bounds hn hΩ A a O hθ0 hθ1
    exact ⟨K, hK.le, fun t ht f hf => (hk t ht f).1 hf⟩
  · intro θ hθ0 hθ1
    obtain ⟨K, hK, hk⟩ := approxOp_holder_initial_bound hn hΩ A a hθ0 hθ1
    refine ⟨K, hK.le, ?_⟩
    intro t ht f hf
    have hrep : EqOn (ambient Ω (O.Z t f - f))
        (fun x => approxOp A a t (ambient Ω f) x - ambient Ω f x) (closure Ω) := by
      intro x hx
      rw [_root_.Chemotaxis.HigherDim.Existence.pc_ambient_sub_from_89aac9b769, Pi.sub_apply, hZ t ht.1 f hx]
    have hh := hk t ht (ambient Ω f) (pc_ambient_cont f) hf
    rw [← pc_sup_congr hrep, (supNorm_ambient Ω (O.Z t f - f)).2] at hh
    exact hh
  · intro t ht
    rw [he]
    exact (hb t ht).2.2.1
  · intro θ hθ0 hθ1
    obtain ⟨K, hK, hk⟩ := parametrixOperators_holder_bounds hn hΩ A a O hθ0 hθ1
    refine ⟨K, hK.le, fun t ht => ?_⟩
    apply pc_holder_op_of_bound (mul_nonneg hK.le (Real.rpow_nonneg ht.1.le _))
    intro f
    exact (hk t ht f).2
  · intro θ hθ0 hθ1 t ht
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    obtain ⟨ρ, hρ, hdiff⟩ := errorOp_holder_time_continuity hn hΩ A a hθ0 hθ1
      ht.1 (by linarith only [hε] : 0 < ε / 2)
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hst
    have habs : |s - t| < ρ := by simpa only [Real.dist_eq] using hst
    have hbound : ∀ f : KFun Ω,
        HolderFinite Ω θ (ambient Ω ((O.E s - O.E t) f)) ∧
        holderNorm Ω θ (ambient Ω ((O.E s - O.E t) f)) ≤ ε / 2 * ‖f‖ := by
      intro f
      have hrep : EqOn (ambient Ω ((O.E s - O.E t) f))
          (fun x => errorOp A a s (ambient Ω f) x - errorOp A a t (ambient Ω f) x)
          (closure Ω) :=
        pc_sub_rep (hE s hs.1 f) (hE t ht.1 f)
      obtain ⟨hf, hb'⟩ := hdiff s hs.1 habs (ambient Ω f) (pc_ambient_cont f)
      refine ⟨(pc_holder_congr hrep).1.mpr hf, ?_⟩
      rw [(pc_holder_congr hrep).2, ← (supNorm_ambient Ω f).2]
      exact hb'
    obtain ⟨hfin, hle⟩ := pc_holder_op_of_bound (by linarith only [hε] : 0 ≤ ε / 2)
      hbound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pc_holder_op_nonneg hfin)]
    exact hle.trans_lt (by linarith only [hε])
/-- Construct correction data whose operator fields are exactly the kernel operators. -/
def parametrixDataOfOperators {Ω : Set (E n)} {φ : Scalar n}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) : ParametrixData Ω φ :=
  let h := parametrix_bounds_from_operators hn hΩ A a O
  { Z := O.Z
    Zd := O.Zd
    R := O.E
    T := 1
    CZ := Classical.choose h
    CR := Classical.choose (Classical.choose_spec h)
    bounds := Classical.choose_spec (Classical.choose_spec h) }
/-- Assembly of P05--P10 for the explicit reflected approximate kernel.
The proof packages the concrete operators from ApproximateBounds. -/
theorem exists_parametrix_data {Ω : Set (E n)} {φ : E n → ℝ}
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) :
    Nonempty (ParametrixData Ω φ) := by
  obtain ⟨k, ⟨A⟩⟩ := exists_normal_atlas hn hΩ
  let a := extendedAtlasCoefficients hn hΩ A
  exact ⟨parametrixDataOfOperators hn hΩ A a (parametrixOperators hn hΩ A a)⟩
end Chemotaxis.HigherDim.Existence
end
end

section
open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]
/-- The signed iterated convolutions in the Neumann series for the correction. -/
def volterraTerm (R : ℝ → X →L[ℝ] X) : ℕ → ℝ → X →L[ℝ] X
  | 0, t => -R t
  | k + 1, t => -opConvolution R (volterraTerm R k) t
/-- The actual Volterra correction, defined independently of a convergence proof. -/
def volterraQ (R : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X :=
  ∑' k : ℕ, volterraTerm R k t
/-- The half-power weight and its reciprocal cancel at positive times. -/
 lemma pc_half_cancel {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * t ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
    mul_inv_cancel₀ (Real.sqrt_pos.2 ht).ne']
/-- Convert a weighted nonnegative-time estimate to its unweighted form. -/
 lemma pc_unweight_from_89aac9b769 {t x B : ℝ} (ht : 0 < t)
    (h : Real.sqrt t * x ≤ B) :
    x ≤ B * t ^ (-(1 / 2 : ℝ)) := by
  refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 ht)
  calc
    Real.sqrt t * x ≤ B := h
    _ = B * (Real.sqrt t * t ^ (-(1 / 2 : ℝ))) := by
      rw [pc_half_cancel ht, mul_one]
    _ = Real.sqrt t * (B * t ^ (-(1 / 2 : ℝ))) := by ring
/-- Inductively each signed convolution is continuous and has the same
inverse-square-root profile, with a geometric coefficient. -/
 lemma pc_term_data
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ))) :
    ∀ k : ℕ, ContinuousOn (volterraTerm R k) (Ioc 0 τ) ∧
      ∀ t ∈ Ioc 0 τ, ‖volterraTerm R k t‖ ≤
        C * (C * Real.pi * Real.sqrt τ) ^ k * t ^ (-(1 / 2 : ℝ)) := by
  let ρ : ℝ := C * Real.pi * Real.sqrt τ
  have hρ : 0 ≤ ρ := by
    dsimp only [ρ]
    positivity
  intro k
  induction k with
  | zero =>
    constructor
    · have hsimpa := hRc.neg
      simp only [volterraTerm] at hsimpa ⊢; exact hsimpa
    · intro t ht
      simpa only [volterraTerm, norm_neg, pow_zero, mul_one] using hR t ht
  | succ k ih =>
    have hk : 0 ≤ C * ρ ^ k := mul_nonneg hC (pow_nonneg hρ k)
    have hc := opConvolution_continuousOn (p := 1 / 2) (q := 1 / 2)
      hτ hC hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hRc ih.1 hR ih.2
    constructor
    · have hsimpa := hc.neg
      simp only [volterraTerm] at hsimpa ⊢; exact hsimpa
    · intro t ht
      have hb := (opConvolution_integrable_bound (p := 1 / 2) (q := 1 / 2)
        hτ hC hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hRc ih.1 hR ih.2 t ht).2
      have he : (1 : ℝ) - 1 / 2 - 1 / 2 = 0 := by norm_num
      rw [singularBeta_special_values.2, he, Real.rpow_zero, mul_one] at hb
      apply _root_.Chemotaxis.HigherDim.Existence.pc_unweight_from_89aac9b769 ht.1
      calc
        _ ≤ Real.sqrt t * (C * (C * ρ ^ k) * Real.pi) := by
          rw [volterraTerm, norm_neg]
          exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg t)
        _ ≤ Real.sqrt τ * (C * (C * ρ ^ k) * Real.pi) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (by positivity)
        _ = C * ρ ^ (k + 1) := by
          rw [pow_succ]
          dsimp only [ρ]
          ring
/-- The sum of the geometric coefficients, including the zero-error case. -/
 lemma pc_geometric {τ C : ℝ} (hC : 0 ≤ C)
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    HasSum (fun k : ℕ => C * (C * Real.pi * Real.sqrt τ) ^ k)
      (C / (1 - C * Real.pi * Real.sqrt τ)) := by
  have hρ : 0 ≤ C * Real.pi * Real.sqrt τ := by positivity
  have habs : |C * Real.pi * Real.sqrt τ| < 1 := by
    rw [abs_of_nonneg hρ]
    exact hsmall
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one habs).mul_left C
/-- Geometric bounds and summability of the explicit correction series. -/
theorem volterraTerm_summable
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ)))
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    (∀ k : ℕ, ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * ‖volterraTerm R k t‖ ≤
        C * (C * Real.pi * Real.sqrt τ) ^ k) ∧
    ∀ t ∈ Ioc 0 τ, Summable (fun k => volterraTerm R k t) := by
  have hdata := pc_term_data hτ hC hRc hR
  have hgeom := pc_geometric hC hsmall
  constructor
  · intro k t ht
    calc
      _ ≤ Real.sqrt t *
          (C * (C * Real.pi * Real.sqrt τ) ^ k * t ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left ((hdata k).2 t ht) (Real.sqrt_nonneg t)
      _ = C * (C * Real.pi * Real.sqrt τ) ^ k := by
        rw [mul_left_comm (Real.sqrt t), pc_half_cancel ht.1, mul_one]
  · intro t ht
    exact (hgeom.mul_right (t ^ (-(1 / 2 : ℝ)))).summable.of_norm_bounded
      (fun k => (hdata k).2 t ht)
/-- P11: the series is continuous, obeys its weighted bound, and solves the
Volterra equation with the stated composition order. -/
theorem volterraQ_spec
    {R : ℝ → X →L[ℝ] X} {τ C : ℝ}
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hRc : ContinuousOn R (Ioc 0 τ))
    (hR : ∀ t ∈ Ioc 0 τ, ‖R t‖ ≤ C * t ^ (-(1 / 2 : ℝ)))
    (hsmall : C * Real.pi * Real.sqrt τ < 1) :
    ContinuousOn (volterraQ R) (Ioc 0 τ) ∧
    ∀ t ∈ Ioc 0 τ,
      ‖volterraQ R t‖ ≤
        C / (1 - C * Real.pi * Real.sqrt τ) * t ^ (-(1 / 2 : ℝ)) ∧
      IntegrableOn
        (fun s => (R (t - s)).comp (volterraQ R s)) (Ioo 0 t) ∧
      volterraQ R t = -R t - opConvolution R (volterraQ R) t := by
  let ρ : ℝ := C * Real.pi * Real.sqrt τ
  let B : ℝ := C / (1 - ρ)
  have hB : 0 ≤ B := div_nonneg hC (sub_pos.mpr hsmall).le
  have hgeom : HasSum (fun k : ℕ => C * ρ ^ k) B :=
    pc_geometric hC hsmall
  have hdata := pc_term_data hτ hC hRc hR
  obtain ⟨hw, hsum⟩ := volterraTerm_summable hτ hC hRc hR hsmall
  have hQb (t : ℝ) (ht : t ∈ Ioc 0 τ) :
      ‖volterraQ R t‖ ≤ B * t ^ (-(1 / 2 : ℝ)) := by
    unfold volterraQ
    exact tsum_of_norm_bounded (hgeom.mul_right (t ^ (-(1 / 2 : ℝ))))
      (fun k => (hdata k).2 t ht)
  have hW : ContinuousOn
      (fun t : ℝ => ∑' k : ℕ, Real.sqrt t • volterraTerm R k t) (Ioc 0 τ) := by
    refine continuousOn_tsum
      (fun k => Real.continuous_sqrt.continuousOn.smul (hdata k).1)
      hgeom.summable ?_
    intro k t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact hw k t ht
  have hpow : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 τ) :=
    continuous_id.continuousOn.rpow_const (fun _ ht => Or.inl ht.1.ne')
  have hQc : ContinuousOn (volterraQ R) (Ioc 0 τ) := by
    refine (hpow.smul hW).congr ?_
    intro t ht
    have hs : HasSum (fun k : ℕ => Real.sqrt t • volterraTerm R k t)
        (Real.sqrt t • volterraQ R t) :=
      (hsum t ht).hasSum.const_smul (Real.sqrt t)
    change volterraQ R t = t ^ (-(1 / 2 : ℝ)) •
      (∑' k : ℕ, Real.sqrt t • volterraTerm R k t)
    rw [hs.tsum_eq, smul_smul, mul_comm (t ^ (-(1 / 2 : ℝ))) (Real.sqrt t),
      pc_half_cancel ht.1, one_smul]
  refine ⟨hQc, fun t ht => ⟨hQb t ht, ?_, ?_⟩⟩
  · exact (opConvolution_integrable_bound (p := 1 / 2) (q := 1 / 2)
      hτ hC hB (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hRc hQc hR hQb t ht).1
  · let F : ℕ → ℝ → X →L[ℝ] X :=
      fun k s => (R (t - s)).comp (volterraTerm R k s)
    let K : ℝ → ℝ :=
      fun s => (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))
    let M : ℕ → ℝ → ℝ := fun k s => (C * (C * ρ ^ k)) * K s
    have hm (s : ℝ) (hs : s ∈ Ioo 0 t) :
        t - s ∈ Ioc 0 τ ∧ s ∈ Ioc 0 τ :=
      ⟨⟨sub_pos.mpr hs.2, by linarith only [ht.2, hs.1]⟩,
        ⟨hs.1, hs.2.le.trans ht.2⟩⟩
    have hFc (k : ℕ) : ContinuousOn (F k) (Ioo 0 t) := by
      have h1 : ContinuousOn (fun s : ℝ => R (t - s)) (Ioo 0 t) :=
        hRc.comp' (continuous_const.sub continuous_id).continuousOn
          (fun s hs => (hm s hs).1)
      have h2 : ContinuousOn (volterraTerm R k) (Ioo 0 t) :=
        (hdata k).1.mono (fun s hs => (hm s hs).2)
      exact h1.clm_comp h2
    have hdom (k : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖F k s‖ ≤ M k s := by
      have hms := hm s hs
      calc
        _ ≤ ‖R (t - s)‖ * ‖volterraTerm R k s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C * (t - s) ^ (-(1 / 2 : ℝ))) *
            (C * ρ ^ k * s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (hR _ hms.1) ((hdata k).2 _ hms.2) (norm_nonneg _)
            (mul_nonneg hC (Real.rpow_nonneg hms.1.1.le _))
        _ = M k s := by
          dsimp only [M, K]
          ring
    have hMs (s : ℝ) : HasSum (fun k => M k s) ((C * B) * K s) :=
      (hgeom.mul_left C).mul_right (K s)
    have hKi : IntegrableOn K (Ioo 0 t) :=
      (singularBeta_scaling (p := 1 / 2) (q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht.1).1
    have hMi : IntegrableOn (fun s => ∑' k : ℕ, M k s) (Ioo 0 t) := by
      have he : (fun s => ∑' k : ℕ, M k s) = fun s => (C * B) * K s :=
        funext (fun s => (hMs s).tsum_eq)
      rw [he]
      exact hKi.const_mul _
    have hlim (s : ℝ) (hs : s ∈ Ioo 0 t) :
        HasSum (fun k => F k s) ((R (t - s)).comp (volterraQ R s)) := by
      let L := ContinuousLinearMap.compL ℝ X X X (R (t - s))
      change HasSum (fun k => L (volterraTerm R k s)) (L (volterraQ R s))
      exact L.hasSum (hsum s (hm s hs).2).hasSum
    have hI : HasSum (fun k : ℕ => ∫ s in Ioo 0 t, F k s)
        (opConvolution R (volterraQ R) t) :=
      hasSum_integral_of_dominated_convergence M
        (fun k => (hFc k).aestronglyMeasurable measurableSet_Ioo)
        (fun k => ae_restrict_of_forall_mem measurableSet_Ioo (hdom k))
        (Eventually.of_forall (fun s => (hMs s).summable))
        hMi (ae_restrict_of_forall_mem measurableSet_Ioo hlim)
    have htail : HasSum (fun k : ℕ => volterraTerm R (k + 1) t)
        (-opConvolution R (volterraQ R) t) := by
      simpa only [volterraTerm, opConvolution, F, Pi.neg_apply] using hI.neg
    calc
      volterraQ R t = volterraTerm R 0 t + ∑' k : ℕ, volterraTerm R (k + 1) t :=
        (hsum t ht).tsum_eq_zero_add
      _ = -R t - opConvolution R (volterraQ R) t := by
        rw [htail.tsum_eq, volterraTerm, sub_eq_add_neg]
/-- A concrete time on which the Volterra series has contraction factor below one. -/
def correctionTime (T C : ℝ) : ℝ :=
  min T ((1 / (2 * (C + 1) * (Real.pi + 1))) ^ (2 : ℕ))
/-- The concrete time is positive and satisfies every required smallness bound. -/
theorem correctionTime_spec {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) :
    0 < correctionTime T C ∧
      correctionTime T C ≤ T ∧
      C * Real.pi * Real.sqrt (correctionTime T C) < 1 := by
  let d : ℝ := 2 * (C + 1) * (Real.pi + 1)
  let u : ℝ := 1 / d
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have hu : 0 < u := one_div_pos.mpr hd
  change 0 < min T (u ^ 2) ∧ min T (u ^ 2) ≤ T ∧
    C * Real.pi * Real.sqrt (min T (u ^ 2)) < 1
  refine ⟨lt_min hT (pow_pos hu _), min_le_left _ _, ?_⟩
  have hs : Real.sqrt (min T (u ^ 2)) ≤ u := by
    have h := Real.sqrt_le_sqrt (min_le_right T (u ^ 2))
    rwa [Real.sqrt_sq hu.le] at h
  have hprod : C * Real.pi < d := by
    dsimp only [d]
    nlinarith only [hC, Real.pi_pos, mul_nonneg hC Real.pi_pos.le]
  calc
    _ ≤ C * Real.pi * u :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hC Real.pi_pos.le)
    _ < 1 := by
      dsimp only [u]
      rw [mul_one_div]
      exact (div_lt_one hd).mpr hprod
/-- Evaluation of a difference at two closure points is a bounded linear functional. -/
 def pc_eval_difference {Ω : Set (E n)} (x y : ↥(closure Ω)) :
    KFun Ω →L[ℝ] ℝ :=
  ({ toFun := fun f => f x - f y
     map_add' := by
       intro f g
       change (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y)
       ring
     map_smul' := by
       intro r f
       change r * f x - r * f y = r * (f x - f y)
       ring } : KFun Ω →ₗ[ℝ] ℝ).mkContinuous 2 (by
    intro f
    change ‖f x - f y‖ ≤ 2 * ‖f‖
    calc
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add
        (BoundedContinuousFunction.norm_coe_le_norm f x)
        (BoundedContinuousFunction.norm_coe_le_norm f y)
      _ = _ := by ring)
/-- A Hölder operator bound controls evaluation differences for arbitrary input norms. -/
 lemma pc_operator_pair {Ω : Set (E n)} {θ M : ℝ}
    {A : KFun Ω →L[ℝ] KFun Ω}
    (hA : HolderOperatorFinite Ω θ A)
    (hM : holderOperatorNorm Ω θ A ≤ M) (f : KFun Ω)
    {x y : E n} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) (hxy : x ≠ y) :
    ‖A f ⟨x, hx⟩ - A f ⟨y, hy⟩‖ ≤ M * ‖f‖ * ‖x - y‖ ^ θ := by
  let L := (pc_eval_difference ⟨x, hx⟩ ⟨y, hy⟩).comp A
  change ‖L f‖ ≤ _
  by_cases hf : f = 0
  · subst f
    simp
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let g : KFun Ω := ‖f‖⁻¹ • f
  have hg : ‖g‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have he : ‖f‖ • g = f := by
    dsimp only [g]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hd : 0 < ‖x - y‖ ^ θ :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hq : ‖L g‖ / ‖x - y‖ ^ θ ≤ holderSeminorm Ω θ (ambient Ω (A g)) := by
    apply le_csSup (hA.1 g)
    refine Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, ?_⟩
    change ‖A g ⟨x, hx⟩ - A g ⟨y, hy⟩‖ / ‖x - y‖ ^ θ =
      ‖ambient Ω (A g) x - ambient Ω (A g) y‖ / ‖x - y‖ ^ θ
    rw [ambient_apply (A g) hx, ambient_apply (A g) hy]
  have hq' : holderSeminorm Ω θ (ambient Ω (A g)) ≤
      holderNorm Ω θ (ambient Ω (A g)) := by
    unfold holderNorm
    rw [(supNorm_ambient Ω (A g)).2]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hN : holderNorm Ω θ (ambient Ω (A g)) ≤ holderOperatorNorm Ω θ A :=
    le_csSup (pc_insert_bdd hA.2) (Set.mem_insert_of_mem 0 ⟨g, hg, rfl⟩)
  have hbound : ‖L g‖ ≤ M * ‖x - y‖ ^ θ :=
    (div_le_iff₀ hd).mp (hq.trans (hq'.trans (hN.trans hM)))
  calc
    ‖L f‖ = ‖f‖ * ‖L g‖ := by
      have hLg : L f = ‖f‖ • L g := by rw [← map_smul, he]
      rw [hLg, norm_smul, Real.norm_of_nonneg (norm_nonneg f)]
    _ ≤ ‖f‖ * (M * ‖x - y‖ ^ θ) := mul_le_mul_of_nonneg_left hbound hn.le
    _ = _ := by ring
/-- A uniform evaluation-difference bound supplies finiteness and a seminorm bound. -/
 lemma pc_holder_from_pairs {Ω : Set (E n)} {θ B : ℝ} (f : KFun Ω)
    (hB : 0 ≤ B)
    (h : ∀ x : E n, ∀ hx : x ∈ closure Ω, ∀ y : E n, ∀ hy : y ∈ closure Ω,
      x ≠ y → ‖f ⟨x, hx⟩ - f ⟨y, hy⟩‖ ≤ B * ‖x - y‖ ^ θ) :
    HolderFinite Ω θ (ambient Ω f) ∧
      holderNorm Ω θ (ambient Ω f) ≤ ‖f‖ + B := by
  have hb : ∀ r ∈ holderValues Ω θ (ambient Ω f), r ≤ B := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with hr | hr
    · exact hr.le.trans hB
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hr
      rw [ambient_apply f hx, ambient_apply f hy]
      exact (div_le_iff₀
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) θ)).mpr
        (h x hx y hy hxy)
  refine ⟨⟨B, hb⟩, ?_⟩
  unfold holderNorm holderSeminorm
  rw [(supNorm_ambient Ω f).2]
  exact add_le_add le_rfl (csSup_le ⟨0, Set.mem_insert 0 _⟩ hb)
/-- The beta majorant is nonnegative on its integration interval. -/
 lemma pc_beta_nonneg (p q : ℝ) : 0 ≤ singularBeta p q := by
  unfold singularBeta
  apply integral_nonneg_of_ae
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      (Real.rpow_nonneg hs.1.le _)
/-- P12: the same correction has the required Hölder mapping bound. -/
theorem volterraQ_holder {Ω : Set (E n)} {φ : E n → ℝ}
    (D : ParametrixData Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Ioc 0 (correctionTime D.T D.CR),
        HolderOperatorFinite Ω θ (volterraQ D.R t) ∧
        holderOperatorNorm Ω θ (volterraQ D.R t) ≤
          C * t ^ (-(1 + θ) / 2) := by
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, hsmall⟩ := correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hsub : Ioc 0 τ ⊆ Ioc 0 D.T := fun _ hs => ⟨hs.1, hs.2.trans hτT⟩
  have hτ1 : τ ≤ 1 := hτT.trans D.bounds.time_le_one
  have hRc : ContinuousOn D.R (Ioc 0 τ) :=
    D.bounds.R_continuous.mono (fun _ hs => hs.1)
  have hRb (s : ℝ) (hs : s ∈ Ioc 0 τ) :
      ‖D.R s‖ ≤ D.CR * s ^ (-(1 / 2 : ℝ)) := D.bounds.R_bound s (hsub hs)
  obtain ⟨_, hQ⟩ := volterraQ_spec hτ D.bounds.CR_nonneg hRc hRb hsmall
  let B := D.CR / (1 - D.CR * Real.pi * Real.sqrt τ)
  have hB : 0 ≤ B := div_nonneg D.bounds.CR_nonneg (sub_pos.mpr hsmall).le
  let p : ℝ := (1 + θ) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hθ0]
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hθ1]
  have hp2 : (1 / 2 : ℝ) ≤ p := by dsimp only [p]; linarith only [hθ0]
  have hpneg : -p = -(1 + θ) / 2 := by dsimp only [p]; ring
  obtain ⟨K, hK, hKh⟩ := D.bounds.R_holder θ hθ0 hθ1
  have hRH (s : ℝ) (hs : s ∈ Ioc 0 τ) :
      HolderOperatorFinite Ω θ (D.R s) ∧
        holderOperatorNorm Ω θ (D.R s) ≤ K * s ^ (-p) := by
    rw [hpneg]
    exact hKh s (hsub hs)
  let J := K * B * singularBeta p (1 / 2)
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg hK hB) (pc_beta_nonneg _ _)
  refine ⟨B + (K + J), add_nonneg hB (add_nonneg hK hJ), ?_⟩
  intro t ht
  rw [← hpneg]
  have ht1 : t ≤ 1 := ht.2.trans hτ1
  have hpow : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by linarith only [hp2])
  have hpow' : t ^ (1 - p - 1 / 2) ≤ t ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by linarith)
  apply pc_holder_op_of_bound
    (mul_nonneg (add_nonneg hB (add_nonneg hK hJ)) (Real.rpow_nonneg ht.1.le _))
  intro f
  have hval : ‖volterraQ D.R t f‖ ≤ B * t ^ (-p) * ‖f‖ := by
    calc
      _ ≤ ‖volterraQ D.R t‖ * ‖f‖ := (volterraQ D.R t).le_opNorm f
      _ ≤ B * t ^ (-(1 / 2 : ℝ)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (hQ t ht).1 (norm_nonneg f)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB)
        (norm_nonneg f)
  have hpairs (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω)
      (hxy : x ≠ y) :
      ‖volterraQ D.R t f ⟨x, hx⟩ - volterraQ D.R t f ⟨y, hy⟩‖ ≤
        ((K + J) * t ^ (-p) * ‖f‖) * ‖x - y‖ ^ θ := by
    let d := ‖x - y‖ ^ θ
    have hd : 0 ≤ d := Real.rpow_nonneg (norm_nonneg _) _
    let L : (KFun Ω →L[ℝ] KFun Ω) →L[ℝ] ℝ :=
      (pc_eval_difference ⟨x, hx⟩ ⟨y, hy⟩).comp
        (ContinuousLinearMap.apply ℝ (KFun Ω) f)
    change ‖L (volterraQ D.R t)‖ ≤ _
    have hRpoint : ‖L (D.R t)‖ ≤ K * t ^ (-p) * ‖f‖ * d :=
      pc_operator_pair (hRH t ht).1 (hRH t ht).2 f hx hy hxy
    have hscale := singularBeta_scaling (p := p) (q := 1 / 2)
      hp0 hp1 (by norm_num) (by norm_num) ht.1
    have hmajor : IntegrableOn
        (fun s : ℝ => (K * B * ‖f‖ * d) *
          ((t - s) ^ (-p) * s ^ (-(1 / 2 : ℝ)))) (Ioo 0 t) :=
      hscale.1.const_mul _
    have hdom : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        ‖L ((D.R (t - s)).comp (volterraQ D.R s))‖ ≤
          (K * B * ‖f‖ * d) * ((t - s) ^ (-p) * s ^ (-(1 / 2 : ℝ))) := by
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s hs
      have hs' : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hrs : t - s ∈ Ioc 0 τ :=
        ⟨sub_pos.mpr hs.2, by linarith only [ht.2, hs.1]⟩
      have hQf : ‖volterraQ D.R s f‖ ≤
          B * s ^ (-(1 / 2 : ℝ)) * ‖f‖ :=
        ((volterraQ D.R s).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (hQ s hs').1 (norm_nonneg f))
      calc
        _ ≤ K * (t - s) ^ (-p) * ‖volterraQ D.R s f‖ * d :=
          pc_operator_pair (hRH _ hrs).1 (hRH _ hrs).2
            (volterraQ D.R s f) hx hy hxy
        _ ≤ K * (t - s) ^ (-p) * (B * s ^ (-(1 / 2 : ℝ)) * ‖f‖) * d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQf
              (mul_nonneg hK (Real.rpow_nonneg hrs.1.le _))) hd
        _ = _ := by ring
    have hconv : ‖L (opConvolution D.R (volterraQ D.R) t)‖ ≤
        J * t ^ (-p) * ‖f‖ * d := by
      unfold opConvolution
      rw [← L.integral_comp_comm (hQ t ht).2.1]
      calc
        _ ≤ ∫ s in Ioo 0 t, (K * B * ‖f‖ * d) *
            ((t - s) ^ (-p) * s ^ (-(1 / 2 : ℝ))) :=
          norm_integral_le_of_norm_le hmajor hdom
        _ = J * t ^ (1 - p - 1 / 2) * ‖f‖ * d := by
          rw [integral_const_mul, hscale.2]
          dsimp only [J]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' hJ)
            (norm_nonneg f)) hd
    calc
      ‖L (volterraQ D.R t)‖ =
          ‖-L (D.R t) - L (opConvolution D.R (volterraQ D.R) t)‖ := by
        rw [(hQ t ht).2.2, map_sub, map_neg]
      _ ≤ ‖L (D.R t)‖ + ‖L (opConvolution D.R (volterraQ D.R) t)‖ := by
        simpa only [norm_neg] using
          norm_sub_le (-L (D.R t)) (L (opConvolution D.R (volterraQ D.R) t))
      _ ≤ K * t ^ (-p) * ‖f‖ * d + J * t ^ (-p) * ‖f‖ * d :=
        add_le_add hRpoint hconv
      _ = _ := by
        change _ = (K + J) * t ^ (-p) * ‖f‖ * d
        ring
  obtain ⟨hf, hnorm⟩ := pc_holder_from_pairs (volterraQ D.R t f)
    (mul_nonneg (mul_nonneg (add_nonneg hK hJ) (Real.rpow_nonneg ht.1.le _))
      (norm_nonneg f)) hpairs
  refine ⟨hf, hnorm.trans ?_⟩
  calc
    _ ≤ B * t ^ (-p) * ‖f‖ + (K + J) * t ^ (-p) * ‖f‖ :=
      add_le_add hval le_rfl
    _ = _ := by ring
end Chemotaxis.HigherDim.Existence
end
end


