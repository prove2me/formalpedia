-- Prove2me | Definitions.hex_e1.hex_9c.Def_Chemotaxis_HigherDim_Existence_JetEstimates
-- name    : Chemotaxis_HigherDim_Existence_JetEstimates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:37.360188+00:00
-- url     : https://prove2.me/theorems/e19c03d0-418a-5549-bc43-a31ec6930840
-- title:
--   Hölder and Differentiable Function Spaces on the Closure
-- statement:
--   For $K=\overline{\Omega}\subset\mathbb R^n$, the definitions introduce $C^{0,\theta}(K)$, $C^1(K)$, $C^2(K)$ and $C^{1,\theta}(K)$. The first consists of continuous functions with bounded values and finite Hölder seminorm. The next two use relative differentiability on $K$ with finite value and derivative suprema through the indicated order. The last requires in addition a finite Hölder seminorm of the first derivative. For a sequence $(f_i)$ and an explicitly specified real-valued distance $d$, the Cauchy and convergence conditions are respectively
--
--   $$
--   \begin{aligned}
--   &\forall\varepsilon>0\ \exists N\in\mathbb N\ \forall i\ge N\ \forall j\ge N\quad d(f_i,f_j)<\varepsilon,\\
--   &\forall\varepsilon>0\ \exists N\in\mathbb N\ \forall i\ge N\quad d(f_i,g)<\varepsilon.
--   \end{aligned}
--   $$
--
--   Further definitions specify a normal-coordinate scaling, a closed half-box and a second-order reflection. Auxiliary facts relate pointwise bounds to value suprema and Hölder seminorms, establish boundedness of continuous fields on the compact closure of a smooth bounded domain, and describe subtraction of first derivatives and localization in convex chart models. The bundle also includes completeness in $C^1$ and $C^2$, norm comparison and Hölder interpolation estimates, and closure of the homogeneous Neumann condition under $C^1$ convergence.
--
--   These spaces and estimates control values and derivative traces up to the boundary and identify the topology in which the zero normal derivative is preserved.
-- source:
--   Chemotaxis/HigherDim/Existence/JetEstimates.lean, lines 24-2529, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ca.hex_db.Def_Chemotaxis_HigherDim_Existence_NormalBoundaryCharts
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- Hölder functions on the closure, with the finiteness predicate from `Base`. -/
def HolderSpace (Ω : Set (E n)) (θ : ℝ) :=
  {f : KFun Ω // HolderRegular Ω θ (ambient Ω f)}
/-- Functions with one continuous derivative trace on the closure. -/
def C1Space (Ω : Set (E n)) :=
  {f : KFun Ω // C1Regular Ω (ambient Ω f)}
/-- Functions with two continuous derivative traces on the closure. -/
def C2Space (Ω : Set (E n)) :=
  {f : KFun Ω // C2Regular Ω (ambient Ω f)}
/-- Functions whose first derivative trace is Hölder continuous. -/
def C1HolderSpace (Ω : Set (E n)) (θ : ℝ) :=
  {f : KFun Ω // C1HolderRegular Ω θ (ambient Ω f)}
/-- The Cauchy condition for an explicitly specified real distance. -/
def CauchyFor {X : Type*} (d : X → X → ℝ) (f : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, d (f i) (f j) < ε
/-- Convergence for an explicitly specified real distance. -/
def ConvergesFor {X : Type*} (d : X → X → ℝ) (f : ℕ → X) (g : X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i ≥ N, d (f i) g < ε
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
variable {Ω : Set (E n)} {φ : Scalar n}
/-- The inserted zero makes the finite value supremum nonnegative. -/
 lemma je_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) : 0 ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert 0 _)
/-- Each pointwise norm is bounded by the finite value supremum. -/
 lemma je_point {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)
/-- A pointwise bound supplies finiteness and the corresponding supremum bound. -/
 lemma je_sup_from {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ closure Ω, ‖g x‖ ≤ B) :
    ValuesBounded Ω g ∧ supNorm Ω g ≤ B := by
  have hb : ∀ r ∈ normValues Ω g, r ≤ B := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact hB
    · obtain ⟨x, hx, rfl⟩ := he
      exact h x hx
  exact ⟨⟨B, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩
/-- Continuous fields on the compact closure have bounded norm values. -/
 lemma je_bounded {Y : Type*} [NormedAddCommGroup Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {g : E n → Y}
    (hg : ContinuousOn g (closure Ω)) : ValuesBounded Ω g := by
  obtain ⟨B, hB⟩ := (compact_closure hΩ).exists_bound_of_continuousOn hg
  exact (je_sup_from (le_max_left 0 B)
    (fun x hx => (hB x hx).trans (le_max_right 0 B))).1
/-- The inserted zero makes the finite Hölder seminorm nonnegative. -/
 lemma je_semi_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {θ : ℝ} (hg : HolderFinite Ω θ g) : 0 ≤ holderSeminorm Ω θ g :=
  le_csSup hg (Set.mem_insert 0 _)
/-- A uniform increment bound supplies finiteness and a Hölder seminorm bound. -/
 lemma je_semi_from {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {θ B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖g x - g y‖ ≤ B * ‖x - y‖ ^ θ) :
    HolderFinite Ω θ g ∧ holderSeminorm Ω θ g ≤ B := by
  have hb : ∀ r ∈ holderValues Ω θ g, r ≤ B := by
    intro r hr
    change r ∈ insert 0 {v | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ v = ‖g x - g y‖ / ‖x - y‖ ^ θ} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact hB
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he
      exact (div_le_iff₀ (Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) θ)).mpr (h x hx y hy)
  exact ⟨⟨B, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩
/-- Finite norm bounds and increment bounds give a concrete Hölder norm bound. -/
 lemma je_holder_from {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {θ A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hc : ContinuousOn g (closure Ω)) (hv : ∀ x ∈ closure Ω, ‖g x‖ ≤ A)
    (hd : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖g x - g y‖ ≤ L * ‖x - y‖ ^ θ) :
    HolderRegular Ω θ g ∧ holderNorm Ω θ g ≤ A + L := by
  obtain ⟨hvb, hvs⟩ := je_sup_from hA hv
  obtain ⟨hdb, hds⟩ := je_semi_from hL hd
  exact ⟨⟨hc, hvb, hdb⟩, add_le_add hvs hds⟩
/-- The ambient representative of a value-space difference is pointwise subtraction. -/
 lemma je_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = fun x => ambient Ω f x - ambient Ω g x := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
/-- Relative C¹ regularity gives both finite suprema by compactness. -/
 lemma je_c1_reg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {g : E n → Y}
    (hg : ContDiffOn ℝ 1 g (closure Ω)) : C1Regular Ω g :=
  ⟨hg, je_bounded hΩ hg.continuousOn,
    je_bounded hΩ (hg.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)⟩
/-- Relative C² regularity gives all three finite suprema by compactness. -/
 lemma je_c2_reg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {g : E n → Y}
    (hg : ContDiffOn ℝ 2 g (closure Ω)) : C2Regular Ω g := by
  have h₁ : ContDiffOn ℝ 1 (dWithin Ω g) (closure Ω) :=
    hg.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hr := je_c1_reg hΩ h₁
  exact ⟨hg, je_bounded hΩ hg.continuousOn, hr.2.1, hr.2.2⟩
/-- Within first derivatives commute with subtraction on the closure. -/
 lemma je_deriv_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {f g : E n → Y}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hg : ContDiffOn ℝ 1 g (closure Ω))
    {x : E n} (hx : x ∈ closure Ω) :
    dWithin Ω (fun y => f y - g y) x = dWithin Ω f x - dWithin Ω g x :=
  fderivWithin_fun_sub (uniqueDiffOn_closure hΩ x hx)
    (hf.differentiableOn_one x hx) (hg.differentiableOn_one x hx)
/-- Equality on the closure gives identical concrete value suprema. -/
 lemma je_sup_congr {Y : Type*} [NormedAddCommGroup Y] {f g : E n → Y}
    (he : EqOn f g (closure Ω)) : supNorm Ω f = supNorm Ω g := by
  have h : normValues Ω f = normValues Ω g := by
    ext r
    simp only [normValues, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, by rw [he hx]⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, by rw [he hx]⟩
  exact congrArg sSup h
/-- For a first-order difference the derivative supremum is bounded by its C¹ norm. -/
 lemma je_c1_components {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E n → Y} (hf : C1Regular Ω f) :
    supNorm Ω f ≤ c1Norm Ω f ∧ supNorm Ω (dWithin Ω f) ≤ c1Norm Ω f :=
  ⟨le_add_of_nonneg_right (je_sup_nonneg hf.2.2),
    le_add_of_nonneg_left (je_sup_nonneg hf.2.1)⟩
/-- Real interpolation of two nonnegative upper bounds, valid also at zero. -/
 lemma je_mix {a b z q : ℝ} (hz : 0 ≤ z) (ha : z ≤ a) (hb : z ≤ b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    z ≤ a ^ (1 - q) * b ^ q := by
  have hq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  calc
    z = z ^ (1 - q) * z ^ q := by
      rw [← Real.rpow_add_of_nonneg hz hq hq0]
      have he : 1 - q + q = 1 := by ring
      rw [he, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hz ha hq)
      (Real.rpow_le_rpow hz hb hq0) (Real.rpow_nonneg hz _)
      (Real.rpow_nonneg (hz.trans ha) _)
/-- The coordinate box is an open set. -/
 lemma je_box_open (r : ℝ) : IsOpen (coordBox n r) := by
  have he : coordBox n r = ⋂ j : Fin n, {z : E n | |z j| < r} := by
    ext z
    simp [coordBox]
  rw [he]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
/-- Each chart model is convex. -/
 lemma je_model_convex {k : Fin n} (c : NormalChart Ω φ k) :
    Convex ℝ (chartModel c) := by
  cases hb : c.boundary
  · simpa [chartModel, hb] using (convex_univ : Convex ℝ (univ : Set (E n)))
  · have h : Convex ℝ
        ((PiLp.projₗ (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) 2 k) ⁻¹'
          Ici (0 : ℝ)) :=
      (convex_Ici (0 : ℝ)).linear_preimage _
    have hsimpa := h
    first
      | exact hsimpa
      | (have hsimpa := hsimpa; simp only [chartModel, hb, ↓reduceIte, modelHalfSpace] at hsimpa ⊢;
         exact hsimpa)
/-- A model point in a chart source represents a point of the closure. -/
 lemma je_of_model {k : Fin n} (c : NormalChart Ω φ k) {z : E n}
    (hz : z ∈ coordBox n c.radius) (hm : z ∈ chartModel c) :
    c.ofChart z ∈ closure Ω := by
  by_cases hb : c.boundary = true
  · have h0 : 0 ≤ z k := by simpa [chartModel, hb, modelHalfSpace] using hm
    rcases eq_or_lt_of_le h0 with he | he
    · exact frontier_subset_closure ((c.boundary_frontier hb z hz).2 he.symm)
    · exact subset_closure ((c.boundary_domain hb z hz).2 he)
  · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
    exact subset_closure (c.interior_domain hb' (c.maps_of hz))
/-- A physical point of the closure in a chart target has model coordinates. -/
 lemma je_to_model (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) {x : E n} (hx : x ∈ closure Ω) (ht : x ∈ c.target) :
    c.toChart x ∈ chartModel c := by
  by_cases hb : c.boundary = true
  · have hz := c.maps_to ht
    have hi := c.right_inv x ht
    have h0 : 0 ≤ (c.toChart x) k := by
      by_cases h : x ∈ Ω
      · have hp : c.ofChart (c.toChart x) ∈ Ω := hi.symm ▸ h
        exact ((c.boundary_domain hb _ hz).1 hp).le
      · have hf : x ∈ frontier Ω := by
          rw [frontier, hΩ.isOpen.interior_eq]
          exact ⟨hx, h⟩
        have hf' : c.ofChart (c.toChart x) ∈ frontier Ω := hi.symm ▸ hf
        exact ((c.boundary_frontier hb _ hz).1 hf').ge
    simpa [chartModel, hb, modelHalfSpace] using h0
  · have hb' : c.boundary = false := by cases h : c.boundary <;> simp_all
    simp [chartModel, hb']
/-- Small physical and coordinate balls lie inside a chart, with bounded chart jets. -/
 lemma je_chart_ball (hΩ : IsSmoothBoundedDomain Ω φ) (hn : 0 < n)
    (x : E n) (hx : x ∈ closure Ω) :
    ∃ (k : Fin n) (c : NormalChart Ω φ k) (r ρ A B : ℝ),
      0 < r ∧ 0 < ρ ∧ 0 ≤ A ∧ 0 ≤ B ∧
      x ∈ c.target ∧ c.ofChart 0 = x ∧ c.toChart x = 0 ∧
      Metric.ball 0 r ⊆ coordBox n c.radius ∧
      (∀ z ∈ Metric.ball 0 r, ‖fderiv ℝ c.ofChart z‖ ≤ A) ∧
      Metric.ball x ρ ⊆ c.target ∧
      MapsTo c.toChart (Metric.ball x ρ) (Metric.ball 0 r) ∧
      (∀ y ∈ Metric.ball x ρ, ‖fderiv ℝ c.toChart y‖ ≤ B) := by
  let k : Fin n := ⟨0, hn⟩
  have hex : ∃ c : NormalChart Ω φ k, c.ofChart 0 = x := by
    by_cases hi : x ∈ Ω
    · obtain ⟨c, _, hc⟩ := exists_interior_chart hΩ k hi
      exact ⟨c, hc⟩
    · have hf : x ∈ frontier Ω := by
        rw [frontier, hΩ.isOpen.interior_eq]
        exact ⟨hx, hi⟩
      obtain ⟨c, _, hc⟩ := exists_boundary_normal_chart hΩ k hf
      exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hex
  have hQ : IsOpen (coordBox n c.radius) := je_box_open c.radius
  have h0 : (0 : E n) ∈ coordBox n c.radius := by
    intro j
    simpa only [PiLp.zero_apply, abs_zero] using c.radius_pos
  have hxt : x ∈ c.target := hc ▸ c.maps_of h0
  have hxto : c.toChart x = 0 := by rw [← hc, c.left_inv 0 h0]
  let A := ‖fderiv ℝ c.ofChart 0‖ + 1
  let B := ‖fderiv ℝ c.toChart x‖ + 1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hDof : ContinuousAt (fderiv ℝ c.ofChart) 0 :=
    ((c.smooth_of.continuousOn_fderiv_of_isOpen hQ (by simp)) 0 h0).continuousAt
      (hQ.mem_nhds h0)
  have hAm : ∀ᶠ z in 𝓝 (0 : E n), ‖fderiv ℝ c.ofChart z‖ < A :=
    hDof.norm.eventually (gt_mem_nhds (by dsimp only [A]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ.mem_nhds h0) hAm)
  have hqr : Metric.ball 0 r ⊆ coordBox n c.radius := fun _ hz => (hball hz).1
  have hAr : ∀ z ∈ Metric.ball 0 r, ‖fderiv ℝ c.ofChart z‖ ≤ A :=
    fun z hz => (hball hz).2.le
  have hDto : ContinuousAt (fderiv ℝ c.toChart) x :=
    ((c.smooth_to.continuousOn_fderiv_of_isOpen c.target_open (by simp)) x hxt).continuousAt
      (c.target_open.mem_nhds hxt)
  have hBm : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ c.toChart y‖ < B :=
    hDto.norm.eventually (gt_mem_nhds (by dsimp only [B]; linarith))
  have hto : ContinuousAt c.toChart x :=
    (c.smooth_to.continuousOn x hxt).continuousAt (c.target_open.mem_nhds hxt)
  have hmap : ∀ᶠ y in 𝓝 x, c.toChart y ∈ Metric.ball 0 r := by
    apply hto.eventually
    rw [hxto]
    exact Metric.ball_mem_nhds 0 hr
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.target_open.mem_nhds hxt) (inter_mem hmap hBm))
  exact ⟨k, c, r, ρ, A, B, hr, hρ, hA, hB, hxt, hc, hxto, hqr, hAr,
    fun _ hy => (hρb hy).1, fun _ hy => (hρb hy).2.1, fun y hy => (hρb hy).2.2.le⟩
/-- Uniform derivative convergence and pointwise value convergence on a convex set
give the within derivative, including points on the boundary of that set. -/
 lemma je_convex_limit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set (E n)} (hS : Convex ℝ S)
    {F : ℕ → E n → Y} {D : ℕ → E n → E n →L[ℝ] Y}
    {g : E n → Y} {J : E n → E n →L[ℝ] Y}
    (hF : ∀ j, ∀ x ∈ S, HasFDerivWithinAt (F j) (D j x) S x)
    (hval : ∀ x ∈ S, Tendsto (fun j => F j x) atTop (𝓝 (g x)))
    (hJ : ContinuousOn J S)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ S, ‖D j x - J x‖ ≤ ε)
    {x : E n} (hx : x ∈ S) : HasFDerivWithinAt g (J x) S x := by
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousWithinAt_iff.mp (hJ x hx) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := hD (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hyb
  let T := S ∩ Metric.ball x δ
  have hxT : x ∈ T := ⟨hx, Metric.mem_ball_self hδ⟩
  have hyT : y ∈ T := ⟨hy, hyb⟩
  have hT : Convex ℝ T := hS.inter (convex_ball x δ)
  have hbound (j : ℕ) (hj : N ≤ j) (z : E n) (hz : z ∈ T) :
      ‖D j z - J x‖ ≤ ε := by
    have h := hcont hz.1 hz.2
    rw [dist_eq_norm] at h
    have he : D j z - J x = (D j z - J z) + (J z - J x) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (by linarith only [hN j hj z hz.1, h])
  have hb (j : ℕ) (hj : N ≤ j) :
      ‖F j y - F j x - J x (y - x)‖ ≤ ε * ‖y - x‖ :=
    hT.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hF j z hz.1).mono (fun _ hw => hw.1))
      (hbound j hj) hxT hyT
  change ‖g y - g x - J x (y - x)‖ ≤ ε * ‖y - x‖
  have hl : Tendsto (fun j => ‖F j y - F j x - J x (y - x)‖) atTop
      (𝓝 ‖g y - g x - J x (y - x)‖) :=
    (((hval y hy).sub (hval x hx)).sub tendsto_const_nhds).norm
  exact le_of_tendsto hl ((eventually_ge_atTop N).mono fun j hj => hb j hj)
/-- The same first-jet limit theorem on the smooth closure, by convex chart localization. -/
 lemma je_domain_limit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F : ℕ → E n → Y} {D : ℕ → E n → E n →L[ℝ] Y}
    {g : E n → Y} {J : E n → E n →L[ℝ] Y}
    (hF : ∀ j, ∀ x ∈ closure Ω, HasFDerivWithinAt (F j) (D j x) (closure Ω) x)
    (hval : ∀ x ∈ closure Ω, Tendsto (fun j => F j x) atTop (𝓝 (g x)))
    (hJ : ContinuousOn J (closure Ω))
    (hD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ closure Ω, ‖D j x - J x‖ ≤ ε)
    {x : E n} (hx : x ∈ closure Ω) : HasFDerivWithinAt g (J x) (closure Ω) x := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    apply hasFDerivWithinAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    apply Eventually.of_forall
    intro y
    have he : y = x := by
      ext i
      exact Fin.elim0 i
    subst y
    simp
  · obtain ⟨k, c, r, ρ, A, B, hr, hρ, hA, hB, hxt, hc, hxto, hqr, hAr,
      hρt, hmap, hBρ⟩ := je_chart_ball hΩ hn x hx
    let S := Metric.ball (0 : E n) r ∩ chartModel c
    have hS : Convex ℝ S := (convex_ball 0 r).inter (je_model_convex c)
    have hS0 : (0 : E n) ∈ S := by
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      simpa only [hxto] using je_to_model hΩ c hx hxt
    have hof : MapsTo c.ofChart S (closure Ω) :=
      fun _ hz => je_of_model c (hqr hz.1) hz.2
    have hQ : IsOpen (coordBox n c.radius) := je_box_open c.radius
    have hdof (z : E n) (hz : z ∈ Metric.ball 0 r) :
        HasFDerivAt c.ofChart (fderiv ℝ c.ofChart z) z :=
      ((c.smooth_of.contDiffAt (hQ.mem_nhds (hqr hz))).differentiableAt
        (by simp)).hasFDerivAt
    let F' : ℕ → E n → Y := fun j z => F j (c.ofChart z)
    let D' : ℕ → E n → E n →L[ℝ] Y := fun j z =>
      (D j (c.ofChart z)).comp (fderiv ℝ c.ofChart z)
    let g' := g ∘ c.ofChart
    let J' : E n → E n →L[ℝ] Y := fun z =>
      (J (c.ofChart z)).comp (fderiv ℝ c.ofChart z)
    have hF' (j : ℕ) (z : E n) (hz : z ∈ S) :
        HasFDerivWithinAt (F' j) (D' j z) S z :=
      (hF j (c.ofChart z) (hof hz)).comp z (hdof z hz.1).hasFDerivWithinAt hof
    have hv' (z : E n) (hz : z ∈ S) : Tendsto (fun j => F' j z) atTop (𝓝 (g' z)) :=
      hval _ (hof hz)
    have hJ' : ContinuousOn J' S :=
      (hJ.comp (c.smooth_of.continuousOn.mono (fun _ hz => hqr hz.1)) hof).clm_comp
        ((c.smooth_of.continuousOn_fderiv_of_isOpen hQ (by simp)).mono
          (fun _ hz => hqr hz.1))
    have hD' (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, ∀ z ∈ S,
        ‖D' j z - J' z‖ ≤ ε := by
      have hA1 : 0 < A + 1 := by linarith
      obtain ⟨N, hN⟩ := hD (ε / (A + 1)) (div_pos hε hA1)
      refine ⟨N, ?_⟩
      intro j hj z hz
      have he : D' j z - J' z =
          (D j (c.ofChart z) - J (c.ofChart z)).comp (fderiv ℝ c.ofChart z) := by
        ext v
        simp [D', J', ContinuousLinearMap.comp_apply]
      rw [he]
      calc
        _ ≤ ‖D j (c.ofChart z) - J (c.ofChart z)‖ * ‖fderiv ℝ c.ofChart z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (ε / (A + 1)) * A :=
          mul_le_mul (hN j hj _ (hof hz)) (hAr z hz.1) (norm_nonneg _)
            (div_nonneg hε.le hA1.le)
        _ ≤ (ε / (A + 1)) * (A + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hA1.le)
        _ = ε := by field_simp [hA1.ne']
    have hlim := je_convex_limit hS hF' hv' hJ' hD' hS0
    have hdto : HasFDerivAt c.toChart (fderiv ℝ c.toChart x) x :=
      ((c.smooth_to.contDiffAt (c.target_open.mem_nhds hxt)).differentiableAt
        (by simp)).hasFDerivAt
    have hdof' : HasFDerivAt c.ofChart (fderiv ℝ c.ofChart 0) (c.toChart x) := by
      rw [hxto]
      exact hdof 0 hS0.1
    have hinv : (fderiv ℝ c.ofChart 0).comp (fderiv ℝ c.toChart x) =
        ContinuousLinearMap.id ℝ (E n) := by
      have hh := hdof'.comp x hdto
      have hh' := hh.congr_of_eventuallyEq (f₁ := fun y : E n => y) (by
        filter_upwards [c.target_open.mem_nhds hxt] with y hy
        exact (c.right_inv y hy).symm)
      exact hh'.unique (hasFDerivAt_id x)
    let T := closure Ω ∩ Metric.ball x ρ
    have hxT : x ∈ T := ⟨hx, Metric.mem_ball_self hρ⟩
    have hmaps : MapsTo c.toChart T S :=
      fun _ hy => ⟨hmap hy.2, je_to_model hΩ c hy.1 (hρt hy.2)⟩
    have hlim' : HasFDerivWithinAt g' ((J x).comp (fderiv ℝ c.ofChart 0))
        S (c.toChart x) := by
      rw [hxto]
      simpa only [J', hc] using hlim
    have hh := hlim'.comp x hdto.hasFDerivWithinAt hmaps
    have he : ((J x).comp (fderiv ℝ c.ofChart 0)).comp (fderiv ℝ c.toChart x) = J x := by
      rw [ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.comp_id]
    have hEq : EqOn g (g' ∘ c.toChart) T := by
      intro y hy
      change g y = g (c.ofChart (c.toChart y))
      rw [c.right_inv y (hρt hy.2)]
    exact ((hh.congr_fderiv he).congr' hEq hxT).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x hρ)))
/-- The zero ambient representative for a general bounded continuous trace. -/
 def je_extend {Y : Type*} [NormedAddCommGroup Y]
    (g : BoundedContinuousFunction (↥(closure Ω)) Y) : E n → Y := by
  classical
  exact fun x => if hx : x ∈ closure Ω then g ⟨x, hx⟩ else 0
/-- Evaluation of the general representative on the closure. -/
 lemma je_extend_apply {Y : Type*} [NormedAddCommGroup Y]
    (g : BoundedContinuousFunction (↥(closure Ω)) Y) {x : E n} (hx : x ∈ closure Ω) :
    je_extend g x = g ⟨x, hx⟩ := by
  classical
  simp [je_extend, hx]
/-- The general representative is continuous on the closure. -/
 lemma je_extend_cont {Y : Type*} [NormedAddCommGroup Y]
    (g : BoundedContinuousFunction (↥(closure Ω)) Y) :
    ContinuousOn (je_extend g) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(closure Ω) => je_extend g x)
  have he : (fun x : ↥(closure Ω) => je_extend g x) = fun x => g x :=
    funext fun x => je_extend_apply g x.property
  rw [he]
  exact g.continuous
/-- A continuous bounded field determines a bounded continuous function. -/
 def je_pack {Y : Type*} [NormedAddCommGroup Y] (g : E n → Y)
    (hc : ContinuousOn g (closure Ω)) (hb : ValuesBounded Ω g) :
    BoundedContinuousFunction (↥(closure Ω)) Y :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g x)
    (continuousOn_iff_continuous_domRestrict.mp hc) (supNorm Ω g)
    (fun x => je_point hb x.property)
/-- The norm of the bounded trace equals the concrete value supremum. -/
 lemma je_bcf_sup {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (u : BoundedContinuousFunction (↥(closure Ω)) Y)
    (he : ∀ x : ↥(closure Ω), g x = u x) : supNorm Ω g = ‖u‖ := by
  obtain ⟨hb, hle⟩ := je_sup_from (Ω := Ω) (g := g) (norm_nonneg u)
    (fun x hx => by
      have h := he ⟨x, hx⟩
      change g x = u ⟨x, hx⟩ at h
      rw [h]
      exact BoundedContinuousFunction.norm_coe_le_norm u _)
  refine le_antisymm hle ?_
  apply (BoundedContinuousFunction.norm_le (je_sup_nonneg hb)).2
  intro x
  rw [← he x]
  exact je_point hb x.property
/-- A generic first-jet Cauchy sequence converges in the concrete first-jet norm. -/
 lemma je_first_complete {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (hΩ : IsSmoothBoundedDomain Ω φ) {F : ℕ → E n → Y}
    (hf : ∀ j, ContDiffOn ℝ 1 (F j) (closure Ω))
    (hC : CauchyFor (fun u v => c1Norm Ω (fun x => u x - v x)) F) :
    ∃ g : BoundedContinuousFunction (↥(closure Ω)) Y,
      C1Regular Ω (je_extend g) ∧
      ConvergesFor (fun u v => c1Norm Ω (fun x => u x - v x)) F (je_extend g) := by
  let V (j : ℕ) := je_pack (F j) (hf j).continuousOn (je_bounded hΩ (hf j).continuousOn)
  let D (j : ℕ) := je_pack (dWithin Ω (F j))
    ((hf j).continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)
    (je_c1_reg hΩ (hf j)).2.2
  have he (i j : ℕ) :
      c1Norm Ω (fun x => F i x - F j x) = ‖V i - V j‖ + ‖D i - D j‖ := by
    unfold c1Norm
    rw [je_bcf_sup (g := fun x => F i x - F j x) (V i - V j) (fun _ => rfl)]
    rw [je_bcf_sup (g := dWithin Ω (fun x => F i x - F j x)) (D i - D j)
      (fun x => je_deriv_sub hΩ (hf i) (hf j) x.property)]
  have hV : CauchySeq V := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    have h := hN i hi j hj
    change c1Norm Ω (fun x => F i x - F j x) < ε at h
    rw [he] at h
    linarith only [h, norm_nonneg (D i - D j)]
  have hD : CauchySeq D := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    rw [dist_eq_norm]
    have h := hN i hi j hj
    change c1Norm Ω (fun x => F i x - F j x) < ε at h
    rw [he] at h
    linarith only [h, norm_nonneg (V i - V j)]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hV
  obtain ⟨J, hJ⟩ := cauchySeq_tendsto_of_complete hD
  have hval (x : E n) (hx : x ∈ closure Ω) :
      Tendsto (fun j => F j x) atTop (𝓝 (je_extend g x)) := by
    rw [je_extend_apply g hx]
    exact ((BoundedContinuousFunction.lipschitz_eval_const ⟨x, hx⟩).continuous.tendsto
      g).comp hg
  have hd (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ closure Ω,
      ‖dWithin Ω (F j) x - je_extend J x‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hJ ε hε
    refine ⟨N, ?_⟩
    intro j hj x hx
    rw [je_extend_apply J hx]
    change ‖(D j - J) ⟨x, hx⟩‖ ≤ ε
    exact (BoundedContinuousFunction.norm_coe_le_norm (D j - J) _).trans
      (by simpa only [dist_eq_norm] using (hN j hj).le)
  have hder (x : E n) (hx : x ∈ closure Ω) :
      HasFDerivWithinAt (je_extend g) (je_extend J x) (closure Ω) x :=
    je_domain_limit hΩ (fun j y hy => ((hf j).differentiableOn_one y hy).hasFDerivWithinAt)
      hval (je_extend_cont J) hd hx
  have hderEq : EqOn (dWithin Ω (je_extend g)) (je_extend J) (closure Ω) :=
    fun x hx => (hder x hx).fderivWithin (uniqueDiffOn_closure hΩ x hx)
  have hcontD : ContinuousOn (dWithin Ω (je_extend g)) (closure Ω) :=
    (je_extend_cont J).congr hderEq
  have hreg : ContDiffOn ℝ 1 (je_extend g) (closure Ω) := by
    have h := contDiffOn_succ_of_fderivWithin (n := 0)
      (fun x hx => (hder x hx).differentiableWithinAt) (by simp)
      (contDiffOn_zero.mpr hcontD)
    simpa using h
  refine ⟨g, je_c1_reg hΩ hreg, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hJ (ε / 3) (by positivity)
  refine ⟨max N M, ?_⟩
  intro j hj
  have hv := hN j ((le_max_left N M).trans hj)
  have hd' := hM j ((le_max_right N M).trans hj)
  rw [dist_eq_norm] at hv hd'
  change c1Norm Ω (fun x => F j x - je_extend g x) < ε
  unfold c1Norm
  rw [je_bcf_sup (g := fun x => F j x - je_extend g x) (V j - g) (fun x => by
    change F j (x : E n) - je_extend g (x : E n) = F j (x : E n) - g x
    rw [je_extend_apply g x.property])]
  rw [je_bcf_sup (g := dWithin Ω (fun x => F j x - je_extend g x)) (D j - J)
    (fun x => by
      change dWithin Ω (fun y => F j y - je_extend g y) (x : E n) =
        dWithin Ω (F j) (x : E n) - J x
      have hJx : dWithin Ω (je_extend g) (x : E n) = J x :=
        (hderEq x.property).trans (je_extend_apply J x.property)
      rw [je_deriv_sub hΩ (hf j) hreg x.property, hJx])]
  linarith only [hv, hd', hε]
/-- The generic representative agrees with the original scalar representative. -/
 lemma je_extend_scalar (g : KFun Ω) : je_extend g = ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [je_extend, ambient, hx]
/-- A C¹ convergence bound implies pointwise value and derivative convergence. -/
 lemma je_first_point_limits {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {F : ℕ → E n → Y} {g : E n → Y}
    (hF : ∀ j, ContDiffOn ℝ 1 (F j) (closure Ω))
    (hg : ContDiffOn ℝ 1 g (closure Ω))
    (hlim : ConvergesFor (fun u v => c1Norm Ω (fun x => u x - v x)) F g)
    {x : E n} (hx : x ∈ closure Ω) :
    Tendsto (fun j => F j x) atTop (𝓝 (g x)) ∧
      Tendsto (fun j => dWithin Ω (F j) x) atTop (𝓝 (dWithin Ω g x)) := by
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hr := je_c1_reg hΩ ((hF j).sub hg)
    rw [dist_eq_norm]
    exact ((je_point hr.2.1 hx).trans (je_c1_components hr).1).trans_lt (hN j hj)
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hr := je_c1_reg hΩ ((hF j).sub hg)
    rw [dist_eq_norm, ← je_deriv_sub hΩ (hF j) hg hx]
    exact ((je_point hr.2.2 hx).trans (je_c1_components hr).2).trans_lt (hN j hj)
/-- A small chart neighborhood has a Lipschitz estimate for every first-order field. -/
 lemma je_local_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) (hn : 0 < n) (x : E n) (hx : x ∈ closure Ω) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 ≤ L ∧
      ∀ f : E n → Y, C1Regular Ω f →
        ∀ y ∈ closure Ω, ∀ z ∈ closure Ω,
          y ∈ Metric.ball x ρ → z ∈ Metric.ball x ρ →
            ‖f y - f z‖ ≤ L * supNorm Ω (dWithin Ω f) * ‖y - z‖ := by
  obtain ⟨k, c, r, ρ, A, B, hr, hρ, hA, hB, hxt, hc, hxto, hqr, hAr,
    hρt, hmap, hBρ⟩ := je_chart_ball hΩ hn x hx
  let S := Metric.ball (0 : E n) r ∩ chartModel c
  have hS : Convex ℝ S := (convex_ball 0 r).inter (je_model_convex c)
  have hof : MapsTo c.ofChart S (closure Ω) :=
    fun _ hz => je_of_model c (hqr hz.1) hz.2
  have hQ : IsOpen (coordBox n c.radius) := je_box_open c.radius
  refine ⟨ρ, A * B, hρ, mul_nonneg hA hB, ?_⟩
  intro f hf y hy z hz hyb hzb
  let M := supNorm Ω (dWithin Ω f)
  have hM : 0 ≤ M := je_sup_nonneg hf.2.2
  let F := f ∘ c.ofChart
  let D : E n → E n →L[ℝ] Y := fun u =>
    (dWithin Ω f (c.ofChart u)).comp (fderiv ℝ c.ofChart u)
  have hF (u : E n) (hu : u ∈ S) : HasFDerivWithinAt F (D u) S u := by
    have hdof : HasFDerivAt c.ofChart (fderiv ℝ c.ofChart u) u :=
      ((c.smooth_of.contDiffAt (hQ.mem_nhds (hqr hu.1))).differentiableAt
        (by simp)).hasFDerivAt
    exact (hf.1.differentiableOn_one _ (hof hu)).hasFDerivWithinAt.comp
      u hdof.hasFDerivWithinAt hof
  have hD (u : E n) (hu : u ∈ S) : ‖D u‖ ≤ M * A :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (je_point hf.2.2 (hof hu)) (hAr u hu.1) (norm_nonneg _) hM)
  have hyS : c.toChart y ∈ S := ⟨hmap hyb, je_to_model hΩ c hy (hρt hyb)⟩
  have hzS : c.toChart z ∈ S := ⟨hmap hzb, je_to_model hΩ c hz (hρt hzb)⟩
  have hloc := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hD hzS hyS
  have hloc' : ‖f y - f z‖ ≤ M * A * ‖c.toChart y - c.toChart z‖ := by
    simpa only [F, Function.comp_apply, c.right_inv y (hρt hyb),
      c.right_inv z (hρt hzb)] using hloc
  have hto : ‖c.toChart y - c.toChart z‖ ≤ B * ‖y - z‖ :=
    (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (c.smooth_to.contDiffAt
        (c.target_open.mem_nhds (hρt hu))).differentiableAt (by simp)) hBρ hzb hyb
  calc
    _ ≤ M * A * ‖c.toChart y - c.toChart z‖ := hloc'
    _ ≤ M * A * (B * ‖y - z‖) := mul_le_mul_of_nonneg_left hto (mul_nonneg hM hA)
    _ = _ := by dsimp only [M]; ring
/-- A finite cover and its Lebesgue number turn local chart bounds into one global
Lipschitz estimate. Distant pairs are controlled by the value norm. -/
 lemma je_global_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ f : E n → Y, C1Regular Ω f →
      ∀ y ∈ closure Ω, ∀ z ∈ closure Ω,
        ‖f y - f z‖ ≤ L * c1Norm Ω f * ‖y - z‖ := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    refine ⟨1, le_rfl, ?_⟩
    intro f hf y hy z hz
    have he : z = y := by
      ext i
      exact Fin.elim0 i
    subst z
    simp
  · have hloc (x : ↥(closure Ω)) := je_local_lip (Y := Y) hΩ hn x x.property
    choose ρ C hρ hC hlocal using hloc
    let U (x : ↥(closure Ω)) : Set (E n) := Metric.ball x (ρ x)
    have hU (x : ↥(closure Ω)) : IsOpen (U x) := Metric.isOpen_ball
    have hcover : closure Ω ⊆ ⋃ x, U x := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ ⟨x, hx⟩)⟩
    obtain ⟨s, hs⟩ := (compact_closure hΩ).elim_finite_subcover U hU hcover
    let V (i : ↥s) := U i.val
    have hV : closure Ω ⊆ ⋃ i : ↥s, V i := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨his, hix⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i, his⟩, hix⟩
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
      (compact_closure hΩ) (fun i : ↥s => hU i.val) hV
    let L := 1 + (∑ i ∈ s, C i) + 2 / δ
    have hsum : 0 ≤ ∑ i ∈ s, C i := Finset.sum_nonneg fun i _ => hC i
    have hdiv : 0 ≤ 2 / δ := div_nonneg (by norm_num) hδ.le
    have hL : 1 ≤ L := by dsimp only [L]; linarith
    have hCL (i : ↥s) : C i.val ≤ L := by
      have hi : C i.val ≤ ∑ j ∈ s, C j :=
        Finset.single_le_sum (fun j _ => hC j) i.property
      dsimp only [L]
      linarith
    refine ⟨L, hL, ?_⟩
    intro f hf y hy z hz
    have hN : 0 ≤ c1Norm Ω f :=
      add_nonneg (je_sup_nonneg hf.2.1) (je_sup_nonneg hf.2.2)
    by_cases hnear : ‖y - z‖ < δ
    · obtain ⟨i, hi⟩ := hball y hy
      have hyV := hi (Metric.mem_ball_self hδ)
      have hzV := hi (by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact hnear : z ∈ Metric.ball y δ)
      have h := hlocal i.val f hf y hy z hz hyV hzV
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (hCL i) (je_c1_components hf).2 (je_sup_nonneg hf.2.2)
          (zero_le_one.trans hL)) (norm_nonneg _))
    · have hfar : δ ≤ ‖y - z‖ := le_of_not_gt hnear
      have hdivL : 2 / δ ≤ L := by dsimp only [L]; linarith
      have htwo : 2 ≤ L * ‖y - z‖ := by
        calc
          2 = (2 / δ) * δ := by field_simp [hδ.ne']
          _ ≤ L * ‖y - z‖ := mul_le_mul hdivL hfar hδ.le (zero_le_one.trans hL)
      calc
        _ ≤ supNorm Ω f + supNorm Ω f :=
          (norm_sub_le _ _).trans (add_le_add (je_point hf.2.1 hy) (je_point hf.2.1 hz))
        _ = 2 * supNorm Ω f := by ring
        _ ≤ 2 * c1Norm Ω f :=
          mul_le_mul_of_nonneg_left (je_c1_components hf).1 (by norm_num)
        _ ≤ (L * ‖y - z‖) * c1Norm Ω f := mul_le_mul_of_nonneg_right htwo hN
        _ = _ := by ring
/-- Interpolating a value bound with the global first-jet Lipschitz bound gives
a Hölder norm estimate for general normed-space-valued fields. -/
 lemma je_c1_interpolate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ I : ℝ, 1 ≤ I ∧ ∀ f : E n → Y, C1Regular Ω f →
      HolderRegular Ω θ f ∧
        holderNorm Ω θ f ≤ I * (supNorm Ω f) ^ (1 - θ) * (c1Norm Ω f) ^ θ := by
  obtain ⟨L, hL, hlip⟩ := je_global_lip (Y := Y) hΩ
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨1 + 2 * L, by linarith, ?_⟩
  intro f hf
  let A := supNorm Ω f
  let B := c1Norm Ω f
  let P := A ^ (1 - θ) * B ^ θ
  have hA : 0 ≤ A := je_sup_nonneg hf.2.1
  have hAB : A ≤ B := (je_c1_components hf).1
  have hB : 0 ≤ B := hA.trans hAB
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hAP : A ≤ P := je_mix hA le_rfl hAB hθ.le hθ1.le
  have htwo : (2 : ℝ) ^ (1 - θ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hθ] : 1 - θ ≤ 1)
  have hLpow : L ^ θ ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hθ1.le
  have hd (x : E n) (hx : x ∈ closure Ω) (y : E n) (hy : y ∈ closure Ω) :
      ‖f x - f y‖ ≤ (2 * L * P) * ‖x - y‖ ^ θ := by
    have h₁ : ‖f x - f y‖ ≤ 2 * A := by
      have h := (norm_sub_le _ _).trans
        (add_le_add (je_point hf.2.1 hx) (je_point hf.2.1 hy))
      linarith only [h]
    have h₂ : ‖f x - f y‖ ≤ (L * B) * ‖x - y‖ := hlip f hf x hx y hy
    calc
      _ ≤ (2 * A) ^ (1 - θ) * ((L * B) * ‖x - y‖) ^ θ :=
        je_mix (norm_nonneg _) h₁ h₂ hθ.le hθ1.le
      _ = (2 : ℝ) ^ (1 - θ) * L ^ θ * P * ‖x - y‖ ^ θ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hA,
          Real.mul_rpow (mul_nonneg hL0 hB) (norm_nonneg _),
          Real.mul_rpow hL0 hB]
        dsimp only [P]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul htwo hLpow (Real.rpow_nonneg hL0 _) (by norm_num)) hP)
        (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hr, hb⟩ := je_holder_from hA (by positivity : 0 ≤ 2 * L * P)
    hf.1.continuousOn (fun x hx => je_point hf.2.1 hx) hd
  refine ⟨hr, hb.trans ?_⟩
  calc
    A + 2 * L * P ≤ P + 2 * L * P := by linarith only [hAP]
    _ = (1 + 2 * L) * A ^ (1 - θ) * B ^ θ := by dsimp only [P]; ring
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- Uniform convergence of first jets makes the `C¹` space complete. -/
theorem c1_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : ℕ → KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C1Regular Ω (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c1Norm Ω (ambient Ω (u - v))) f g := by
  let F : ℕ → E n → ℝ := fun j => ambient Ω (f j)
  have hC' : CauchyFor (fun u v => c1Norm Ω (fun x => u x - v x)) F := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have h := hN i hi j hj
    change c1Norm Ω (ambient Ω (f i - f j)) < ε at h
    rw [je_ambient_sub] at h
    exact h
  obtain ⟨g, hg, hlim⟩ := je_first_complete (F := F) hΩ (fun j => (hf j).1) hC'
  rw [je_extend_scalar] at hg hlim
  refine ⟨g, hg, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, ?_⟩
  intro j hj
  change c1Norm Ω (ambient Ω (f j - g)) < ε
  rw [je_ambient_sub]
  exact hN j hj
/-- Uniform convergence of second jets makes the `C²` space complete. -/
theorem c2_complete {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {f : ℕ → KFun Ω}
    (hf : ∀ j, C2Regular Ω (ambient Ω (f j)))
    (hC : CauchyFor
      (fun u v => c2Norm Ω (ambient Ω (u - v))) f) :
    ∃ g : KFun Ω, C2Regular Ω (ambient Ω g) ∧
      ConvergesFor
        (fun u v => c2Norm Ω (ambient Ω (u - v))) f g := by
  have h1 (j : ℕ) : C1Regular Ω (ambient Ω (f j)) :=
    ⟨(hf j).1.of_le (by norm_num), (hf j).2.1, (hf j).2.2.1⟩
  have hC1 : CauchyFor (fun u v => c1Norm Ω (ambient Ω (u - v))) f := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have hr := je_c2_reg hΩ (g := ambient Ω (f i - f j)) (by
      rw [je_ambient_sub]
      exact (hf i).1.sub (hf j).1 :
        ContDiffOn ℝ 2 (ambient Ω (f i - f j)) (closure Ω))
    exact (le_add_of_nonneg_right (je_sup_nonneg hr.2.2.2)).trans_lt (hN i hi j hj)
  obtain ⟨g, hg, hlim⟩ := c1_complete hΩ h1 hC1
  let D : ℕ → E n → E n →L[ℝ] ℝ := fun j => dWithin Ω (ambient Ω (f j))
  have hD (j : ℕ) : ContDiffOn ℝ 1 (D j) (closure Ω) :=
    (hf j).1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hC2 : CauchyFor (fun u v => c1Norm Ω (fun x => u x - v x)) D := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, ?_⟩
    intro i hi j hj
    have he1 : EqOn (dWithin Ω (ambient Ω (f i - f j)))
        (fun x => D i x - D j x) (closure Ω) := by
      intro x hx
      rw [je_ambient_sub]
      exact je_deriv_sub hΩ (h1 i).1 (h1 j).1 hx
    have he2 : EqOn (d2Within Ω (ambient Ω (f i - f j)))
        (dWithin Ω (fun x => D i x - D j x)) (closure Ω) :=
      fun x hx => fderivWithin_congr' (𝕜 := ℝ) he1 hx
    have h := hN i hi j hj
    change c2Norm Ω (ambient Ω (f i - f j)) < ε at h
    unfold c2Norm c1Norm at h
    rw [je_sup_congr he1, je_sup_congr he2] at h
    change c1Norm Ω (fun x => D i x - D j x) < ε
    unfold c1Norm
    linarith only [h, je_sup_nonneg (supNorm_ambient Ω (f i - f j)).1]
  obtain ⟨J, hJ, hlimJ⟩ := je_first_complete (F := D) hΩ hD hC2
  have hlim' : ConvergesFor (fun u v => c1Norm Ω (fun x => u x - v x))
      (fun j => ambient Ω (f j)) (ambient Ω g) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have h := hN j hj
    change c1Norm Ω (ambient Ω (f j - g)) < ε at h
    rw [je_ambient_sub] at h
    exact h
  have he : EqOn (dWithin Ω (ambient Ω g)) (je_extend J) (closure Ω) := by
    intro x hx
    have ha := (je_first_point_limits hΩ (fun j => (h1 j).1) hg.1 hlim' hx).2
    have hb := (je_first_point_limits hΩ hD hJ.1 hlimJ hx).1
    exact tendsto_nhds_unique ha hb
  have hder : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hJ.1.congr he
  have hg2 : ContDiffOn ℝ 2 (ambient Ω g) (closure Ω) := by
    have h := contDiffOn_succ_of_fderivWithin (n := 1) hg.1.differentiableOn_one
      (by simp) hder
    have hsimpa := h
    exact hsimpa
  refine ⟨g, je_c2_reg hΩ hg2, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := hlimJ (ε / 3) (by positivity)
  refine ⟨max N M, ?_⟩
  intro j hj
  have ha := hN j ((le_max_left N M).trans hj)
  have hb := hM j ((le_max_right N M).trans hj)
  have he1 : EqOn (dWithin Ω (ambient Ω (f j - g)))
      (fun x => D j x - je_extend J x) (closure Ω) := by
    intro x hx
    rw [je_ambient_sub, je_deriv_sub hΩ (h1 j).1 hg.1 hx, he hx]
  have he2 : EqOn (d2Within Ω (ambient Ω (f j - g)))
      (dWithin Ω (fun x => D j x - je_extend J x)) (closure Ω) :=
    fun x hx => fderivWithin_congr' (𝕜 := ℝ) he1 hx
  have hr := je_c1_reg hΩ ((hD j).sub hJ.1)
  have hb' := (je_c1_components hr).2.trans_lt hb
  change c2Norm Ω (ambient Ω (f j - g)) < ε
  unfold c2Norm
  rw [je_sup_congr he2]
  linarith only [ha, hb', hε]
/-- Forgetting second derivatives preserves regularity and decreases the norm. -/
theorem c2_controls_c1 {Ω : Set (E n)} {φ f : Scalar n}
    (_hΩ : IsSmoothBoundedDomain Ω φ) (hf : C2Regular Ω f) :
    C1Regular Ω f ∧ c1Norm Ω f ≤ c2Norm Ω f := by
  refine ⟨⟨hf.1.of_le (by norm_num), hf.2.1, hf.2.2.1⟩, ?_⟩
  exact le_add_of_nonneg_right (je_sup_nonneg hf.2.2.2)
/-- The homogeneous Neumann condition is closed in the first-jet norm. -/
theorem neumann_closed_c1 {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : ℕ → KFun Ω} {g : KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hg : C1Regular Ω (ambient Ω g))
    (hbc : ∀ j, NeumannBC Ω φ (ambient Ω (f j)))
    (hlim : ConvergesFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f g) :
    NeumannBC Ω φ (ambient Ω g) := by
  intro x hx
  have hx' := frontier_subset_closure hx
  have hlimD : Tendsto (fun j => dWithin Ω (ambient Ω (f j)) x)
      atTop (𝓝 (dWithin Ω (ambient Ω g) x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hr := je_c1_reg hΩ (g := ambient Ω (f j - g)) (by
      rw [je_ambient_sub]
      exact (hf j).1.sub hg.1 : ContDiffOn ℝ 1 (ambient Ω (f j - g)) (closure Ω))
    have he : dWithin Ω (ambient Ω (f j - g)) x =
        dWithin Ω (ambient Ω (f j)) x - dWithin Ω (ambient Ω g) x := by
      rw [je_ambient_sub]
      exact je_deriv_sub hΩ (hf j).1 hg.1 hx'
    rw [dist_eq_norm, ← he]
    exact ((je_point hr.2.2 hx').trans (je_c1_components hr).2).trans_lt (hN j hj)
  let L : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (gradient φ x)
  have h := (L.continuous.tendsto (dWithin Ω (ambient Ω g) x)).comp hlimD
  have he : (fun j => L (dWithin Ω (ambient Ω (f j)) x)) = fun _ : ℕ => (0 : ℝ) :=
    funext fun j => hbc j x hx
  change Tendsto (fun j => L (dWithin Ω (ambient Ω (f j)) x)) atTop
    (𝓝 (L (dWithin Ω (ambient Ω g) x))) at h
  rw [he] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
/-- Scaling only the distinguished normal coordinate. -/
noncomputable def normalScale (k : Fin n) (a : ℝ) (z : E n) : E n :=
  z + ((a - 1) * z k) • coordBasis n k
/-- The closed positive half of a closed coordinate box. -/
def closedHalfBox (k : Fin n) (R : ℝ) : Set (E n) :=
  closedCoordBox n R ∩ modelHalfSpace k
/-- Explicit order-two extension across the normal coordinate hyperplane. -/
noncomputable def secondOrderReflection (k : Fin n) (f : Scalar n) (z : E n) : ℝ :=
  if 0 ≤ z k then f z
  else
    6 * f (normalScale k (-1) z) -
      8 * f (normalScale k (-2) z) +
        3 * f (normalScale k (-3) z)
/-- First derivative Hölder bounds interpolate between first and second jets. -/
theorem c1Holder_interpolation {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : Scalar n, C2Regular Ω f →
        C1HolderRegular Ω θ f ∧
        c1HolderNorm Ω θ f ≤
          C * (c1Norm Ω f) ^ (1 - θ) * (c2Norm Ω f) ^ θ := by
  obtain ⟨I, hI, hi⟩ := je_c1_interpolate (Y := E n →L[ℝ] ℝ) hΩ hθ hθ1
  refine ⟨1 + I, by linarith, ?_⟩
  intro f hf
  have h1 : C1Regular Ω f := ⟨hf.1.of_le (by norm_num), hf.2.1, hf.2.2.1⟩
  have hder : C1Regular Ω (dWithin Ω f) :=
    ⟨hf.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num),
      hf.2.2.1, hf.2.2.2⟩
  obtain ⟨hr, hb⟩ := hi (dWithin Ω f) hder
  let A := c1Norm Ω f
  let B := c2Norm Ω f
  let P := A ^ (1 - θ) * B ^ θ
  have hA : 0 ≤ A := add_nonneg (je_sup_nonneg hf.2.1) (je_sup_nonneg hf.2.2.1)
  have hAB : A ≤ B := le_add_of_nonneg_right (je_sup_nonneg hf.2.2.2)
  have hB : 0 ≤ B := hA.trans hAB
  have hAP : A ≤ P := je_mix hA le_rfl hAB hθ.le hθ1.le
  have hv : supNorm Ω (dWithin Ω f) ≤ A := (je_c1_components h1).2
  have hd : c1Norm Ω (dWithin Ω f) ≤ B := by
    change supNorm Ω (dWithin Ω f) + supNorm Ω (d2Within Ω f) ≤
      supNorm Ω f + supNorm Ω (dWithin Ω f) + supNorm Ω (d2Within Ω f)
    linarith only [je_sup_nonneg hf.2.1]
  have hs : holderSeminorm Ω θ (dWithin Ω f) ≤ I * P := by
    calc
      _ ≤ holderNorm Ω θ (dWithin Ω f) := le_add_of_nonneg_left (je_sup_nonneg hr.2.1)
      _ ≤ I * (supNorm Ω (dWithin Ω f)) ^ (1 - θ) *
          (c1Norm Ω (dWithin Ω f)) ^ θ := hb
      _ ≤ I * A ^ (1 - θ) * B ^ θ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (je_sup_nonneg hder.2.1) hv (sub_nonneg.mpr hθ1.le))
            (zero_le_one.trans hI)
        · exact Real.rpow_le_rpow
            (add_nonneg (je_sup_nonneg hder.2.1) (je_sup_nonneg hder.2.2)) hd hθ.le
        · exact Real.rpow_nonneg
            (add_nonneg (je_sup_nonneg hder.2.1) (je_sup_nonneg hder.2.2)) θ
        · exact mul_nonneg (zero_le_one.trans hI) (Real.rpow_nonneg hA (1 - θ))
      _ = _ := by dsimp only [P]; ring
  refine ⟨⟨h1, hr.2.2⟩, ?_⟩
  change A + holderSeminorm Ω θ (dWithin Ω f) ≤ (1 + I) * A ^ (1 - θ) * B ^ θ
  calc
    _ ≤ P + I * P := add_le_add hAP hs
    _ = _ := by dsimp only [P]; ring
/-- The first-jet norm controls the value norm. -/
theorem c1_controls_values {Ω : Set (E n)} {f : Scalar n}
    (hf : C1Regular Ω f) : supNorm Ω f ≤ c1Norm Ω f := by
  exact (je_c1_components hf).1
/-- Forgetting first-derivative Hölder regularity decreases the norm. -/
theorem c1Holder_controls_c1 {Ω : Set (E n)} {θ : ℝ} {f : Scalar n}
    (hf : C1HolderRegular Ω θ f) :
    C1Regular Ω f ∧ c1Norm Ω f ≤ c1HolderNorm Ω θ f := by
  exact ⟨hf.1, le_add_of_nonneg_right (je_semi_nonneg hf.2)⟩
/-- Finite-chart interpolation from first jets to Hölder values. -/
theorem c1_to_holder_interpolation {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : Scalar n, C1Regular Ω f →
      HolderRegular Ω θ f ∧
      holderNorm Ω θ f ≤
        C * (supNorm Ω f) ^ (1 - θ) * (c1Norm Ω f) ^ θ := by
  exact je_c1_interpolate hΩ hθ hθ1
/-- Compactness and unique within derivatives supply the finite first-jet bounds. -/
theorem c1Regular_of_contDiffOn {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hf : ContDiffOn ℝ 1 f (closure Ω)) : C1Regular Ω f := by
  exact je_c1_reg hΩ hf
/-- Compactness supplies the finite second-jet bounds for classical closure data. -/
theorem c2Regular_of_contDiffOn {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hf : ContDiffOn ℝ 2 f (closure Ω)) : C2Regular Ω f := by
  exact je_c2_reg hΩ hf
end
end Chemotaxis.HigherDim.Existence
end


