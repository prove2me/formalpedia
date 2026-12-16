-- Prove2me | Definitions.hex_fa.hex_1b.Def_Chemotaxis_HigherDim_Existence_Picard
-- name    : Chemotaxis_HigherDim_Existence_Picard
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:17.718732+00:00
-- url     : https://prove2.me/theorems/fa1b439c-fffd-592b-ae67-8f29b817d8ac
-- title:
--   Weighted Picard iteration for the Neumann chemotaxis equation
-- statement:
--   Let $\Omega\subset\mathbb R^n$ be a smooth bounded domain with defining function $\phi$ and $n>0$. Fix a homogeneous Neumann heat evolution $S(t)$, the model parameters, $0<\tau\le1$, and $0<\delta\le M$. For initial data $f$ taking values in $[\delta,M]$ on $\overline\Omega$, the center is the trajectory $S(t)f$. The positive ball about this center uses radius $r=\delta/2$ in the trajectory metric, which controls uniform values on $[0,\tau]$ and spatial first derivatives weighted by $\sqrt t$ on $(0,\tau]$. The forcing estimates use the value band $[\delta/2,2M]$. For a trajectory $w$ in the positive ball, the prescribed Picard values are
--
--   $$
--   U_w(t)=S(t)f+\int_{(0,t)}S(t-s)\,\mathcal F(w(s))\,ds,\qquad 0\le t\le\tau,
--   $$
--
--   where $\mathcal F$ is the nonlinear forcing for the fixed model parameters. Every such trajectory has a Picard image in the weighted trajectory space with exactly these values. Its value path is continuous on $[0,\tau]$, its spatial first jet varies continuously at positive times, and its spatial derivative is bounded after multiplication by $\sqrt t$.
--
--   For a heat gradient bound $h$, coefficient magnitude bounds $b,d$, and coefficient Lipschitz bounds $\ell_b,\ell_d$ on the indicated band, the one-step displacement majorant and the one-step Lipschitz factor, respectively, are
--
--   $$
--   \begin{aligned}
--   \alpha(t)&=(2+\pi h)b(hM+r)\sqrt t+(1+2h)d\,t,\\
--   \beta(t)&=(2+\pi h)\bigl(b+\ell_b(hM+r)\bigr)\sqrt t+(1+2h)\ell_d\,t.
--   \end{aligned}
--   $$
--
--   An explicit positive local time is introduced from the band and estimate constants by taking a minimum that includes $1$ and the restriction from the square-root term in the displacement majorant. Auxiliary facts bound pointwise values and differences by suprema on $\overline\Omega$, establish linearity of representatives and first differentiation, and identify the spatial gradient with the first derivative under the Euclidean inner product without a dimension factor. For a positive spatially $C^1$ slice $u$ in the indicated band, the forcing is bounded by $b\sup_{x\in\overline\Omega}\|Du(x)\|+d$. The corresponding difference estimate separates derivative differences from value differences. Further auxiliary estimates give continuity and weighted control of the forcing and translate the value and derivative bounds for the Duhamel integral into trajectory distance bounds.
--
--   The Duhamel formula defines the values of a Picard step, and the weighted trajectory construction equips those values with compatible first derivatives. The displacement majorant controls membership in the positive ball at sufficiently short times, while the Lipschitz factor quantifies the contraction requirement.
-- source:
--   Chemotaxis/HigherDim/Existence/Picard.lean, lines 21-742, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4e.hex_39.Def_Chemotaxis_HigherDim_Existence_WeightedPaths
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}
/-- The upper bound for the distance from the heat center after one Picard step. -/
noncomputable def selfMapSize (CH : ℝ) (C : CoefficientBounds H P δ M)
    (t : ℝ) : ℝ :=
  (2 + Real.pi * CH) * C.B0 * (CH * M + δ / 2) * Real.sqrt t +
    (1 + 2 * CH) * C.C0 * t
/-- The Lipschitz factor for one Picard step. -/
noncomputable def contractionSize (CH : ℝ) (C : CoefficientBounds H P δ M)
    (t : ℝ) : ℝ :=
  (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + δ / 2)) * Real.sqrt t +
    (1 + 2 * CH) * C.LC * t
/-- An explicit positive time depending only on the band and coefficient constants. -/
noncomputable def chosenLocalTime (CH : ℝ) (C : CoefficientBounds H P δ M) : ℝ :=
  let r := δ / 2
  let A := (2 + Real.pi * CH) * C.B0 * (CH * M + r)
  let D := (1 + 2 * CH) * C.C0
  let E := (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + r))
  let F := (1 + 2 * CH) * C.LC
  min 1 (min ((r / (2 * (A + 1))) ^ 2)
    (min (r / (2 * (D + 1)))
      (min ((1 / (4 * (E + 1))) ^ 2) (1 / (4 * (F + 1))))))
/-- The actual Picard value formula, before packaging its derivative graph. -/
noncomputable def picardValues (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (w : WeightedSpace Ω τ) (t : ℝ) : KFun Ω :=
  H.op t f +
    ∫ s in Ioo (0 : ℝ) t, H.op (t - s) (nonlinearForcing H P (weightedEval w s))
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}
open InnerProductSpace
open scoped BigOperators
/-- A finite concrete supremum bounds each pointwise norm on the closure. -/
 lemma pc_point_sup {Y : Type*} [NormedAddCommGroup Y] {F : E n → Y}
    (hF : ValuesBounded Ω F) {x : E n} (hx : x ∈ closure Ω) :
    ‖F x‖ ≤ supNorm Ω F :=
  le_csSup hF (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)
/-- Finite concrete suprema are nonnegative because zero is included. -/
 lemma pc_sup_nonneg_from_8ec3f30ef1 {Y : Type*} [NormedAddCommGroup Y] {F : E n → Y}
    (hF : ValuesBounded Ω F) : 0 ≤ supNorm Ω F :=
  le_csSup hF (Set.mem_insert 0 _)
/-- The pointwise difference of two bounded fields is bounded by its concrete supremum. -/
 lemma pc_point_sub_sup {Y : Type*} [NormedAddCommGroup Y] {F G : E n → Y}
    (hF : ValuesBounded Ω F) (hG : ValuesBounded Ω G) {x : E n}
    (hx : x ∈ closure Ω) :
    ‖F x - G x‖ ≤ supNorm Ω (fun y => F y - G y) := by
  have hb : ValuesBounded Ω (fun y => F y - G y) := by
    refine ⟨supNorm Ω F + supNorm Ω G, ?_⟩
    intro r hr
    change r ∈ insert 0 {q | ∃ y ∈ closure Ω, q = ‖F y - G y‖} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact add_nonneg (_root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hF) (_root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hG)
    · obtain ⟨y, hy, rfl⟩ := he
      exact (norm_sub_le _ _).trans
        (add_le_add (pc_point_sup hF hy) (pc_point_sup hG hy))
  exact pc_point_sup hb hx
/-- The zero extension of the difference is the difference of the zero extensions. -/
 lemma pc_ambient_sub_from_8ec3f30ef1 (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]
/-- The zero extension of a sum is the sum of the zero extensions. -/
 lemma pc_ambient_add (f g : KFun Ω) :
    ambient Ω (f + g) = ambient Ω f + ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]
/-- Differences of classical first-order slices remain classical. -/
 lemma pc_c1_sub (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) (hg : C1Regular Ω (ambient Ω g)) :
    C1Regular Ω (ambient Ω (f - g)) := by
  apply c1Regular_of_contDiffOn hΩ
  rw [_root_.Chemotaxis.HigherDim.Existence.pc_ambient_sub_from_8ec3f30ef1]
  exact hf.1.sub hg.1
/-- The first derivative of a difference is the difference of the first derivatives. -/
 lemma pc_deriv_sub (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) (hg : C1Regular Ω (ambient Ω g))
    {x : E n} (hx : x ∈ closure Ω) :
    dWithin Ω (ambient Ω (f - g)) x =
      dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x := by
  rw [_root_.Chemotaxis.HigherDim.Existence.pc_ambient_sub_from_8ec3f30ef1]
  exact fderivWithin_sub (uniqueDiffOn_closure hΩ x hx)
    (hf.1.differentiableOn_one x hx) (hg.1.differentiableOn_one x hx)
/-- Each of the two first-jet components is bounded by the full first-jet norm. -/
 lemma pc_c1_components {f : KFun Ω}
    (hf : C1Regular Ω (ambient Ω f)) :
    ‖f‖ ≤ c1Norm Ω (ambient Ω f) ∧
      supNorm Ω (dWithin Ω (ambient Ω f)) ≤ c1Norm Ω (ambient Ω f) := by
  unfold c1Norm
  rw [(supNorm_ambient Ω f).2]
  exact ⟨le_add_of_nonneg_right (_root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hf.2.2),
    le_add_of_nonneg_left (norm_nonneg _)⟩
/-- The within gradient represents the within derivative exactly, with no dimension factor. -/
 lemma pc_inner_grad (f : Scalar n) (x v : E n) :
    inner ℝ v (gradWithin Ω f x) = dWithin Ω f x v := by
  classical
  let L := dWithin Ω f x
  let u := (InnerProductSpace.toDual ℝ (E n)).symm L
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb (i : Fin n) : inner ℝ (b i) u = L (b i) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have he : gradWithin Ω f x = u := by
    unfold gradWithin
    calc
      _ = ∑ i : Fin n, L (b i) • b i := by
        simp only [L, b, EuclideanSpace.basisFun_apply, basisVector]
      _ = ∑ i : Fin n, inner ℝ (b i) u • b i := by simp only [hb]
      _ = u := b.sum_repr' u
  rw [he, real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply
/-- The nonlinear forcing uses exactly the coefficient and first derivative budgets. -/
 lemma pc_forcing_bound (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : PositiveC1Slice f)
    (hband : InValueBand (δ / 2) (2 * M) f) :
    ‖nonlinearForcing H P f‖ ≤
      C.B0 * supNorm Ω (dWithin Ω (ambient Ω f)) + C.C0 := by
  obtain ⟨hB, hC, _, _⟩ := C.nonneg
  have hD := _root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hf.1.2.2
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have h := C.bounds f hband
  have hBf := (pc_point_sup h.1 x.2).trans h.2.2.1
  have hCf := (pc_point_sup h.2.1 x.2).trans h.2.2.2
  have hDf := pc_point_sup hf.1.2.2 x.2
  rw [nonlinearForcing_apply hn hΩ H P hf x, rawNonlinearForcing, pc_inner_grad]
  calc
    _ ≤ ‖dWithin Ω (ambient Ω f) x (driftValue H P f x)‖ +
        ‖reactionValue H P f x‖ := norm_add_le _ _
    _ ≤ _ := by
      have he := (dWithin Ω (ambient Ω f) x).le_opNorm (driftValue H P f x)
      have hh := he.trans (mul_le_mul hDf hBf (norm_nonneg _) hD)
      rw [mul_comm] at hh
      exact add_le_add hh hCf
/-- The forcing difference separates the derivative difference from the value difference. -/
 lemma pc_forcing_sub_bound (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (C : CoefficientBounds H P δ M)
    {f g : KFun Ω} (hf : PositiveC1Slice f) (hg : PositiveC1Slice g)
    (hfB : InValueBand (δ / 2) (2 * M) f) (hgB : InValueBand (δ / 2) (2 * M) g) :
    ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
      C.B0 * supNorm Ω (dWithin Ω (ambient Ω (f - g))) +
        (C.LB * ‖f - g‖) * supNorm Ω (dWithin Ω (ambient Ω g)) +
        C.LC * ‖f - g‖ := by
  obtain ⟨hB, _, hLB, hLC⟩ := C.nonneg
  have hr := pc_c1_sub hΩ hf.1 hg.1
  have hJ := _root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hr.2.2
  have hG := _root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hg.1.2.2
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hcf := C.bounds f hfB
  have hcg := C.bounds g hgB
  have hdiff := C.differences f g hfB hgB
  let Df := dWithin Ω (ambient Ω f) x
  let Dg := dWithin Ω (ambient Ω g) x
  let Bf := driftValue H P f x
  let Bg := driftValue H P g x
  let Rf := reactionValue H P f x
  let Rg := reactionValue H P g x
  have hBf : ‖Bf‖ ≤ C.B0 := (pc_point_sup hcf.1 x.2).trans hcf.2.2.1
  have hBd : ‖Bf - Bg‖ ≤ C.LB * ‖f - g‖ :=
    (pc_point_sub_sup hcf.1 hcg.1 x.2).trans hdiff.1
  have hRd : ‖Rf - Rg‖ ≤ C.LC * ‖f - g‖ :=
    (pc_point_sub_sup hcf.2.1 hcg.2.1 x.2).trans hdiff.2
  have hDg : ‖Dg‖ ≤ supNorm Ω (dWithin Ω (ambient Ω g)) :=
    pc_point_sup hg.1.2.2 x.2
  have hDd : ‖Df - Dg‖ ≤ supNorm Ω (dWithin Ω (ambient Ω (f - g))) := by
    change ‖dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x‖ ≤ _
    rw [← pc_deriv_sub hΩ hf.1 hg.1 x.2]
    exact pc_point_sup hr.2.2 x.2
  change ‖nonlinearForcing H P f x - nonlinearForcing H P g x‖ ≤ _
  rw [nonlinearForcing_apply hn hΩ H P hf x, nonlinearForcing_apply hn hΩ H P hg x]
  simp only [rawNonlinearForcing, pc_inner_grad]
  change ‖Df Bf + Rf - (Dg Bg + Rg)‖ ≤ _
  have he : Df Bf + Rf - (Dg Bg + Rg) =
      (Df - Dg) Bf + Dg (Bf - Bg) + (Rf - Rg) := by
    rw [_root_.sub_apply, map_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖(Df - Dg) Bf‖ + ‖Dg (Bf - Bg)‖ + ‖Rf - Rg‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ supNorm Ω (dWithin Ω (ambient Ω (f - g))) * C.B0 +
        supNorm Ω (dWithin Ω (ambient Ω g)) * (C.LB * ‖f - g‖) +
        C.LC * ‖f - g‖ :=
      add_le_add (add_le_add
        (((Df - Dg).le_opNorm Bf).trans (mul_le_mul hDd hBf (norm_nonneg _) hJ))
        ((Dg.le_opNorm (Bf - Bg)).trans (mul_le_mul hDg hBd (norm_nonneg _) hG))) hRd
    _ = _ := by ring
/-- Removing the positive square-root time weight gives the inverse-square-root profile. -/
 lemma pc_unweight_from_8ec3f30ef1 {t x A : ℝ} (ht : 0 < t)
    (h : Real.sqrt t * x ≤ A) : x ≤ A * t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr (by simpa only [mul_comm] using h)
/-- The positive ball gives continuous forcing and the sharp weighted majorant. -/
 lemma pc_forcing_data (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) (hδM : δ ≤ M) {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) (w : PositiveBall c f δ) :
    ContinuousOn (fun t => nonlinearForcing H P (weightedEval w.val t)) (Ioc 0 τ) ∧
      ∀ t ∈ Ioc 0 τ, ‖nonlinearForcing H P (weightedEval w.val t)‖ ≤
        (C.B0 * (CH * M + δ / 2)) * t ^ (-(1 / 2 : ℝ)) + C.C0 := by
  obtain ⟨hB, _, hLB, hLC⟩ := C.nonneg
  obtain ⟨hband, hgrad⟩ := positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc w
  have hreg := (weighted_regular hΩ w.val).2
  have hb (t : ℝ) (ht : t ∈ Ioc 0 τ) :
      InValueBand (δ / 2) (2 * M) (weightedEval w.val t) :=
    hband t ⟨ht.1.le, ht.2⟩
  have hslice (t : ℝ) (ht : t ∈ Ioc 0 τ) : PositiveC1Slice (weightedEval w.val t) :=
    ⟨hreg.1 t ht, fun x => (by linarith only [hδ] : 0 < δ / 2).trans_le
      ((hb t ht x).1)⟩
  constructor
  · intro t ht
    let G := supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t)))
    let L := C.B0 + C.LB * G + C.LC
    have hG : 0 ≤ G := _root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 (hslice t ht).1.2.2
    have hlim : Tendsto (fun s => L *
        c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t)))
        (𝓝[Ioc 0 τ] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (hreg.2 t ht)
    change Tendsto (fun s => nonlinearForcing H P (weightedEval w.val s))
      (𝓝[Ioc 0 τ] t) (𝓝 (nonlinearForcing H P (weightedEval w.val t)))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hD := pc_c1_components (pc_c1_sub hΩ (hslice s hs).1 (hslice t ht).1)
    have hF := pc_forcing_sub_bound hn hΩ H P C (hslice s hs) (hslice t ht)
      (hb s hs) (hb t ht)
    refine hF.trans ?_
    calc
      _ ≤ C.B0 * c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t)) +
          (C.LB * c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t))) *
            G + C.LC * c1Norm Ω (ambient Ω (weightedEval w.val s - weightedEval w.val t)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hD.2 hB)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD.1 hLB) hG))
          (mul_le_mul_of_nonneg_left hD.1 hLC)
      _ = _ := by dsimp only [L]; ring
  · intro t ht
    calc
      _ ≤ C.B0 * supNorm Ω (dWithin Ω (ambient Ω (weightedEval w.val t))) + C.C0 :=
        pc_forcing_bound hn hΩ H P C (hslice t ht) (hb t ht)
      _ ≤ C.B0 * ((CH * M + δ / 2) * t ^ (-(1 / 2 : ℝ))) + C.C0 :=
        add_le_add (mul_le_mul_of_nonneg_left (_root_.Chemotaxis.HigherDim.Existence.pc_unweight_from_8ec3f30ef1 ht.1 (hgrad t ht)) hB)
          le_rfl
      _ = _ := by ring
/-- Evaluation of a graph element at an actual closed-interval time. -/
 lemma pc_eval (w : WeightedSpace Ω τ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    weightedEval w t = w.val.1 ⟨t, ht⟩ := by
  classical
  rw [weightedEval, dif_pos ht]
/-- A continuous value path with continuous first jets and a bounded weighted derivative
has a representative in the concrete compatible Banach product. -/
 lemma pc_pack (hΩ : IsSmoothBoundedDomain Ω φ) (U : ℝ → KFun Ω)
    (hU : ContinuousOn U (Icc 0 τ))
    (hreg : C1TimeContinuous Ω (Ioc 0 τ) U) {A : ℝ} (_hA : 0 ≤ A)
    (hbound : ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ A) :
    ∃ w : WeightedSpace Ω τ, ∀ t ∈ Icc 0 τ, weightedEval w t = U t := by
  let : CompactSpace (↥(Icc (0 : ℝ) τ)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let V : BoundedContinuousFunction (↥(Icc (0 : ℝ) τ)) (KFun Ω) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => U t, continuousOn_iff_continuous_domRestrict.mp hU⟩
  let J : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => dWithin Ω (ambient Ω (U t)) x)
      (continuousOn_iff_continuous_domRestrict.mp
        ((hreg.1 t t.2).1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl))
      (supNorm Ω (dWithin Ω (ambient Ω (U t))))
      (fun x => pc_point_sup (hreg.1 t t.2).2.2 x.2)
  have hJnorm (t : ↥(Ioc (0 : ℝ) τ)) :
      ‖J t‖ ≤ supNorm Ω (dWithin Ω (ambient Ω (U t))) :=
    (BoundedContinuousFunction.norm_le (_root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 (hreg.1 t t.2).2.2)).2
      (fun x => pc_point_sup (hreg.1 t t.2).2.2 x.2)
  have hJdist (s t : ↥(Ioc (0 : ℝ) τ)) :
      dist (J s) (J t) ≤ c1Norm Ω (ambient Ω (U s - U t)) := by
    have hr := pc_c1_sub hΩ (hreg.1 s s.2) (hreg.1 t t.2)
    have hnorm := pc_c1_components hr
    apply (BoundedContinuousFunction.dist_le ((norm_nonneg _).trans hnorm.1)).2
    intro x
    rw [dist_eq_norm]
    change ‖dWithin Ω (ambient Ω (U s)) x - dWithin Ω (ambient Ω (U t)) x‖ ≤ _
    rw [← pc_deriv_sub hΩ (hreg.1 s s.2) (hreg.1 t t.2) x.2]
    exact (pc_point_sup hr.2.2 x.2).trans hnorm.2
  have hJc : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro t
    change Tendsto J (𝓝 t) (𝓝 (J t))
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim : Tendsto (fun s : ↥(Ioc (0 : ℝ) τ) =>
        c1Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) :=
      (tendsto_nhdsWithin_iff_subtype t.2 _ _).mp (hreg.2 t t.2)
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun s => hJdist s t) hlim
  let G : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t => Real.sqrt (t : ℝ) • J t
  have hGc : Continuous G := (Real.continuous_sqrt.comp continuous_subtype_val).smul hJc
  have hGn (t : ↥(Ioc (0 : ℝ) τ)) : ‖G t‖ ≤ A := by
    change ‖Real.sqrt (t : ℝ) • J t‖ ≤ A
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hJnorm t) (Real.sqrt_nonneg _)).trans
      (hbound t t.2)
  let p : WeightedRaw Ω τ :=
    (V, BoundedContinuousFunction.ofNormedAddCommGroup G hGc A hGn)
  have hp : WeightedCompatible Ω τ p := by
    intro t x
    change HasFDerivWithinAt (ambient Ω (U t))
      ((Real.sqrt (t : ℝ))⁻¹ •
        (Real.sqrt (t : ℝ) • dWithin Ω (ambient Ω (U t)) x)) (closure Ω) x
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 t.2.1).ne', one_smul]
    exact ((hreg.1 t t.2).1.differentiableOn_one x x.2).hasFDerivWithinAt
  refine ⟨⟨p, hp⟩, ?_⟩
  intro t ht
  rw [pc_eval _ ht]
  rfl
/-- Addition of compatible pairs represents addition of their value paths. -/
 lemma pc_weighted_add (w z : WeightedSpace Ω τ) :
    ∃ W : WeightedSpace Ω τ, ∀ t ∈ Icc 0 τ,
      weightedEval W t = weightedEval w t + weightedEval z t := by
  let p : WeightedRaw Ω τ := (w.val.1 + z.val.1, w.val.2 + z.val.2)
  have hp : WeightedCompatible Ω τ p := by
    intro t x
    let s : ↥(Icc (0 : ℝ) τ) := ⟨t, t.2.1.le, t.2.2⟩
    change HasFDerivWithinAt (ambient Ω (w.val.1 s + z.val.1 s))
      ((Real.sqrt (t : ℝ))⁻¹ • (w.val.2 t x + z.val.2 t x)) (closure Ω) x
    rw [pc_ambient_add, smul_add]
    exact (w.property t x).add (z.property t x)
  refine ⟨⟨p, hp⟩, ?_⟩
  intro t ht
  rw [pc_eval _ ht, pc_eval w ht, pc_eval z ht]
  rfl
/-- Conversely, bounds on values and weighted derivative differences bound the actual
product metric; this uses uniqueness of the within derivative in the compatible graph. -/
 lemma pc_distance_upper (hΩ : IsSmoothBoundedDomain Ω φ)
    (w z : WeightedSpace Ω τ) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ t ∈ Icc 0 τ, ‖weightedEval w t - weightedEval z t‖ ≤ K)
    (hd : ∀ t ∈ Ioc 0 τ, Real.sqrt t *
      supNorm Ω (dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t))) ≤ K) :
    dist w z ≤ K := by
  change dist w.val z.val ≤ K
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · apply (BoundedContinuousFunction.dist_le hK).2
    intro t
    rw [dist_eq_norm]
    simpa only [pc_eval w t.2, pc_eval z t.2] using hv t t.2
  · apply (BoundedContinuousFunction.dist_le hK).2
    intro t
    apply (BoundedContinuousFunction.dist_le hK).2
    intro x
    rw [dist_eq_norm]
    have hw := (weighted_regular hΩ w).2.1 t t.2
    have hz := (weighted_regular hΩ z).2.1 t t.2
    have hreg := pc_c1_sub hΩ hw hz
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) τ := ⟨t.2.1.le, t.2.2⟩
    have hu := uniqueDiffOn_closure hΩ x x.2
    have hwt : dWithin Ω (ambient Ω (weightedEval w t)) x =
        (Real.sqrt (t : ℝ))⁻¹ • w.val.2 t x := by
      rw [pc_eval w ht]
      exact (w.property t x).fderivWithin hu
    have hzt : dWithin Ω (ambient Ω (weightedEval z t)) x =
        (Real.sqrt (t : ℝ))⁻¹ • z.val.2 t x := by
      rw [pc_eval z ht]
      exact (z.property t x).fderivWithin hu
    have hs : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.2 t.2.1).ne'
    have he : Real.sqrt (t : ℝ) •
        dWithin Ω (ambient Ω (weightedEval w t - weightedEval z t)) x =
          w.val.2 t x - z.val.2 t x := by
      rw [pc_deriv_sub hΩ hw hz x.2, hwt, hzt]
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul]
    change ‖w.val.2 t x - z.val.2 t x‖ ≤ K
    rw [← he, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (pc_point_sup hreg.2.2 x.2)
      (Real.sqrt_nonneg _)).trans (hd t t.2)
/-- The two Duhamel bounds imply a distance estimate for any two compatible
representatives whose difference is the Duhamel integral. -/
 lemma pc_duhamel_distance (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {CH A B : ℝ} (hCH : HeatGradientBound H CH) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F : ℝ → KFun Ω} (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ t ∈ Ioc 0 τ, ‖F t‖ ≤ A * t ^ (-(1 / 2 : ℝ)) + B)
    (w z : WeightedSpace Ω τ)
    (he : ∀ t ∈ Icc 0 τ, weightedEval w t - weightedEval z t = duhamelFrom H 0 F t) :
    dist w z ≤ (2 + Real.pi * CH) * A * Real.sqrt τ + (1 + 2 * CH) * B * τ := by
  have hCH0 := hCH.1
  have h := duhamel_weighted_bounds hn hΩ H hτ hτ1 hA hB hCH0 hCH.2 hFc hF
  let L := 2 * A * Real.sqrt τ + B * τ
  let R := Real.pi * CH * A * Real.sqrt τ + 2 * CH * B * τ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsum : (2 + Real.pi * CH) * A * Real.sqrt τ + (1 + 2 * CH) * B * τ =
      L + R := by dsimp [L, R]; ring
  rw [hsum]
  apply pc_distance_upper hΩ w z (add_nonneg hL hR)
  · intro t ht
    rw [he t ht]
    rcases eq_or_lt_of_le ht.1 with hz | hp
    · subst t
      simpa [duhamelFrom] using add_nonneg hL hR
    · calc
        _ ≤ 2 * A * Real.sqrt t + B * t := (h t ⟨hp, ht.2⟩).1
        _ ≤ L := add_le_add
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity))
          (mul_le_mul_of_nonneg_left ht.2 hB)
        _ ≤ L + R := le_add_of_nonneg_right hR
  · intro t ht
    rw [he t ⟨ht.1.le, ht.2⟩]
    calc
      _ ≤ Real.pi * CH * A * Real.sqrt t + 2 * CH * B * t := (h t ht).2
      _ ≤ R := add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity))
        (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      _ ≤ L + R := le_add_of_nonneg_left hL
/-- H04 makes the Picard formula an actual weighted trajectory on the positive ball. -/
theorem exists_picard_lift (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    ∃ W : WeightedSpace Ω τ,
      ∀ t ∈ Icc 0 τ, weightedEval W t = picardValues H P f w.val t := by
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval w.val t)
  let A := C.B0 * (CH * M + δ / 2)
  have hCH0 := hCH.1
  have hM : 0 ≤ M := hδ.le.trans hδM
  have hB := C.nonneg.1
  have hC := C.nonneg.2.1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hFc, hF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w
  obtain ⟨_, hUc, _, hreg, _⟩ := duhamel_weighted_regular hn hΩ H hτ hτ1
    hA hC hFc hF
  have hbounds := duhamel_weighted_bounds hn hΩ H hτ hτ1 hA hC hCH0 hCH.2 hFc hF
  let K := Real.pi * CH * A * Real.sqrt τ + 2 * CH * C.C0 * τ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hk : ∀ t ∈ Ioc 0 τ, Real.sqrt t *
      supNorm Ω (dWithin Ω (ambient Ω (duhamelFrom H 0 F t))) ≤ K := by
    intro t ht
    exact (hbounds t ht).2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity))
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  obtain ⟨v, hv⟩ := pc_pack hΩ (duhamelFrom H 0 F) hUc hreg hK hk
  obtain ⟨W, hW⟩ := pc_weighted_add c v
  refine ⟨W, ?_⟩
  intro t ht
  rw [hW t ht, hc t ht, hv t ht]
  rfl
/-- The derivative-graph representative of the explicitly prescribed Picard formula. -/
noncomputable def picardLift (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) : WeightedSpace Ω τ :=
  Classical.choose (exists_picard_lift hn hΩ H P hτ hτ1 hδ hδM hf hc w)
/-- The selected lift has the exact displayed values at every closed-interval time. -/
theorem picardLift_values (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    ∀ t ∈ Icc 0 τ,
      weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) t =
        picardValues H P f w.val t := by
  exact Classical.choose_spec (exists_picard_lift hn hΩ H P hτ hτ1 hδ hδM hf hc w)
/-- N06: the quantitative self-map estimate in the actual weighted metric. -/
theorem picard_self_map_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) c ≤
      selfMapSize CH C τ := by
  obtain ⟨hFc, hF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w
  let F : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval w.val t)
  let A := C.B0 * (CH * M + δ / 2)
  have hB := C.nonneg.1
  have hC := C.nonneg.2.1
  have hCH0 := hCH.1
  have hM : 0 ≤ M := hδ.le.trans hδM
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have he : ∀ t ∈ Icc 0 τ,
      weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) t -
        weightedEval c t = duhamelFrom H 0 F t := by
    intro t ht
    rw [picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w t ht, hc t ht]
    change H.op t f + duhamelFrom H 0 F t - H.op t f = _
    abel
  simpa only [selfMapSize, A, mul_assoc] using
    (pc_duhamel_distance hn hΩ H hτ hτ1 hCH hA hC hFc hF _ _ he)
/-- The small self-map bound places the prescribed Picard lift back in the ball. -/
theorem picardLift_mem (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) (hsmall : selfMapSize CH C τ ≤ δ / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w : PositiveBall c f δ) :
    picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w ∈ positiveBall c f δ := by
  change weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) 0 = f ∧
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) c ≤ δ / 2
  refine ⟨?_, (picard_self_map_bound hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w).trans
    hsmall⟩
  rw [picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w 0 ⟨le_rfl, hτ.le⟩]
  simp [picardValues, H.spec.zero]
/-- The genuine self-map of the complete positive ball. -/
noncomputable def picardMap (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M) (hsmall : selfMapSize CH C τ ≤ δ / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    PositiveBall c f δ → PositiveBall c f δ :=
  fun w =>
    ⟨picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w,
      picardLift_mem hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc w⟩
end
end Chemotaxis.HigherDim.Existence
end


