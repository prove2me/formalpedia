-- Prove2me | Definitions.hex_d4.hex_6f.Def_Chemotaxis_HigherDim_Existence_HeatEstimates
-- name    : Chemotaxis_HigherDim_Existence_HeatEstimates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:57.0563+00:00
-- url     : https://prove2.me/theorems/d46f4f8a-d341-5dc8-8b96-6ca30659515f
-- title:
--   Short-time spatial smoothing and time derivative estimates for Neumann heat flow
-- statement:
--   Let $n>0$, let $\Omega$ be a smooth bounded domain, and let $S(t)$ be a Neumann heat family acting on bounded continuous functions on $\overline\Omega$. Write $\|\cdot\|_{C^j}$ for the sum of the supremum norms of the value and the spatial derivative traces through order $j$, and write $\|\cdot\|_\infty$ for the value norm. There is a constant $C>0$ such that for every $0<t\le 1$ and every datum $f$,
--   $$
--   \|S(t)f\|_{C^1}\le Ct^{-1/2}\|f\|_\infty,\qquad \|S(t)f\|_{C^2}+\|\partial_t S(t)f\|_\infty\le Ct^{-1}\|f\|_\infty.
--   $$
--   For each $0<\theta<1$, there is a constant $C_\theta>0$ such that for every $0<t\le 1$ and every $f$, the first derivative trace has finite spatial $\theta$-Hölder norm and
--   $$
--   \|S(t)f\|_{C^{1,\theta}}\le C_\theta t^{-(1+\theta)/2}\|f\|_\infty.
--   $$
--   The auxiliary size functional adds the actual time derivative norm to the second-order spatial norm. Auxiliary facts relate pointwise bounds to supremum norms, control sums and differences of classical spatial traces, and bound Hölder norms under scalar multiplication and bounded linear operators into the Hölder class. Further facts concern continuity of spatial traces for varying data, bounds for integrated traces under integrable domination, and the interpolation identity for the time powers. Equal spatial outputs at positive times have equal time derivatives. On the local correction interval at positive times, including its upper endpoint, the locally corrected evolution and its time derivative agree with those of the global heat family.
--
--   The estimates quantify short-time smoothing of continuous data in the first- and second-order spatial norms, control the actual time derivative, and give an integrable time singularity for the first-order Hölder norm.
-- source:
--   Chemotaxis/HigherDim/Existence/HeatEstimates.lean, lines 20-922, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_fa.Def_Chemotaxis_HigherDim_Existence_HeatOperator
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- The inserted zero is a member of the set defining the value norm. -/
 lemma he_zero_mem {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ∈ normValues Ω f := Set.mem_insert 0 _
/-- Finiteness makes the concrete value norm nonnegative. -/
 lemma he_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {f : E n → Y}
    (hf : ValuesBounded Ω f) : 0 ≤ supNorm Ω f :=
  le_csSup hf (he_zero_mem f)
/-- Every pointwise norm on the closure is bounded by the concrete value norm. -/
 lemma he_norm_le_sup {Y : Type*} [NormedAddCommGroup Y] {f : E n → Y}
    (hf : ValuesBounded Ω f) {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ supNorm Ω f := by
  apply le_csSup hf
  exact Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩
/-- A pointwise bound on a sum controls the corresponding value norm. -/
 lemma he_sup_add_le {Y : Type*} [NormedAddCommGroup Y]
    {f g h : E n → Y} (hf : ValuesBounded Ω f) (hg : ValuesBounded Ω g)
    (he : ∀ x ∈ closure Ω, h x = f x + g x) :
    supNorm Ω h ≤ supNorm Ω f + supNorm Ω g := by
  apply csSup_le ⟨0, he_zero_mem h⟩
  intro z hz
  change z ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖h x‖} at hz
  rcases Set.mem_insert_iff.mp hz with hzero | hmem
  · rw [hzero]
    exact add_nonneg (he_sup_nonneg hf) (he_sup_nonneg hg)
  · obtain ⟨x, hx, rfl⟩ := hmem
    rw [he x hx]
    exact (norm_add_le _ _).trans
      (add_le_add (he_norm_le_sup hf hx) (he_norm_le_sup hg hx))
/-- The first-jet norm of classical data is nonnegative. -/
 lemma he_c1_nonneg {f : Scalar n} (hf : C2Regular Ω f) :
    0 ≤ c1Norm Ω f :=
  add_nonneg (he_sup_nonneg hf.2.1) (he_sup_nonneg hf.2.2.1)
/-- The second-jet norm of classical data is nonnegative. -/
 lemma he_c2_nonneg {f : Scalar n} (hf : C2Regular Ω f) :
    0 ≤ c2Norm Ω f :=
  add_nonneg (he_c1_nonneg hf) (he_sup_nonneg hf.2.2.2)
/-- The two powers in the first-jet interpolation estimate combine exactly. -/
 lemma he_interp_scale {A t θ : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (hθ1 : θ < 1) :
    (A * t ^ (-(1 / 2 : ℝ))) ^ (1 - θ) *
        (A * t ^ (-1 : ℝ)) ^ θ =
      A * t ^ (-(1 + θ) / 2) := by
  have ha : A ^ (1 - θ) * A ^ θ = A := by
    rcases eq_or_lt_of_le hA with hz | hp
    · have hA0 : A = 0 := hz.symm
      rw [hA0, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hθ1)),
        zero_mul]
    · rw [← Real.rpow_add hp]
      have he : 1 - θ + θ = (1 : ℝ) := by ring
      rw [he, Real.rpow_one]
  rw [Real.mul_rpow hA (Real.rpow_nonneg ht.le _),
    Real.mul_rpow hA (Real.rpow_nonneg ht.le _)]
  calc
    _ = (A ^ (1 - θ) * A ^ θ) *
        ((t ^ (-(1 / 2 : ℝ))) ^ (1 - θ) * (t ^ (-1 : ℝ)) ^ θ) := by ring
    _ = A * t ^ (-(1 + θ) / 2) := by
      rw [ha, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
        ← Real.rpow_add ht]
      have he : -(1 / 2 : ℝ) * (1 - θ) + (-1 : ℝ) * θ =
          -(1 + θ) / 2 := by ring
      rw [he]
/-- The second-order norm is subadditive on classical value-space elements. -/
 lemma he_c2_add (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    c2Norm Ω (ambient Ω (f + g)) ≤
      c2Norm Ω (ambient Ω f) + c2Norm Ω (ambient Ω g) := by
  have hu := uniqueDiffOn_closure hΩ
  have hv : EqOn (ambient Ω (f + g))
      (fun x => ambient Ω f x + ambient Ω g x) (closure Ω) := by
    intro x hx
    change ambient Ω (f + g) x = ambient Ω f x + ambient Ω g x
    (rw [ambient_apply (f + g) hx, ambient_apply f hx, ambient_apply g hx];
      rfl)
  have hd : EqOn (dWithin Ω (ambient Ω (f + g)))
      (fun x => dWithin Ω (ambient Ω f) x + dWithin Ω (ambient Ω g) x)
      (closure Ω) := by
    intro x hx
    calc
      dWithin Ω (ambient Ω (f + g)) x =
          dWithin Ω (fun y => ambient Ω f y + ambient Ω g y) x :=
        (within_jets_congr hΩ hv).1 hx
      _ = _ := fderivWithin_fun_add (hu x hx)
        (hf.1.differentiableOn (by norm_num) x hx)
        (hg.1.differentiableOn (by norm_num) x hx)
  have hfd : DifferentiableOn ℝ (dWithin Ω (ambient Ω f)) (closure Ω) := by
    have hc : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
      hf.1.fderivWithin hu (by norm_num)
    exact hc.differentiableOn (by norm_num)
  have hgd : DifferentiableOn ℝ (dWithin Ω (ambient Ω g)) (closure Ω) := by
    have hc : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
      hg.1.fderivWithin hu (by norm_num)
    exact hc.differentiableOn (by norm_num)
  have hd2 : EqOn (d2Within Ω (ambient Ω (f + g)))
      (fun x => d2Within Ω (ambient Ω f) x + d2Within Ω (ambient Ω g) x)
      (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (dWithin Ω (ambient Ω (f + g))) (closure Ω) x = _
    rw [fderivWithin_congr' hd hx]
    exact fderivWithin_fun_add (hu x hx) (hfd x hx) (hgd x hx)
  have h0 := he_sup_add_le hf.2.1 hg.2.1 hv
  have h1 := he_sup_add_le hf.2.2.1 hg.2.2.1 hd
  have h2 := he_sup_add_le hf.2.2.2 hg.2.2.2 hd2
  unfold c2Norm c1Norm
  linarith only [h0, h1, h2]
/-- Equality of positive-time spatial outputs forces equality of their time derivatives,
by the actual heat equation on the closure. -/
 lemma he_dt_of_op_eq (H : NeumannHeat Ω φ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {f g : KFun Ω}
    (he : H.op s f = H.op t g) : H.dt s f = H.dt t g := by
  apply BoundedContinuousFunction.ext
  intro x
  have h1 := H.spec.equation s hs f x.1 x.2
  have h2 := H.spec.equation t ht g x.1 x.2
  rw [he] at h1
  rw [ambient_apply (H.dt s f) x.2] at h1
  rw [ambient_apply (H.dt t g) x.2] at h2
  exact h1.trans h2.symm
/-- The second-order size includes the actual time derivative. -/
 def he_secondSize (H : NeumannHeat Ω φ) (t : ℝ) (f : KFun Ω) : ℝ :=
  c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖
/-- Zero extension commutes with subtraction of value-space elements. -/
 lemma he_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]
/-- Subtraction preserves classical data and subtracts both derivative traces. -/
 lemma he_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    C2Regular Ω (ambient Ω (f - g)) ∧
      EqOn (dWithin Ω (ambient Ω (f - g)))
        (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (f - g)))
        (d2Within Ω (ambient Ω f) - d2Within Ω (ambient Ω g)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (f - g)) (closure Ω) := by
    rw [he_ambient_sub]
    exact hf.1.sub hg.1
  have hd : EqOn (dWithin Ω (ambient Ω (f - g)))
      (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (f - g)) (closure Ω) x = _
    rw [he_ambient_sub]
    exact fderivWithin_sub (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx)
      (hg.1.differentiableOn (by norm_num) x hx)
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  have hg' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hg.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (f - g))) (closure Ω) x = _
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_sub (hu x hx)
    (hf'.differentiableOn (by norm_num) x hx)
    (hg'.differentiableOn (by norm_num) x hx)
/-- Each of the three pointwise jet norms is bounded by the full second-jet norm. -/
 lemma he_point_jets {f : Scalar n} (hf : C2Regular Ω f)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ c2Norm Ω f ∧
      ‖dWithin Ω f x‖ ≤ c2Norm Ω f ∧
      ‖d2Within Ω f x‖ ≤ c2Norm Ω f := by
  have h0 := he_sup_nonneg hf.2.1
  have h1 := he_sup_nonneg hf.2.2.1
  have h2 := he_sup_nonneg hf.2.2.2
  unfold c2Norm c1Norm
  exact ⟨by linarith only [he_norm_le_sup hf.2.1 hx, h1, h2],
    by linarith only [he_norm_le_sup hf.2.2.1 hx, h0, h2],
    by linarith only [he_norm_le_sup hf.2.2.2 hx, h0, h1]⟩
/-- A nonnegative uniform pointwise bound is a bound for the concrete supremum. -/
 lemma he_sup_le {Y : Type*} [NormedAddCommGroup Y] {f : E n → Y}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ closure Ω, ‖f x‖ ≤ B) :
    supNorm Ω f ≤ B := by
  apply csSup_le ⟨0, he_zero_mem f⟩
  intro z hz
  change z ∈ insert 0 {r | ∃ x ∈ closure Ω, r = ‖f x‖} at hz
  rcases Set.mem_insert_iff.mp hz with he | he
  · simpa only [he] using hB
  · obtain ⟨x, hx, rfl⟩ := he
    exact h x hx
/-- The Hölder norm obeys scalar homogeneity in the direction needed for scaling. -/
 lemma he_holder_smul_le {θ : ℝ} {f : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f)) (a : ℝ) :
    holderNorm Ω θ (ambient Ω (a • f)) ≤
      ‖a‖ * holderNorm Ω θ (ambient Ω f) := by
  have h0 : 0 ≤ holderSeminorm Ω θ (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  have hs : holderSeminorm Ω θ (ambient Ω (a • f)) ≤
      ‖a‖ * holderSeminorm Ω θ (ambient Ω f) := by
    apply csSup_le ⟨0, Set.mem_insert 0 _⟩
    intro z hz
    change z ∈ insert 0 {r | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ r = ‖ambient Ω (a • f) x - ambient Ω (a • f) y‖ /
        ‖x - y‖ ^ θ} at hz
    rcases Set.mem_insert_iff.mp hz with he | he
    · rw [he]
      exact mul_nonneg (norm_nonneg _) h0
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he
      have heq : ambient Ω (a • f) x - ambient Ω (a • f) y =
          a • (ambient Ω f x - ambient Ω f y) := by
        rw [ambient_apply _ hx, ambient_apply _ hy,
          ambient_apply _ hx, ambient_apply _ hy]
        change a • f ⟨x, hx⟩ - a • f ⟨y, hy⟩ = _
        exact (smul_sub a _ _).symm
      rw [heq, norm_smul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_csSup hf (Set.mem_insert_of_mem _ ⟨x, hx, y, hy, hxy, rfl⟩))
        (norm_nonneg _)
  unfold holderNorm
  rw [(supNorm_ambient Ω (a • f)).2, (supNorm_ambient Ω f).2, norm_smul, mul_add]
  exact add_le_add le_rfl hs
/-- The explicit Hölder operator norm bounds images of arbitrary inputs. -/
 lemma he_holder_op_bound {θ : ℝ} {A : KFun Ω →L[ℝ] KFun Ω}
    (hA : HolderOperatorFinite Ω θ A) (f : KFun Ω) :
    holderNorm Ω θ (ambient Ω (A f)) ≤ holderOperatorNorm Ω θ A * ‖f‖ := by
  let g : KFun Ω := (‖f‖ : ℝ)⁻¹ • f
  have hg : ‖g‖ ≤ 1 := by
    by_cases hf : f = 0
    · simp [g, hf]
    · dsimp only [g]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg f),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
  have hfg : ‖f‖ • g = f := by
    by_cases hf : f = 0
    · simp [hf, g]
    · dsimp only [g]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf), one_smul]
  obtain ⟨B, hB⟩ := hA.2
  have hb : BddAbove (insert 0 (holderOperatorValues Ω θ A)) := by
    refine ⟨max 0 B, ?_⟩
    intro r hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact le_max_left _ _
    · exact (hB he).trans (le_max_right _ _)
  have hunit : holderNorm Ω θ (ambient Ω (A g)) ≤ holderOperatorNorm Ω θ A :=
    le_csSup hb (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩)
  calc
    _ = holderNorm Ω θ (ambient Ω (‖f‖ • A g)) := by rw [← map_smul, hfg]
    _ ≤ ‖(‖f‖ : ℝ)‖ * holderNorm Ω θ (ambient Ω (A g)) :=
      he_holder_smul_le (hA.1 g) _
    _ ≤ _ := by
      rw [Real.norm_of_nonneg (norm_nonneg f), mul_comm (holderOperatorNorm Ω θ A)]
      exact mul_le_mul_of_nonneg_left hunit (norm_nonneg _)
/-- Strong continuity in the second-jet norm, with locally bounded operator
norms, also gives time continuity of a jet evaluated on a varying datum. -/
 lemma he_jet_time {Y : Type*} [NormedAddCommGroup Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) (D : ParametrixData Ω φ)
    {t : ℝ} (ht : t ∈ Ioc 0 D.T) (g : ℝ → KFun Ω)
    (hg : ContinuousOn g (Ioo 0 t)) (J : KFun Ω → Y)
    (hJ : ∀ {u : KFun Ω}, C2Regular Ω (ambient Ω u) →
      ‖J u‖ ≤ c2Norm Ω (ambient Ω u))
    (hsub : ∀ {u v : KFun Ω}, C2Regular Ω (ambient Ω u) →
      C2Regular Ω (ambient Ω v) → J (u - v) = J u - J v) :
    ContinuousOn (fun s => J (D.Z (t - s) (g s))) (Ioo 0 t) := by
  have hfixed (v : KFun Ω) : ContinuousOn (fun r => J (D.Z r v)) (Ioi 0) := by
    intro r hr
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((D.bounds.Z_classical v).2 r hr)
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h1 := (D.bounds.Z_classical v).1 a ha
    have h2 := (D.bounds.Z_classical v).1 r hr
    rw [← hsub h1 h2]
    exact hJ (he_sub_jets hΩ h1 h2).1
  intro s₀ hs₀
  let r₀ : ℝ := (t - s₀) / 2
  let L : ℝ := D.CZ * r₀ ^ (-1 : ℝ)
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith only [hs₀.2]
  have hL : 0 ≤ L := mul_nonneg D.bounds.CZ_nonneg (Real.rpow_nonneg hr₀.le _)
  have hc : ContinuousOn (fun s => J (D.Z (t - s) (g s₀))) (Ioo 0 t) :=
    (hfixed (g s₀)).comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => sub_pos.mpr hs.2)
  have hlim1 := tendsto_iff_norm_sub_tendsto_zero.mp (hg s₀ hs₀)
  have hlim2 := tendsto_iff_norm_sub_tendsto_zero.mp (hc s₀ hs₀)
  have hlim : Tendsto (fun s => L * ‖g s - g s₀‖ +
      ‖J (D.Z (t - s) (g s₀)) - J (D.Z (t - s₀) (g s₀))‖)
      (𝓝[Ioo 0 t] s₀) (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (tendsto_const_nhds.mul hlim1).add hlim2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hnear : ∀ᶠ s in 𝓝[Ioo 0 t] s₀, s < (s₀ + t) / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith only [hs₀.2]))
  filter_upwards [self_mem_nhdsWithin, hnear] with s hs hclose
  have hr : t - s ∈ Ioc 0 D.T :=
    ⟨sub_pos.mpr hs.2, by linarith only [hs.1, ht.2]⟩
  have hrge : r₀ ≤ t - s := by dsimp [r₀]; linarith only [hclose]
  have hp : (t - s) ^ (-1 : ℝ) ≤ r₀ ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr₀ hrge (by norm_num)
  have h1 := (D.bounds.Z_classical (g s)).1 (t - s) hr.1
  have h2 := (D.bounds.Z_classical (g s₀)).1 (t - s) hr.1
  have h3 := (D.bounds.Z_classical (g s - g s₀)).1 (t - s) hr.1
  have hdiff : ‖J (D.Z (t - s) (g s)) - J (D.Z (t - s) (g s₀))‖ ≤
      L * ‖g s - g s₀‖ := by
    rw [← hsub h1 h2, ← map_sub]
    calc
      _ ≤ c2Norm Ω (ambient Ω (D.Z (t - s) (g s - g s₀))) := hJ h3
      _ ≤ _ + ‖D.Zd (t - s) (g s - g s₀)‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ D.CZ * (t - s) ^ (-1 : ℝ) * ‖g s - g s₀‖ :=
        D.bounds.Z_second (t - s) hr _
      _ ≤ L * ‖g s - g s₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp D.bounds.CZ_nonneg) (norm_nonneg _)
  calc
    _ ≤ ‖J (D.Z (t - s) (g s)) - J (D.Z (t - s) (g s₀))‖ +
        ‖J (D.Z (t - s) (g s₀)) - J (D.Z (t - s₀) (g s₀))‖ := by
      have he : J (D.Z (t - s) (g s)) - J (D.Z (t - s₀) (g s₀)) =
          (J (D.Z (t - s) (g s)) - J (D.Z (t - s) (g s₀))) +
          (J (D.Z (t - s) (g s₀)) - J (D.Z (t - s₀) (g s₀))) := by abel
      rw [he]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add hdiff le_rfl
/-- An integral of classical functions with an integrable second-jet majorant
inherits the majorant for each spatial jet. Differentiation takes place only in
the open domain, and continuity extends the bounds to the closure. -/
 lemma he_integrated_jets (hΩ : IsSmoothBoundedDomain Ω φ)
    {t : ℝ} {v : KFun Ω} (hv : C2Regular Ω (ambient Ω v))
    (F : ℝ → KFun Ω) (b : ℝ → ℝ) (hb : IntegrableOn b (Ioo 0 t))
    (hreg : ∀ s ∈ Ioo 0 t, C2Regular Ω (ambient Ω (F s)))
    (hbound : ∀ s ∈ Ioo 0 t, c2Norm Ω (ambient Ω (F s)) ≤ b s)
    (hc : ContinuousOn F (Ioo 0 t))
    (hc1 : ∀ x ∈ Ω, ContinuousOn (fun s => dWithin Ω (ambient Ω (F s)) x)
      (Ioo 0 t))
    (hc2 : ∀ x ∈ Ω, ContinuousOn (fun s => d2Within Ω (ambient Ω (F s)) x)
      (Ioo 0 t))
    (he : ∀ x ∈ closure Ω, ambient Ω v x =
      ∫ s in Ioo 0 t, ambient Ω (F s) x) :
    supNorm Ω (ambient Ω v) ≤ (∫ s in Ioo 0 t, b s) ∧
      supNorm Ω (dWithin Ω (ambient Ω v)) ≤ (∫ s in Ioo 0 t, b s) ∧
      supNorm Ω (d2Within Ω (ambient Ω v)) ≤ (∫ s in Ioo 0 t, b s) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let F₀ : E n → ℝ → ℝ := fun x s => ambient Ω (F s) x
  let F₁ : E n → ℝ → E n →L[ℝ] ℝ := fun x s => dWithin Ω (ambient Ω (F s)) x
  let F₂ : E n → ℝ → E n →L[ℝ] (E n →L[ℝ] ℝ) :=
    fun x s => d2Within Ω (ambient Ω (F s)) x
  have hae : ∀ᵐ s ∂μ, s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have hb' : Integrable b μ := hb
  have hbn : 0 ≤ ∫ s, b s ∂μ :=
    integral_nonneg_of_ae (hae.mono fun s hs =>
      (he_c2_nonneg (hreg s hs)).trans (hbound s hs))
  have hpoint : ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω,
      ‖F₀ x s‖ ≤ b s ∧ ‖F₁ x s‖ ≤ b s ∧ ‖F₂ x s‖ ≤ b s := by
    intro s hs x hx
    obtain ⟨h0, h1, h2⟩ := he_point_jets (hreg s hs) hx
    exact ⟨h0.trans (hbound s hs), h1.trans (hbound s hs),
      h2.trans (hbound s hs)⟩
  have hm0 (x : E n) (hx : x ∈ closure Ω) : AEStronglyMeasurable (F₀ x) μ := by
    have h := (BoundedContinuousFunction.evalCLM ℝ
      (⟨x, hx⟩ : ↥(closure Ω))).continuous.comp_continuousOn hc
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    apply h.congr
    intro s _
    exact ambient_apply (F s) hx
  have hm1 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₁ x) μ :=
    (hc1 x hx).aestronglyMeasurable measurableSet_Ioo
  have hm2 (x : E n) (hx : x ∈ Ω) : AEStronglyMeasurable (F₂ x) μ :=
    (hc2 x hx).aestronglyMeasurable measurableSet_Ioo
  have hi0 (x : E n) (hx : x ∈ closure Ω) : Integrable (F₀ x) μ :=
    hb'.mono' (hm0 x hx) (hae.mono fun s hs => (hpoint s hs x hx).1)
  have hi1 (x : E n) (hx : x ∈ Ω) : Integrable (F₁ x) μ :=
    hb'.mono' (hm1 x hx)
      (hae.mono fun s hs => (hpoint s hs x (subset_closure hx)).2.1)
  have hD1 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₀ y s ∂μ) (∫ s, F₁ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₁) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm0 y (subset_closure hy)
    · exact hi0 x (subset_closure hx)
    · exact hm1 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.1
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hd := ((hreg s hs).1.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE1 (x : E n) (hx : x ∈ Ω) :
      dWithin Ω (ambient Ω v) x = ∫ s, F₁ x s ∂μ := by
    have hEq : ambient Ω v =ᶠ[𝓝 x] (fun y => ∫ s, F₀ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact he y (subset_closure hy)
    rw [dWithin_eq_fderiv hΩ.isOpen _ hx, ((hD1 x hx).congr_of_eventuallyEq hEq).fderiv]
  have hD2 (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt (fun y => ∫ s, F₁ y s ∂μ) (∫ s, F₂ x s ∂μ) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := F₂) (s := Ω) (hΩ.isOpen.mem_nhds hx)
    · filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hm1 y hy
    · exact hi1 x hx
    · exact hm2 x hx
    · exact hae.mono fun s hs y hy => (hpoint s hs y (subset_closure hy)).2.2
    · exact hb'
    · filter_upwards [hae] with s hs y hy
      have hcd : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω (F s))) (closure Ω) :=
        (hreg s hs).1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
      have hd := (hcd.differentiableOn (by norm_num)
        y (subset_closure hy)).hasFDerivWithinAt
      exact hd.hasFDerivAt (mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure)
  have hE2 (x : E n) (hx : x ∈ Ω) :
      d2Within Ω (ambient Ω v) x = ∫ s, F₂ x s ∂μ := by
    have hEq : dWithin Ω (ambient Ω v) =ᶠ[𝓝 x] (fun y => ∫ s, F₁ y s ∂μ) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact hE1 y hy
    rw [d2Within, fderivWithin_of_mem_nhds
      (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure),
      ((hD2 x hx).congr_of_eventuallyEq hEq).fderiv]
  have hv1 : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω v)) (closure Ω) :=
    hv.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  have hv2 : ContDiffOn ℝ 0 (d2Within Ω (ambient Ω v)) (closure Ω) :=
    hv1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  refine ⟨he_sup_le hbn ?_, he_sup_le hbn ?_, he_sup_le hbn ?_⟩
  · intro x hx
    rw [he x hx]
    exact norm_integral_le_of_norm_le hb'
      (hae.mono fun s hs => (hpoint s hs x hx).1)
  · intro x hx
    refine le_on_closure (s := Ω) ?_ hv1.continuousOn.norm continuousOn_const hx
    intro y hy
    rw [hE1 y hy]
    exact norm_integral_le_of_norm_le hb'
      (hae.mono fun s hs => (hpoint s hs y (subset_closure hy)).2.1)
  · intro x hx
    refine le_on_closure (s := Ω) ?_ hv2.continuousOn.norm continuousOn_const hx
    intro y hy
    rw [hE2 y hy]
    exact norm_integral_le_of_norm_le hb'
      (hae.mono fun s hs => (hpoint s hs y (subset_closure hy)).2.2)
/-- The local corrected operator agrees with the given global heat operator
throughout the correction interval, including its positive endpoint. -/
 lemma he_local_eq (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (D : ParametrixData Ω φ) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctionTime D.T D.CR)) (f : KFun Ω) :
    H.op t f = correctedHeat D t f ∧
      H.dt t f = correctedHeatDerivative D t f := by
  let J := heatFromParametrix hn hΩ D
  have he : H.op t f = correctedHeat D t f := by
    rw [(neumannHeat_unique hn hΩ H J).1 t ht.1.le]
    have hstep : t / ((1 : ℕ) : ℝ) ≤ correctionTime D.T D.CR := by
      simpa only [Nat.cast_one, div_one] using ht.2
    have hh := extendedHeat_subdivision hn hΩ D (k := 1)
      (by norm_num) ht.1.le hstep
    change extendedHeat (correctionTime D.T D.CR) (correctedHeat D) t f = _
    rw [hh]
    simp [opIterate]
  refine ⟨he, ?_⟩
  apply BoundedContinuousFunction.ext
  intro x
  have h1 := H.spec.equation t ht.1 f x.1 x.2
  have h2 := (correctedHeat_equation hn hΩ D t ht f).2 x.1 x.2
  rw [he, ambient_apply (H.dt t f) x.2] at h1
  rw [ambient_apply (correctedHeatDerivative D t f) x.2] at h2
  exact h1.trans h2.symm
/-- H03: first and second derivatives, and the actual time derivative. -/
theorem heat_basic_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      c1Norm Ω (ambient Ω (H.op t f)) ≤
        C * t ^ (-(1 / 2 : ℝ)) * ‖f‖ ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ ≤
        C * t ^ (-1 : ℝ) * ‖f‖ := by
  obtain ⟨D⟩ := exists_parametrix_data hn hΩ
  let τ := correctionTime D.T D.CR
  obtain ⟨hτ, hτT, hsmall⟩ :=
    correctionTime_spec D.bounds.time_pos D.bounds.CR_nonneg
  have hτ1 : τ ≤ 1 := hτT.trans D.bounds.time_le_one
  have hsub : Ioc (0 : ℝ) τ ⊆ Ioc 0 D.T :=
    fun _ hs => ⟨hs.1, hs.2.trans hτT⟩
  have hsub' : Ioc (0 : ℝ) τ ⊆ Ioi 0 := fun _ hs => hs.1
  let Q := volterraQ D.R
  let A := D.CR / (1 - D.CR * Real.pi * Real.sqrt τ)
  have hA : 0 ≤ A := div_nonneg D.bounds.CR_nonneg (sub_pos.mpr hsmall).le
  obtain ⟨hQc, hQ⟩ := volterraQ_spec hτ D.bounds.CR_nonneg
    (D.bounds.R_continuous.mono hsub')
    (fun t ht => D.bounds.R_bound t (hsub ht)) hsmall
  obtain ⟨L, hL, hZhold⟩ := D.bounds.Z_holder (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hQhold⟩ := volterraQ_holder D
    (θ := 1 / 2) (by norm_num) (by norm_num)
  let G := L * M * |singularBeta (3 / 4) (3 / 4)|
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg hL hM) (abs_nonneg _)
  let B := D.CZ + 4 * G + A + 1
  have hB : 0 < B := by dsimp [B]; linarith only [D.bounds.CZ_nonneg, hG, hA]
  have hZ : ∀ t ∈ Ioc 0 τ, ‖D.Z t‖ ≤ D.CZ * t ^ (-(0 : ℝ)) := by
    intro t ht
    simpa only [neg_zero, Real.rpow_zero, mul_one] using D.bounds.Z_bound t (hsub ht)
  have hQb : ∀ t ∈ Ioc 0 τ, ‖Q t‖ ≤ A * t ^ (-(1 / 2 : ℝ)) :=
    fun t ht => (hQ t ht).1
  have hconv := opConvolution_integrable_bound
    (A := D.Z) (B := Q) (T := τ)
    (a := D.CZ) (b := A) (p := 0) (q := 1 / 2)
    hτ D.bounds.CZ_nonneg hA (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (D.bounds.Z_continuous.mono hsub') hQc hZ hQb
  have hlocal : ∀ t ∈ Ioc 0 τ, ∀ f : KFun Ω,
      c1Norm Ω (ambient Ω (H.op t f)) ≤ B * t ^ (-(1 / 2 : ℝ)) * ‖f‖ ∧
      he_secondSize H t f ≤ B * t ^ (-1 : ℝ) * ‖f‖ := by
    intro t ht f
    let F : ℝ → KFun Ω := fun s => D.Z (t - s) (Q s f)
    let V : KFun Ω := opConvolution D.Z Q t f
    let b : ℝ → ℝ := fun s => (L * M * ‖f‖) *
      ((t - s) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ)))
    let W := G * t ^ (-(1 / 2 : ℝ)) * ‖f‖
    have hW : 0 ≤ W := mul_nonneg
      (mul_nonneg hG (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)
    have hst (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioc 0 τ :=
      ⟨hs.1, hs.2.le.trans ht.2⟩
    have hrt (s : ℝ) (hs : s ∈ Ioo 0 t) : t - s ∈ Ioc 0 D.T :=
      ⟨sub_pos.mpr hs.2, by linarith only [hs.1, ht.2, hτT]⟩
    obtain ⟨hbetai, hbeta⟩ := singularBeta_scaling
      (p := 3 / 4) (q := 3 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht.1
    have hb : IntegrableOn b (Ioo 0 t) := hbetai.const_mul _
    have hbi : (∫ s in Ioo 0 t, b s) ≤ W := by
      change (∫ s in Ioo 0 t, (L * M * ‖f‖) *
        ((t - s) ^ (-(3 / 4 : ℝ)) * s ^ (-(3 / 4 : ℝ)))) ≤ W
      rw [integral_const_mul, hbeta]
      have hp : (1 : ℝ) - 3 / 4 - 3 / 4 = -(1 / 2 : ℝ) := by norm_num
      rw [hp]
      dsimp only [W, G]
      calc
        _ ≤ (L * M * ‖f‖) *
            (|singularBeta (3 / 4) (3 / 4)| * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht.1.le _))
            (mul_nonneg (mul_nonneg hL hM) (norm_nonneg _))
        _ = _ := by ring
    have hFreg (s : ℝ) (hs : s ∈ Ioo 0 t) : C2Regular Ω (ambient Ω (F s)) :=
      (D.bounds.Z_classical (Q s f)).1 (t - s) (hrt s hs).1
    have hFbound (s : ℝ) (hs : s ∈ Ioo 0 t) :
        c2Norm Ω (ambient Ω (F s)) + ‖D.Zd (t - s) (Q s f)‖ ≤ b s := by
      obtain ⟨hfinite, hnorm⟩ := hQhold s (hst s hs)
      have hholder := (hfinite.1 f)
      have hqh : holderNorm Ω (1 / 2) (ambient Ω (Q s f)) ≤
          M * s ^ (-(3 / 4 : ℝ)) * ‖f‖ := by
        have hp : -(1 + 1 / 2 : ℝ) / 2 = -(3 / 4 : ℝ) := by norm_num
        rw [hp] at hnorm
        exact (he_holder_op_bound hfinite f).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      calc
        _ ≤ L * (t - s) ^ (-1 + (1 / 2 : ℝ) / 2) *
            holderNorm Ω (1 / 2) (ambient Ω (Q s f)) :=
          hZhold (t - s) (hrt s hs) (Q s f) hholder
        _ ≤ L * (t - s) ^ (-1 + (1 / 2 : ℝ) / 2) *
            (M * s ^ (-(3 / 4 : ℝ)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hqh
            (mul_nonneg hL (Real.rpow_nonneg (hrt s hs).1.le _))
        _ = b s := by
          have hp : (-1 : ℝ) + (1 / 2) / 2 = -(3 / 4 : ℝ) := by norm_num
          rw [hp]
          dsimp only [b]
          ring
    have hgc : ContinuousOn (fun s => Q s f) (Ioo 0 t) :=
      (hQc.mono (fun s hs => hst s hs)).clm_apply continuousOn_const
    have hZc : ContinuousOn (fun s => D.Z (t - s)) (Ioo 0 t) :=
      D.bounds.Z_continuous.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hrt s hs).1)
    have hFc : ContinuousOn F (Ioo 0 t) := hZc.clm_apply hgc
    have hFc1 (x : E n) (hx : x ∈ Ω) :
        ContinuousOn (fun s => dWithin Ω (ambient Ω (F s)) x) (Ioo 0 t) := by
      apply he_jet_time hΩ D (hsub ht) (fun s => Q s f) hgc
        (fun u => dWithin Ω (ambient Ω u) x)
      · intro u hu
        exact (he_point_jets hu (subset_closure hx)).2.1
      · intro u v hu hv
        exact (he_sub_jets hΩ hu hv).2.1 (subset_closure hx)
    have hFc2 (x : E n) (hx : x ∈ Ω) :
        ContinuousOn (fun s => d2Within Ω (ambient Ω (F s)) x) (Ioo 0 t) := by
      apply he_jet_time hΩ D (hsub ht) (fun s => Q s f) hgc
        (fun u => d2Within Ω (ambient Ω u) x)
      · intro u hu
        exact (he_point_jets hu (subset_closure hx)).2.2
      · intro u v hu hv
        exact (he_sub_jets hΩ hu hv).2.2 (subset_closure hx)
    obtain ⟨hop, hdt⟩ := he_local_eq hn hΩ H D ht f
    have hsum : H.op t f = D.Z t f + V := by
      rw [hop, correctedHeat, if_neg ht.1.ne', _root_.add_apply]
    have hdiff : H.op t f - D.Z t f = V := by rw [hsum]; abel
    have hHreg := (H.spec.classical f).1 t ht.1
    have hZreg := (D.bounds.Z_classical f).1 t ht.1
    obtain ⟨hVreg, hV1, hV2⟩ := he_sub_jets hΩ hHreg hZreg
    rw [hdiff] at hVreg hV1 hV2
    have hOI := (hconv t ht).1
    have hEval (x : E n) (hx : x ∈ closure Ω) :
        ambient Ω V x = ∫ s in Ioo 0 t, ambient Ω (F s) x := by
      let e := (BoundedContinuousFunction.evalCLM ℝ
        (⟨x, hx⟩ : ↥(closure Ω))).comp
          (ContinuousLinearMap.apply ℝ (KFun Ω) f)
      have he := e.integral_comp_comm hOI
      simpa only [e, V, F, opConvolution, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, BoundedContinuousFunction.evalCLM_apply,
        ambient_apply _ hx] using he.symm
    obtain ⟨hV0b, hV1b, hV2b⟩ := he_integrated_jets hΩ hVreg F b hb hFreg
      (fun s hs => (le_add_of_nonneg_right (norm_nonneg _)).trans (hFbound s hs))
      hFc hFc1 hFc2 hEval
    have hV1norm : c1Norm Ω (ambient Ω V) ≤ 2 * W := by
      unfold c1Norm
      linarith only [hV0b.trans hbi, hV1b.trans hbi]
    have hV2norm : c2Norm Ω (ambient Ω V) ≤ 3 * W := by
      unfold c2Norm c1Norm
      linarith only [hV0b.trans hbi, hV1b.trans hbi, hV2b.trans hbi]
    have hFirst : c1Norm Ω (ambient Ω (H.op t f)) ≤
        c1Norm Ω (ambient Ω (D.Z t f)) + c1Norm Ω (ambient Ω V) := by
      have h0 := he_sup_add_le hZreg.2.1 hVreg.2.1
        (h := ambient Ω (H.op t f)) (fun x hx => by
          rw [hsum, ambient_apply _ hx, ambient_apply _ hx, ambient_apply _ hx]
          rfl)
      have h1 := he_sup_add_le hZreg.2.2.1 hVreg.2.2.1
        (h := dWithin Ω (ambient Ω (H.op t f))) (fun x hx => by
          rw [hV1 hx]
          change dWithin Ω (ambient Ω (H.op t f)) x =
            dWithin Ω (ambient Ω (D.Z t f)) x +
              (dWithin Ω (ambient Ω (H.op t f)) x -
                dWithin Ω (ambient Ω (D.Z t f)) x)
          abel)
      unfold c1Norm
      linarith only [h0, h1]
    have hSecond := he_c2_add hΩ hZreg hVreg
    rw [← hsum] at hSecond
    have hZI := (correction_second_derivative_integrable D
      (θ := 1 / 2) (by norm_num) (by norm_num) t ht).2
    have hZdConv : ‖opConvolution D.Zd Q t f‖ ≤ W := by
      have he : opConvolution D.Zd Q t f =
          ∫ s in Ioo 0 t, D.Zd (t - s) (Q s f) := by
        unfold opConvolution
        rw [ContinuousLinearMap.integral_apply hZI]
        rfl
      rw [he]
      refine (norm_integral_le_of_norm_le hb ?_).trans hbi
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact (le_add_of_nonneg_left (he_c2_nonneg (hFreg s hs))).trans (hFbound s hs)
    have hQf : ‖Q t f‖ ≤ A * t ^ (-(1 / 2 : ℝ)) * ‖f‖ :=
      ((Q t).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hQb t ht) (norm_nonneg _))
    have hDt : ‖H.dt t f‖ ≤ ‖D.Zd t f‖ + ‖Q t f‖ + W := by
      rw [hdt, correctedHeatDerivative, _root_.add_apply,
        _root_.add_apply]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) hZdConv)
    have ht1 : t ≤ 1 := ht.2.trans hτ1
    have hp : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (by norm_num)
    have hB1 : D.CZ + 2 * G ≤ B := by dsimp [B]; linarith only [hG, hA]
    have hB2 : D.CZ + 4 * G + A ≤ B := by dsimp [B]; linarith
    constructor
    · calc
        _ ≤ _ := hFirst
        _ ≤ D.CZ * t ^ (-(1 / 2 : ℝ)) * ‖f‖ + 2 * W :=
          add_le_add (D.bounds.Z_first t (hsub ht) f) hV1norm
        _ = (D.CZ + 2 * G) * t ^ (-(1 / 2 : ℝ)) * ‖f‖ := by
          dsimp only [W]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB1 (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)
    · unfold he_secondSize
      calc
        _ ≤ (c2Norm Ω (ambient Ω (D.Z t f)) + 3 * W) +
            (‖D.Zd t f‖ + ‖Q t f‖ + W) :=
          add_le_add (hSecond.trans (add_le_add le_rfl hV2norm)) hDt
        _ = (c2Norm Ω (ambient Ω (D.Z t f)) + ‖D.Zd t f‖) +
            (4 * W + ‖Q t f‖) := by ring
        _ ≤ D.CZ * t ^ (-1 : ℝ) * ‖f‖ +
            (4 * W + A * t ^ (-(1 / 2 : ℝ)) * ‖f‖) :=
          add_le_add (D.bounds.Z_second t (hsub ht) f) (add_le_add le_rfl hQf)
        _ = D.CZ * t ^ (-1 : ℝ) * ‖f‖ +
            (4 * G + A) * t ^ (-(1 / 2 : ℝ)) * ‖f‖ := by
          dsimp only [W]
          ring
        _ ≤ D.CZ * t ^ (-1 : ℝ) * ‖f‖ +
            (4 * G + A) * t ^ (-1 : ℝ) * ‖f‖ := by
          have hGA : 0 ≤ 4 * G + A := add_nonneg (mul_nonneg (by norm_num) hG) hA
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp hGA) (norm_nonneg f))
        _ = (D.CZ + 4 * G + A) * t ^ (-1 : ℝ) * ‖f‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)
  let C := B + B * τ ^ (-1 : ℝ)
  have hC : B ≤ C := le_add_of_nonneg_right
    (mul_nonneg hB.le (Real.rpow_nonneg hτ.le _))
  refine ⟨C, hB.trans_le hC, ?_⟩
  intro t ht f
  change _ ∧ he_secondSize H t f ≤ _
  by_cases htτ : t ≤ τ
  · obtain ⟨h1, h2⟩ := hlocal t ⟨ht.1, htτ⟩ f
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _))⟩
  · let g := H.op (t - τ) f
    have hrest : 0 ≤ t - τ := sub_nonneg.mpr (le_of_lt (lt_of_not_ge htτ))
    have hg : ‖g‖ ≤ ‖f‖ := H.spec.contractive (t - τ) hrest f
    have he : H.op t f = H.op τ g := by
      have heq : τ + (t - τ) = t := by ring
      calc
        _ = H.op (τ + (t - τ)) f := by rw [heq]
        _ = _ := by rw [H.spec.add τ (t - τ) hτ.le hrest,
          ContinuousLinearMap.comp_apply]
    have hde : he_secondSize H t f = he_secondSize H τ g := by
      unfold he_secondSize
      rw [he, he_dt_of_op_eq H ht.1 hτ he]
    obtain ⟨h1, h2⟩ := hlocal τ ⟨hτ, le_rfl⟩ g
    have hτpow : τ ^ (-(1 / 2 : ℝ)) ≤ τ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by norm_num)
    have hC' : B * τ ^ (-1 : ℝ) ≤ C := le_add_of_nonneg_left hB.le
    have hlarge (p : ℝ) (hp : p ≤ 0) : 1 ≤ t ^ p := by
      calc
        1 = (1 : ℝ) ^ p := (Real.one_rpow _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht.1 ht.2 hp
    have hconst (p : ℝ) (hp : p ≤ 0) : B * τ ^ (-1 : ℝ) * ‖g‖ ≤
        C * t ^ p * ‖f‖ := by
      calc
        _ ≤ B * τ ^ (-1 : ℝ) * ‖f‖ :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg hB.le (Real.rpow_nonneg hτ.le _))
        _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right hC' (norm_nonneg _)
        _ ≤ C * t ^ p * ‖f‖ := by
          have hCp : C ≤ C * t ^ p := by
            simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left (hlarge p hp) (hB.trans_le hC).le)
          exact mul_le_mul_of_nonneg_right hCp (norm_nonneg f)
    constructor
    · rw [he]
      exact h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτpow hB.le) (norm_nonneg g)).trans
        (hconst (-(1 / 2 : ℝ)) (by norm_num)))
    · rw [hde]
      exact h2.trans (hconst (-1 : ℝ) (by norm_num))
/-- H03: interpolation gives the integrable C to C¹,θ smoothing rate. -/
theorem heat_first_holder_estimate
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 1, ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤
        C * t ^ (-(1 + θ) / 2) * ‖f‖ := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨I, hI, hinterp⟩ := c1Holder_interpolation hΩ hθ0 hθ1
  have hIp : 0 < I := lt_of_lt_of_le zero_lt_one hI
  refine ⟨I * B, mul_pos hIp hB, ?_⟩
  intro t ht f
  have hreg := (H.spec.classical f).1 t ht.1
  obtain ⟨hholder, hnorm⟩ := hinterp (ambient Ω (H.op t f)) hreg
  refine ⟨hholder.2, ?_⟩
  let A := B * ‖f‖
  have hA : 0 ≤ A := mul_nonneg hB.le (norm_nonneg _)
  have h1 : c1Norm Ω (ambient Ω (H.op t f)) ≤ A * t ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ B * t ^ (-(1 / 2 : ℝ)) * ‖f‖ := (hbasic t ht f).1
      _ = _ := by dsimp only [A]; ring
  have h2 : c2Norm Ω (ambient Ω (H.op t f)) ≤ A * t ^ (-1 : ℝ) := by
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ B * t ^ (-1 : ℝ) * ‖f‖ := (hbasic t ht f).2
      _ = _ := by dsimp only [A]; ring
  have hp1 := Real.rpow_le_rpow (he_c1_nonneg hreg) h1 (sub_nonneg.mpr hθ1.le)
  have hp2 := Real.rpow_le_rpow (he_c2_nonneg hreg) h2 hθ0.le
  have hp := mul_le_mul hp1 hp2 (Real.rpow_nonneg (he_c2_nonneg hreg) _)
    (Real.rpow_nonneg (mul_nonneg hA (Real.rpow_nonneg ht.1.le _)) _)
  calc
    _ ≤ I * ((c1Norm Ω (ambient Ω (H.op t f))) ^ (1 - θ) *
        (c2Norm Ω (ambient Ω (H.op t f))) ^ θ) := by
      simpa only [mul_assoc] using hnorm
    _ ≤ I * ((A * t ^ (-(1 / 2 : ℝ))) ^ (1 - θ) *
        (A * t ^ (-1 : ℝ)) ^ θ) := mul_le_mul_of_nonneg_left hp hIp.le
    _ = I * B * t ^ (-(1 + θ) / 2) * ‖f‖ := by
      rw [he_interp_scale hA ht.1 hθ1]
      dsimp only [A]
      ring
end Chemotaxis.HigherDim.Existence
end
end


