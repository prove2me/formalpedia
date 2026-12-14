-- Prove2me | Definitions.hex_ba.hex_81.Def_QPCPencil
-- name    : QPCPencil
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:41:23.064327+00:00
-- url     : https://prove2.me/theorems/ba81a27f-c8e8-5ac7-9aea-756affa721f9
-- title:
--   Normalized coordinates for the entropy curvature
-- statement:
--   Normalizing the block matrices in the entropy Hessian yields contractions. The spectral parameter controls the difference between their left and right actions, which is used to estimate the game score.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.SignalLine, Positivity.LogSlope, Positivity.SlopeTest, Positivity.Preparation, Positivity.Coordinates.

import Definitions.hex_42.hex_9c.Def_QPCMemory
import Definitions.hex_35.hex_5c.Def_QPCSearch
import Definitions.hex_82.hex_b4.Def_QPCLift
import Definitions.hex_50.hex_0b.Def_QPCCycles
import Definitions.hex_de.hex_8b.Def_QPCSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix

/- Positivity.SignalLine -/
section
/-!
# Jensen tests along lines of density matrices

Every two-point test is a signal ensemble. Conversely, testing convexity
on segments between positive definite states suffices for a continuous
function. Mixing each endpoint with the maximally mixed state lets the
two-point inequality pass to the boundary before applying finite Jensen.
-/

noncomputable section
namespace CapacityPositivity.SlopeTest

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open Filter Topology
open scoped Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

def line (ρ σ : DensityMatrix I) (t : ℝ) : Matrix I I ℂ :=
  (1-t) • ρ.matrix + t • σ.matrix

@[simp] theorem line_zero (ρ σ : DensityMatrix I) : line ρ σ 0 = ρ.matrix := by simp [line]
@[simp] theorem line_one (ρ σ : DensityMatrix I) : line ρ σ 1 = σ.matrix := by simp [line]

theorem line_translate (ρ σ : DensityMatrix I) (t u : ℝ) :
    line ρ σ t = line ρ σ u + (t-u) • (σ.matrix - ρ.matrix) := by
  simp only [line, smul_sub, sub_smul, one_smul]
  abel

theorem line_affine (ρ σ : DensityMatrix I) (x y a b : ℝ) (hs : a + b = 1) :
    line ρ σ (a * x + b * y) = a • line ρ σ x + b • line ρ σ y := by
  unfold line
  rw [show 1 - (a*x + b*y) = a*(1-x) + b*(1-y) by linarith]
  simp only [add_smul, mul_smul, smul_add]
  abel

private def pair (ρ σ : DensityMatrix I) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) : Signals I where
  size := 2
  weight i := if i = 0 then a else b
  weight_nonneg i := by split <;> assumption
  weight_sum := by simp [Fin.sum_univ_two, hs]
  state i := if i = 0 then ρ else σ
  state_mem _ := Set.mem_univ _

private theorem average_matrix (s : Signals I) :
    s.average.matrix = ∑ i, s.weight i • (s.state i).matrix := by
  simp only [Ensemble.average, DensityMatrix.mixture_matrix, Complex.coe_smul]

private theorem pair_matrix (ρ σ : DensityMatrix I) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : a + b = 1) :
    (pair ρ σ a b ha hb hs).average.matrix = a • ρ.matrix + b • σ.matrix := by
  rw [average_matrix]
  change (∑ i : Fin 2, (if i = 0 then a else b) • (if i = 0 then ρ else σ).matrix) = _
  simp [Fin.sum_univ_two]

def point (ρ σ : DensityMatrix I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : DensityMatrix I :=
  (pair ρ σ (1-t) t (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)).average

theorem point_matrix (ρ σ : DensityMatrix I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (point ρ σ t ht).matrix = line ρ σ t := pair_matrix _ _ _ _ _

theorem point_pos {ρ σ : DensityMatrix I} (hρ : ρ.matrix.PosDef) (hσ : σ.matrix.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (point ρ σ t ht).matrix.PosDef := by
  rw [point_matrix]
  rcases ht.1.eq_or_lt with h | h
  · rwa [← h, line_zero]
  exact Matrix.PosDef.posSemidef_add (ρ.positive.smul (sub_nonneg.mpr ht.2)) (hσ.smul h)

def Jensen (f : Matrix I I ℂ → ℝ) : Prop :=
  ∀ s : Signals I, f s.average.matrix ≤ ∑ i, s.weight i * f (s.state i).matrix

theorem convex_line {f : Matrix I I ℂ → ℝ} (h : Jensen f) (ρ σ : DensityMatrix I) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun t => f (line ρ σ t)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hs
  have q := h (pair (point ρ σ x hx) (point ρ σ y hy) a b ha hb hs)
  rw [pair_matrix, point_matrix, point_matrix] at q
  change _ ≤ ∑ i : Fin 2, (if i = 0 then a else b) *
    f (if i = 0 then point ρ σ x hx else point ρ σ y hy).matrix at q
  simp only [smul_eq_mul, line_affine ρ σ x y a b hs]
  simpa [Fin.sum_univ_two, point_matrix] using q

private def amount (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem amount_mem (n : ℕ) : amount n ∈ Set.Icc (0:ℝ) 1 := by
  unfold amount
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

private def perturb [Nonempty I] (ρ : DensityMatrix I) (n : ℕ) :=
  point ρ (maximallyMixed I) (amount n) (amount_mem n)

private theorem perturb_pos [Nonempty I] (ρ : DensityMatrix I) (n : ℕ) :
    (perturb ρ n).matrix.PosDef := by
  have h : (maximallyMixed I).matrix.PosDef :=
    Matrix.PosDef.one.smul (show 0 < Complex.ofReal (1 / (Fintype.card I : ℝ)) by
      exact_mod_cast (show 0 < (1 / (Fintype.card I : ℝ)) by positivity))
  rw [perturb, point_matrix, line]
  exact Matrix.PosDef.posSemidef_add (ρ.positive.smul (sub_nonneg.mpr (amount_mem n).2))
    (h.smul (show 0 < amount n by unfold amount; positivity))

private theorem perturb_limit [Nonempty I] (ρ : DensityMatrix I) :
    Tendsto (fun n => (perturb ρ n).matrix) atTop (𝓝 ρ.matrix) := by
  have h : Tendsto amount atTop (𝓝 0) := by
    unfold amount
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  simp only [perturb, point_matrix, line]
  simpa only [sub_zero, one_smul, zero_smul, add_zero] using
    (((tendsto_const_nhds (x := (1:ℝ))).sub h).smul (tendsto_const_nhds (x := ρ.matrix))).add
      (h.smul (tendsto_const_nhds (x := (maximallyMixed I).matrix)))

def StateContinuous (f : Matrix I I ℂ → ℝ) : Prop :=
  ∀ (ρ : DensityMatrix I) (σ : ℕ → DensityMatrix I),
    Tendsto (fun n => (σ n).matrix) atTop (𝓝 ρ.matrix) →
    Tendsto (fun n => f (σ n).matrix) atTop (𝓝 (f ρ.matrix))

private theorem boundary {f : Matrix I I ℂ → ℝ} (hc : StateContinuous f)
    (h : ∀ ρ σ : DensityMatrix I, ρ.matrix.PosDef → σ.matrix.PosDef →
      ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun t => f (line ρ σ t)))
    (ρ σ : DensityMatrix I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    f (a • ρ.matrix + b • σ.matrix) ≤ a * f ρ.matrix + b * f σ.matrix := by
  have hin : Nonempty I := by
    cases isEmpty_or_nonempty I with
    | inl he =>
      have hz := ρ.normalized
      simp [Matrix.trace] at hz
    | inr hi => exact hi
  have hρ := perturb_limit ρ
  have hσ := perturb_limit σ
  have hmid := hc (pair ρ σ a b ha hb hs).average
    (fun n => (pair (perturb ρ n) (perturb σ n) a b ha hb hs).average) (by
      simp only [pair_matrix]
      exact ((tendsto_const_nhds (x := a)).smul hρ).add ((tendsto_const_nhds (x := b)).smul hσ))
  simp only [pair_matrix] at hmid
  refine le_of_tendsto_of_tendsto hmid
    (((hc _ _ hρ).const_mul a).add ((hc _ _ hσ).const_mul b)) (Eventually.of_forall fun n => ?_)
  have hconv := h _ _ (perturb_pos ρ n) (perturb_pos σ n)
  have he := hconv.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hs
  simp only [smul_eq_mul, line_affine _ _ 0 1 a b hs, line_zero, line_one] at he
  exact he

theorem jensen_of_convex_line {f : Matrix I I ℂ → ℝ} (hc : StateContinuous f)
    (h : ∀ ρ σ : DensityMatrix I, ρ.matrix.PosDef → σ.matrix.PosDef →
      ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun t => f (line ρ σ t))) : Jensen f := by
  have hf : ConvexOn ℝ (Set.range (@DensityMatrix.matrix I _ _)) f := by
    constructor
    · rintro _ ⟨ρ,rfl⟩ _ ⟨σ,rfl⟩ a b ha hb hs
      exact ⟨_, pair_matrix ρ σ ha hb hs⟩
    · rintro _ ⟨ρ,rfl⟩ _ ⟨σ,rfl⟩ a b ha hb hs
      exact boundary hc h ρ σ ha hb hs
  intro s
  have he := hf.map_sum_le (p := fun i => (s.state i).matrix)
    (fun i _ => s.weight_nonneg i) s.weight_sum (fun i _ => ⟨s.state i,rfl⟩)
  rwa [← average_matrix] at he

end CapacityPositivity.SlopeTest
end
end

/- Positivity.LogSlope -/
section
/-!
# Directional derivatives of matrix entropy

Diagonalizing the two matrices separately reduces the trace inequality
to the scalar tangent inequality for the logarithm. The supporting
planes at two nearby points then squeeze the entropy slope between
their respective linear terms. Only the logarithm itself needs to be
continuous along the line of positive definite matrices.
-/

noncomputable section
namespace CapacityPositivity.LogSlope
open Nonadditivity.Entropy
open Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The natural logarithm in the Hermitian functional calculus. -/
def logMatrix (A : Matrix I I ℂ) : Matrix I I ℂ := CFC.log A

variable {A B : Matrix I I ℂ}

/-- Resolve a mixed trace in the eigenbases of its two factors. -/
theorem trace_cfc_mul (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace.re = ∑ i, ∑ j, f (hA.eigenvalues i) * g (hB.eigenvalues j) *
      Complex.normSq ((hA.eigenvectorUnitary.valᴴ * hB.eigenvectorUnitary.val) i j) := by
  let U := hA.eigenvectorUnitary.val
  let V := hB.eigenvectorUnitary.val
  let F := Matrix.diagonal fun i => (f (hA.eigenvalues i) : ℂ)
  let G := Matrix.diagonal fun j => (g (hB.eigenvalues j) : ℂ)
  let W := Uᴴ * V
  have ha : cfc f A = U * F * Uᴴ := hA.cfc_eq _
  have hb : cfc g B = V * G * Vᴴ := hB.cfc_eq _
  have ht : (cfc f A * cfc g B).trace = (F * W * G * Wᴴ).trace := by
    rw [ha, hb, Matrix.mul_assoc U F, Matrix.mul_assoc U,
      Matrix.trace_mul_comm U]
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [ht, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [G, F, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  change (↑(f (hA.eigenvalues i)) * W i j * ↑(g (hB.eigenvalues j)) * star (W i j) : ℂ).re =
    _ * Complex.normSq (W i j)
  rw [mul_right_comm _ (W i j), mul_assoc,
    show W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) from Complex.mul_conj _,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  rfl

theorem self_log (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * logMatrix A := by
  have hc : ContinuousOn Real.log (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  exact (cfc_mul id Real.log A continuousOn_id hc).trans
    (congrArg (· * logMatrix A) (cfc_id ℝ A hA.isSelfAdjoint))

/-- Zero eigenvalues contribute zero under the convention Real.log 0 = 0. -/
theorem entropy_eq (ρ : DensityMatrix I) :
    ρ.vonNeumann = -(ρ.matrix * logMatrix ρ.matrix).trace.re := by
  rw [← self_log ρ.positive.isHermitian, trace_cfc ρ.positive.isHermitian]
  rfl

private theorem scalar_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log y - x * Real.log x ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at hm
  exact hm

/-- Klein's inequality for arbitrary positive definite matrices in nats. -/
theorem klein (hA : A.PosDef) (hB : B.PosDef) :
    (A * logMatrix B).trace.re - (A * logMatrix A).trace.re ≤ B.trace.re - A.trace.re := by
  have hc := trace_cfc_mul hA.1 hB.1 id Real.log
  have hs := trace_cfc_mul hA.1 hB.1 (fun x => x * Real.log x) 1
  have ha := trace_cfc_mul hA.1 hB.1 id 1
  have hb := trace_cfc_mul hA.1 hB.1 1 id
  simp only [cfc_id ℝ A hA.1.isSelfAdjoint, cfc_id ℝ B hB.1.isSelfAdjoint,
    cfc_one ℝ A hA.1.isSelfAdjoint, cfc_one ℝ B hB.1.isSelfAdjoint, self_log hA.1,
    id_eq, Pi.one_apply, mul_one, one_mul] at hc hs ha hb
  change (A * logMatrix B).trace.re = _ at hc
  rw [hc, hs, ha, hb]
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_bound (hA.eigenvalues_pos i) (hB.eigenvalues_pos j))
      (Complex.normSq_nonneg _)

/-- The positive definite cone is open inside the Hermitian subspace. -/
theorem eventually_posDef {α : Type*} {l : Filter α} {X : α → Matrix I I ℂ}
    (hX : Tendsto X l (𝓝 A)) (hh : ∀ᶠ t in l, (X t).IsHermitian) (hp : A.PosDef) :
    ∀ᶠ t in l, (X t).PosDef := by
  cases isEmpty_or_nonempty I with
  | inl h => exact Eventually.of_forall fun t => (Subsingleton.elim A (X t)) ▸ hp
  | inr h =>
    obtain ⟨r, hr, hrA⟩ := (CFC.exists_pos_algebraMap_le_iff hp.1.isSelfAdjoint).mpr
      fun _ hx => hp.isStrictlyPositive.spectrum_pos hx
    have hn : Tendsto (fun t => ‖X t - A‖) l (𝓝 0) := by
      simpa using (hX.sub (tendsto_const_nhds (x := A))).norm
    filter_upwards [hh, hn.eventually (gt_mem_nhds hr)] with t ht htr
    have hlow := (ht.isSelfAdjoint.sub hp.1.isSelfAdjoint).neg_algebraMap_norm_le_self
    have hs : IsStrictlyPositive (algebraMap ℝ (Matrix I I ℂ) (r - ‖X t - A‖)) :=
      isStrictlyPositive_algebraMap (sub_pos.mpr htr)
    refine Matrix.isStrictlyPositive_iff_posDef.mp (hs.of_le ?_)
    rw [map_sub, sub_eq_add_neg]
    exact (add_le_add hrA hlow).trans_eq (by abel)

/-- Continuity along any positive definite Hermitian perturbation. -/
theorem log_tendsto {α : Type*} {l : Filter α} {X : α → Matrix I I ℂ}
    (hX : Tendsto X l (𝓝 A)) (hh : ∀ᶠ t in l, (X t).IsHermitian) (hp : A.PosDef) :
    Tendsto (fun t => logMatrix (X t)) l (𝓝 (logMatrix A)) := by
  have h := CFC.continuousOn_log A ⟨hp.1.isSelfAdjoint, hp.isUnit⟩
  exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hX,
    (eventually_posDef hX hh hp).mono fun _ ht => ⟨ht.1.isSelfAdjoint, ht.isUnit⟩⟩)

private theorem squeeze_derivative (f g : ℝ → ℝ) (x : ℝ)
    (hc : Tendsto g (𝓝 x) (𝓝 (g x)))
    (h : ∀ᶠ t in 𝓝 x, (t - x) * g t ≤ f t - f x ∧ f t - f x ≤ (t - x) * g x) :
    HasDerivAt f (g x) x := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have he : ∀ᶠ t in 𝓝[<] x, g x ≤ slope f x t ∧ slope f x t ≤ g t := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htx
      have hn : t - x < 0 := sub_neg.mpr htx
      rw [slope_def_field, le_div_iff_of_neg' hn, div_le_iff_of_neg' hn]
      exact ⟨ht.2, ht.1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hc.mono_left nhdsWithin_le_nhds) (he.mono fun _ e => e.1) (he.mono fun _ e => e.2)
  · have he : ∀ᶠ t in 𝓝[>] x, g t ≤ slope f x t ∧ slope f x t ≤ g x := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htx
      have hp : 0 < t - x := sub_pos.mpr htx
      rw [slope_def_field, le_div_iff₀' hp, div_le_iff₀' hp]
      exact ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hc.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds (he.mono fun _ e => e.1) (he.mono fun _ e => e.2)

/-- The trace of the direction vanishes, so the derivative has only the
logarithmic term. Positivity is required at the point of differentiation. -/
theorem hasDerivAt (X : ℝ → Matrix I I ℂ) (D : Matrix I I ℂ) (t₀ : ℝ)
    (hX : ∀ t, X t = X t₀ + (t - t₀) • D) (hd : D.IsHermitian) (ht : D.trace = 0)
    (hp : (X t₀).PosDef) :
    HasDerivAt (fun t : ℝ => -(X t * logMatrix (X t)).trace.re)
      (-(D * logMatrix (X t₀)).trace.re) t₀ := by
  have hc : Tendsto X (𝓝 t₀) (𝓝 (X t₀)) := by
    have h : Continuous X := by
      rw [funext hX]
      exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    exact h.tendsto _
  have hh : ∀ᶠ t in 𝓝 t₀, (X t).IsHermitian := by
    refine Eventually.of_forall fun t => ?_
    rw [hX t]
    exact hp.1.isSelfAdjoint.add (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hd.isSelfAdjoint)
  refine squeeze_derivative _ (fun t => -(D * logMatrix (X t)).trace.re) t₀ ?_ ?_
  · have hm : Continuous (fun Y : Matrix I I ℂ => -(D * Y).trace.re) :=
      (Complex.continuous_re.comp (continuous_const.matrix_mul continuous_id).matrix_trace).neg
    exact (hm.tendsto _).comp (log_tendsto hc hh hp)
  · filter_upwards [eventually_posDef hc hh hp] with t hpt
    have htr : (X t).trace = (X t₀).trace := by
      rw [hX t, Matrix.trace_add, Matrix.trace_smul, ht, smul_zero, add_zero]
    have he (Y : Matrix I I ℂ) :
        (X t * Y).trace.re = (X t₀ * Y).trace.re + (t - t₀) * (D * Y).trace.re := by
      rw [hX t, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.smul_re, smul_eq_mul]
    have hl := klein hp hpt
    have hu := klein hpt hp
    rw [htr, sub_self] at hl hu
    constructor
    · linarith only [hl, he (logMatrix (X t))]
    · linarith only [hu, he (logMatrix (X t₀))]

end CapacityPositivity.LogSlope
end
end

/- Positivity.SlopeTest -/
section
/-!
# From Holevo comparison to symmetrized relative entropy

For an affine path of states, multiplying the drop in entropy derivative by
the interval length gives the Jeffreys divergence of the endpoint outputs.
The difference of two output entropies is therefore convex precisely when
the corresponding Jeffreys inequalities hold on full-rank inputs.
-/

noncomputable section
namespace CapacityPositivity.SlopeTest

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open Telescoping LogSlope
open Filter Topology
open scoped Matrix ComplexOrder

variable {I O K B E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype B] [DecidableEq B] [Fintype E]

/-- Symmetrized relative entropy, used below on positive definite states. -/
def jeffreys (ρ σ : DensityMatrix O) : ℝ :=
  ((ρ.matrix - σ.matrix) * (logMatrix ρ.matrix - logMatrix σ.matrix)).trace.re

def Faithful (N : KrausChannel I O K) : Prop :=
  ∀ ρ : DensityMatrix I, ρ.matrix.PosDef → (N.output ρ).matrix.PosDef

private def value (N : KrausChannel I O K) (X : Matrix I I ℂ) : ℝ :=
  -(N.map X * logMatrix (N.map X)).trace.re

private theorem value_eq (N : KrausChannel I O K) (ρ : DensityMatrix I) :
    value N ρ.matrix = (N.output ρ).vonNeumann := by
  rw [value, LogSlope.entropy_eq, KrausChannel.output_matrix]

private def objective (M : KrausChannel I O K) (N : KrausChannel I B E) (X : Matrix I I ℂ) : ℝ :=
  value M X - value N X

private theorem objective_continuous (M : KrausChannel I O K) (N : KrausChannel I B E) :
    StateContinuous (objective M N) := by
  intro ρ σ h
  simp only [objective, value_eq]
  exact (entropy_tendsto (output_tendsto M h)).sub (entropy_tendsto (output_tendsto N h))

private theorem jensen_iff (M : KrausChannel I O K) (N : KrausChannel I B E) :
    Jensen (objective M N) ↔ ∀ s : Signals I, info M s ≤ info N s := by
  unfold Jensen
  refine forall_congr' fun s => ?_
  rw [info, info, Ensemble.information, Ensemble.information, average_image, average_image]
  simp only [objective, value_eq, mul_sub, Finset.sum_sub_distrib]
  change _ ↔
    (M.output s.average).vonNeumann - (∑ i, s.weight i * (M.output (s.state i)).vonNeumann) ≤
    (N.output s.average).vonNeumann - (∑ i, s.weight i * (N.output (s.state i)).vonNeumann)
  constructor <;> intro h <;> linarith only [h]

private theorem output_line (N : KrausChannel I O K) (ρ σ : DensityMatrix I) (t : ℝ) :
    N.map (line ρ σ t) = line (N.output ρ) (N.output σ) t := by
  simp only [line, ← Complex.coe_smul, KrausChannel.map_add, KrausChannel.map_smul,
    KrausChannel.output_matrix]

private def rate (N : KrausChannel I O K) (ρ σ : DensityMatrix I) (t : ℝ) : ℝ :=
  -(((N.output σ).matrix - (N.output ρ).matrix) *
    logMatrix (line (N.output ρ) (N.output σ) t)).trace.re

private theorem rate_deriv (N : KrausChannel I O K) (ρ σ : DensityMatrix I) (t : ℝ)
    (hp : (line (N.output ρ) (N.output σ) t).PosDef) :
    HasDerivAt (fun x => value N (line ρ σ x)) (rate N ρ σ t) t := by
  simp only [value, output_line, rate]
  apply LogSlope.hasDerivAt
  · exact fun x => line_translate _ _ x t
  · exact (N.output σ).positive.isHermitian.sub (N.output ρ).positive.isHermitian
  · rw [Matrix.trace_sub, DensityMatrix.normalized, DensityMatrix.normalized, sub_self]
  · exact hp

private theorem jeffreys_drop (N : KrausChannel I O K) (ρ σ : DensityMatrix I)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    jeffreys (N.output (point ρ σ x hx)) (N.output (point ρ σ y hy)) =
      (y-x) * (rate N ρ σ x - rate N ρ σ y) := by
  have h : line (N.output ρ) (N.output σ) x - line (N.output ρ) (N.output σ) y =
      (x-y) • ((N.output σ).matrix - (N.output ρ).matrix) := by
    rw [line_translate _ _ x y, add_sub_cancel_left]
  rw [jeffreys, KrausChannel.output_matrix, KrausChannel.output_matrix,
    point_matrix, point_matrix, output_line, output_line, h, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.trace_smul, Matrix.trace_sub, Complex.smul_re, Complex.sub_re, smul_eq_mul]
  unfold rate
  ring

private theorem end_drop (N : KrausChannel I O K) (ρ σ : DensityMatrix I) :
    jeffreys (N.output ρ) (N.output σ) = rate N ρ σ 0 - rate N ρ σ 1 := by
  have h := jeffreys_drop N ρ σ (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : point ρ σ 0 (Set.left_mem_Icc.mpr zero_le_one) = ρ :=
    DensityMatrix.ext ((point_matrix _ _ _ _).trans (line_zero _ _))
  have h1 : point ρ σ 1 (Set.right_mem_Icc.mpr zero_le_one) = σ :=
    DensityMatrix.ext ((point_matrix _ _ _ _).trans (line_one _ _))
  rwa [h0, h1, sub_zero, one_mul] at h

/-- For this implication just the four output endpoints must be positive
definite. The inputs can lie on the boundary of the state space. -/
theorem witness_of_jeffreys (M : KrausChannel I O K) (N : KrausChannel I B E)
    (ρ σ : DensityMatrix I)
    (hMρ : (M.output ρ).matrix.PosDef) (hMσ : (M.output σ).matrix.PosDef)
    (hNρ : (N.output ρ).matrix.PosDef) (hNσ : (N.output σ).matrix.PosDef)
    (h : jeffreys (N.output ρ) (N.output σ) < jeffreys (M.output ρ) (M.output σ)) :
    ∃ s : Signals I, info N s < info M s := by
  by_contra! hn
  let f := fun t => objective M N (line ρ σ t)
  have hc : ConvexOn ℝ (Set.Icc (0:ℝ) 1) f := convex_line ((jensen_iff M N).mpr hn) ρ σ
  have d0 : HasDerivAt f (rate M ρ σ 0 - rate N ρ σ 0) 0 :=
    (rate_deriv M ρ σ 0 (by rwa [line_zero])).sub (rate_deriv N ρ σ 0 (by rwa [line_zero]))
  have d1 : HasDerivAt f (rate M ρ σ 1 - rate N ρ σ 1) 1 :=
    (rate_deriv M ρ σ 1 (by rwa [line_one])).sub (rate_deriv N ρ σ 1 (by rwa [line_one]))
  have hz := Set.left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have ho := Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have he := (hc.deriv_le_slope hz ho zero_lt_one d0.differentiableAt).trans
    (hc.slope_le_deriv hz ho zero_lt_one d1.differentiableAt)
  rw [d0.deriv, d1.deriv] at he
  rw [end_drop, end_drop] at h
  linarith only [h, he]

private theorem convex_of_order (M : KrausChannel I O K) (N : KrausChannel I B E)
    (hM : Faithful M) (hN : Faithful N)
    (h : ∀ ρ σ : DensityMatrix I, ρ.matrix.PosDef → σ.matrix.PosDef →
      jeffreys (M.output ρ) (M.output σ) ≤ jeffreys (N.output ρ) (N.output σ))
    (ρ σ : DensityMatrix I) (hρ : ρ.matrix.PosDef) (hσ : σ.matrix.PosDef) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun t => objective M N (line ρ σ t)) := by
  let f := fun t => objective M N (line ρ σ t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (rate M ρ σ t - rate N ρ σ t) t := by
    have hm := hM _ (point_pos hρ hσ ht)
    have hn := hN _ (point_pos hρ hσ ht)
    rw [KrausChannel.output_matrix, point_matrix, output_line] at hm hn
    exact (rate_deriv M ρ σ t hm).sub (rate_deriv N ρ σ t hn)
  have hmono : MonotoneOn (deriv f) (Set.Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have heb := h _ _ (point_pos hρ hσ hx) (point_pos hρ hσ hy)
    rw [jeffreys_drop, jeffreys_drop] at heb
    have he := le_of_mul_le_mul_left heb (sub_pos.mpr hxy)
    linarith only [he]
  exact (hmono.mono interior_subset).convexOn_of_deriv (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)

/-- Strict comparison has a full-rank Jeffreys witness on the same input space. -/
theorem slope_iff (M : KrausChannel I O K) (N : KrausChannel I B E)
    (hM : Faithful M) (hN : Faithful N) :
    (∃ s : Signals I, info N s < info M s) ↔
      ∃ ρ σ : DensityMatrix I, ρ.matrix.PosDef ∧ σ.matrix.PosDef ∧
        jeffreys (N.output ρ) (N.output σ) < jeffreys (M.output ρ) (M.output σ) := by
  constructor
  · rintro ⟨s,hs⟩
    by_contra! h
    exact hs.not_ge ((jensen_iff M N).mp (jensen_of_convex_line (objective_continuous M N)
      (convex_of_order M N hM hN h)) s)
  · rintro ⟨ρ,σ,hρ,hσ,h⟩
    exact witness_of_jeffreys M N ρ σ (hM _ hρ) (hM _ hσ) (hN _ hρ) (hN _ hσ) h

end CapacityPositivity.SlopeTest
end
end

/- Positivity.Preparation -/
section
/-!
# Preparation channels with quantum memory

Measure the input basis and prepare a specified density matrix for each
letter. The columns of its positive square root give the Kraus operators.
With a memory, each prepared state acquires its corresponding diagonal
block of the input. A single positive definite summand guarantees that
the joint output is positive definite.
-/

noncomputable section
namespace CapacityPositivity.Preparation

open Nonadditivity Entropy Channels
open Telescoping ClassicalCopy
open scoped Matrix ComplexOrder Kronecker

variable {I O L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype L] [DecidableEq L]

private def operator (S : I → DensityMatrix O) (p : I × O) : Matrix O I ℂ :=
  Matrix.of fun b a => if p.1 = a then Split.root (S p.1) b p.2 else 0

omit [Fintype I] in
private theorem complete_letter (S : I → DensityMatrix O) (i : I) :
    ∑ y : O, (operator S (i,y))ᴴ * operator S (i,y) = Matrix.single i i 1 := by
  ext a c : 1
  by_cases ha : i = a
  · subst a
    by_cases hc : i = c
    · subst c
      have hn := (congrArg Matrix.trace (Split.root_gram (S i))).trans (S i).normalized
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, operator,
        Matrix.of_apply, if_true, Matrix.single_apply_same]
      rw [Finset.sum_comm]
      simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        mul_comm] using hn
    · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, operator, hc]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, operator, ha]

/-- A Kraus realization with one environment index for the measured letter
and a second for the column of the prepared state's square root. -/
def channel (S : I → DensityMatrix O) : KrausChannel I O (I × O) where
  kraus := operator S
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [complete_letter]
    exact Matrix.sum_single_one

theorem kraus (S : I → DensityMatrix O) (i : I) (y b : O) (a : I) :
    (channel S).kraus (i,y) b a = if i = a then Split.root (S i) b y else 0 := rfl

theorem map (S : I → DensityMatrix O) (X : Matrix I I ℂ) :
    (channel S).map X = ∑ i, X i i • (S i).matrix := by
  rw [KrausChannel.map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext b c : 1
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Split.root_gram (S i),
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus, ite_mul, apply_ite]
  ring

theorem kills (S : I → DensityMatrix O) : Kills (channel S) := by
  intro i j hij
  rw [map]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : ¬(i = a ∧ j = a) := fun he => hij (he.1.trans he.2.symm)
  simp [h]

def block (ρ : DensityMatrix (I × L)) (i : I) : Matrix L L ℂ :=
  ρ.matrix.submatrix (fun l => (i,l)) (fun l => (i,l))

theorem block_psd (ρ : DensityMatrix (I × L)) (i : I) : (block ρ i).PosSemidef :=
  ρ.positive.submatrix _

theorem block_pd (ρ : DensityMatrix (I × L)) (hρ : ρ.matrix.PosDef) (i : I) :
    (block ρ i).PosDef :=
  hρ.submatrix (show Function.Injective (fun l : L => (i,l)) from
    fun _ _ he => congrArg Prod.snd he)

theorem output (S : I → DensityMatrix O) (ρ : DensityMatrix (I × L)) :
    (((channel S).tensor (keep L)).output ρ).matrix = ∑ i, (S i).matrix ⊗ₖ block ρ i := by
  ext ⟨b,l⟩ ⟨c,u⟩ : 1
  rw [KrausChannel.output_matrix, Split.map_entry, map, Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm (ρ.matrix (i,l) (i,u)) ((S i).matrix b c)

/-- A single full-rank letter and memory block suffice, even when the
other memory blocks vanish. -/
theorem output_pd (S : I → DensityMatrix O) (ρ : DensityMatrix (I × L)) (i : I)
    (hS : (S i).matrix.PosDef) (hρ : (block ρ i).PosDef) :
    (((channel S).tensor (keep L)).output ρ).matrix.PosDef := by
  rw [output, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact (hS.kronecker hρ).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ => (S j).positive.kronecker (block_psd ρ j))

theorem faithful [Nonempty I] (S : I → DensityMatrix O) (hS : ∀ i, (S i).matrix.PosDef)
    (L : Type) [Fintype L] [DecidableEq L] :
    SlopeTest.Faithful ((channel S).tensor (keep L)) := by
  intro ρ hρ
  rw [output]
  exact Matrix.posDef_sum Finset.univ_nonempty fun i _ => (hS i).kronecker (block_pd ρ hρ i)

end CapacityPositivity.Preparation
end
end

/- Positivity.Coordinates -/
section
/-!
# The two memory bases of the comparison

The endpoint marginals need not commute. We diagonalize each in its
own basis. The displacement is expressed between those two bases, so
its left and right matrix indices still each range over the memory.
-/

noncomputable section
namespace CapacityPositivity

open Nonadditivity Entropy Preparation
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

structure Marginal (I L : Type) [Fintype I] [DecidableEq L] where
  x : L → ℝ
  part : I → Matrix L L ℂ
  pos : ∀ a, 0 < x a
  psd : ∀ i, (part i).PosSemidef
  total : ∑ i, part i = diagonal (fun a => (x a : ℂ))

structure Coordinates (I L : Type) [Fintype I] [DecidableEq L] where
  row : Marginal I L
  col : Marginal I L
  diff : I → Matrix L L ℂ

variable {I L : Type} [Fintype I] [Fintype L] [DecidableEq L]

namespace Marginal

def scale (p : Marginal I L) : Matrix L L ℂ :=
  diagonal fun a => ((Real.sqrt (p.x a))⁻¹ : ℝ)

def effect (p : Marginal I L) (i : I) := p.scale * p.part i * p.scale

omit [Fintype L] in
theorem scale_star (p : Marginal I L) : p.scaleᴴ = p.scale := by
  simp [scale]

theorem effect_psd (p : Marginal I L) (i : I) : (p.effect i).PosSemidef := by
  simpa only [effect, scale_star] using (p.psd i).conjTranspose_mul_mul_same p.scale

theorem sum_effect (p : Marginal I L) : ∑ i, p.effect i = 1 := by
  simp only [effect, ← Matrix.sum_mul, ← Matrix.mul_sum, p.total, scale,
    diagonal_mul_diagonal]
  rw [← diagonal_one]
  apply congrArg diagonal
  funext a
  have ha := Real.sqrt_pos.mpr (p.pos a)
  have he := Real.sq_sqrt (p.pos a).le
  change _ = (1 : ℂ)
  norm_cast
  field_simp
  nlinarith

theorem filtered (p : Marginal I L) :
    (∀ i, (localFilter p.x (p.effect i)).PosSemidef) ∧
    ∑ i, localFilter p.x (p.effect i) = 1 :=
  localFilter_povm p.pos p.effect_psd p.sum_effect

theorem exists_basis [Nonempty I] [DecidableEq I] (ρ : DensityMatrix (I × L))
    (hρ : ρ.matrix.PosDef) :
    ∃ (p : Marginal I L) (U : unitary (Matrix L L ℂ)),
      ∀ i, p.part i = U.valᴴ * block ρ i * U.val := by
  let M := ∑ i, block ρ i
  have h : M.PosDef := Matrix.posDef_sum Finset.univ_nonempty fun i _ => block_pd ρ hρ i
  let U := h.1.eigenvectorUnitary
  have ht : ∑ i, U.valᴴ * block ρ i * U.val =
      diagonal fun a => (h.1.eigenvalues a : ℂ) := by
    have he : M = U.val * diagonal (fun a => (h.1.eigenvalues a : ℂ)) * U.valᴴ :=
      h.1.spectral_theorem
    have hu : U.valᴴ * U.val = 1 := U.property.1
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    change U.valᴴ * M * U.val = _
    conv => lhs; rw [he]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  exact ⟨⟨_,_,h.eigenvalues_pos,fun i => (block_psd ρ i).conjTranspose_mul_mul_same U.val,
    ht⟩,U,fun _ => rfl⟩

end Marginal

namespace Coordinates

def Represents [DecidableEq I] (C : Coordinates I L) (ρ σ : DensityMatrix (I × L))
    (U V : unitary (Matrix L L ℂ)) : Prop :=
  (∀ i, C.row.part i = U.valᴴ * block ρ i * U.val) ∧
  (∀ i, C.col.part i = V.valᴴ * block σ i * V.val) ∧
  ∀ i, C.diff i = U.valᴴ * (block ρ i - block σ i) * V.val

theorem exists_representation [Nonempty I] [DecidableEq I] (ρ σ : DensityMatrix (I × L))
    (hρ : ρ.matrix.PosDef) (hσ : σ.matrix.PosDef) :
    ∃ (C : Coordinates I L) (U V : unitary (Matrix L L ℂ)), C.Represents ρ σ U V := by
  obtain ⟨p,U,hU⟩ := Marginal.exists_basis ρ hρ
  obtain ⟨q,V,hV⟩ := Marginal.exists_basis σ hσ
  exact ⟨⟨p,q,fun i => U.valᴴ * (block ρ i - block σ i) * V.val⟩,U,V,hU,hV,fun _ => rfl⟩

end Coordinates
end CapacityPositivity
end
end

/- Positivity.Normalized -/
section
/-!
# Normalization of the two-sided pencil

The two weighted effects sum to complementary diagonal matrices.
Their joint sum is the identity. The centered vectors therefore sum
to zero even when the endpoint marginals are distinct.
-/

noncomputable section
namespace CapacityPositivity.Coordinates

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Kronecker

variable {I L : Type} [Fintype I] [Fintype L] [DecidableEq L]

def den (C : Coordinates I L) (s : ℝ) (p : L × L) : ℝ :=
  (1-s) * C.row.x p.1 + s * C.col.x p.2

def h (C : Coordinates I L) (s : ℝ) (p : L × L) : ℝ :=
  (1-s) * C.row.x p.1 / C.den s p

def j (C : Coordinates I L) (s : ℝ) (p : L × L) : ℝ := 1 - C.h s p

def W (C : Coordinates I L) (s : ℝ) : Matrix (L × L) (L × L) ℂ :=
  FilterVector.diag fun p => (Real.sqrt (C.den s p))⁻¹

def A (C : Coordinates I L) (s : ℝ) (i : I) :=
  C.W s * ((1-s) • (C.row.part i ⊗ₖ (1 : Matrix L L ℂ))) * C.W s

def B (C : Coordinates I L) (s : ℝ) (i : I) :=
  C.W s * (s • ((1 : Matrix L L ℂ) ⊗ₖ (C.col.part i)ᵀ)) * C.W s

def raw (C : Coordinates I L) (s : ℝ) (i : I) :=
  C.W s *ᵥ (fun p => C.diff i p.1 p.2)

def total (C : Coordinates I L) (s : ℝ) := ∑ i, C.raw s i

def v (C : Coordinates I L) (s : ℝ) (i : I) :=
  C.raw s i - (C.A s i + C.B s i) *ᵥ C.total s

variable (C : Coordinates I L) {s : ℝ}

section Scalar
omit [Fintype L]

theorem den_pos (hs : s ∈ Set.Ioo (0:ℝ) 1) (p : L × L) : 0 < C.den s p :=
  add_pos (mul_pos (sub_pos.mpr hs.2) (C.row.pos _)) (mul_pos hs.1 (C.col.pos _))

theorem j_eq (hs : s ∈ Set.Ioo (0:ℝ) 1) (p : L × L) :
    C.j s p = s * C.col.x p.2 / C.den s p := by
  rw [j, h, one_sub_div (C.den_pos hs p).ne']
  simp [den]

theorem h_mem (hs : s ∈ Set.Ioo (0:ℝ) 1) (p : L × L) : C.h s p ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨div_pos (mul_pos (sub_pos.mpr hs.2) (C.row.pos _)) (C.den_pos hs p), ?_⟩
  rw [h, div_lt_one (C.den_pos hs p), den]
  exact lt_add_of_pos_right _ (mul_pos hs.1 (C.col.pos _))

theorem j_mem (hs : s ∈ Set.Ioo (0:ℝ) 1) (p : L × L) : C.j s p ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (C.h_mem hs p).2, sub_lt_self _ (C.h_mem hs p).1⟩

theorem W_star (s : ℝ) : (C.W s)ᴴ = C.W s := by
  rw [W, FilterVector.diag, diagonal_conjTranspose]
  apply congrArg diagonal
  funext p
  simp

end Scalar

theorem A_psd (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : I) : (C.A s i).PosSemidef := by
  unfold A
  nth_rw 1 [← C.W_star s]
  exact (((C.row.psd i).kronecker PosSemidef.one).smul
    (sub_nonneg.mpr hs.2.le)).conjTranspose_mul_mul_same _

theorem B_psd (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : I) : (C.B s i).PosSemidef := by
  unfold B
  nth_rw 1 [← C.W_star s]
  exact ((PosSemidef.one.kronecker (C.col.psd i).transpose).smul
    hs.1.le).conjTranspose_mul_mul_same _

private theorem root_id {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    Real.sqrt (t*x/y) * (Real.sqrt x)⁻¹ = Real.sqrt t * (Real.sqrt y)⁻¹ := by
  rw [Real.sqrt_div (mul_pos ht hx).le, Real.sqrt_mul ht.le]
  have hn := Real.sqrt_pos.mpr hx
  field_simp

private theorem entry {x y a b t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (u v : ℂ) :
    (↑((Real.sqrt a)⁻¹) : ℂ) * (↑t * (u * v)) * ↑((Real.sqrt b)⁻¹) =
      ↑(Real.sqrt (t*x/a)) * (↑((Real.sqrt x)⁻¹) * u * ↑((Real.sqrt y)⁻¹) * v) *
        ↑(Real.sqrt (t*y/b)) := by
  have he : (Real.sqrt (t*x/a) : ℂ) * (↑((Real.sqrt x)⁻¹) : ℂ) =
      (Real.sqrt t : ℂ) * (↑((Real.sqrt a)⁻¹) : ℂ) := by
    exact_mod_cast root_id hx ha ht
  have hf : (Real.sqrt (t*y/b) : ℂ) * (↑((Real.sqrt y)⁻¹) : ℂ) =
      (Real.sqrt t : ℂ) * (↑((Real.sqrt b)⁻¹) : ℂ) := by
    exact_mod_cast root_id hy hb ht
  have hg : (Real.sqrt t : ℂ)^2 = ↑t := by exact_mod_cast Real.sq_sqrt ht.le
  symm
  calc
    _ = (↑(Real.sqrt (t*x/a)) * ↑((Real.sqrt x)⁻¹)) *
        (↑(Real.sqrt (t*y/b)) * ↑((Real.sqrt y)⁻¹)) * u * v := by ring
    _ = _ := by rw [he, hf, ← hg]; ring

theorem A_eq (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : I) :
    C.A s i = Z (C.h s) (C.row.effect i ⊗ₖ (1 : Matrix L L ℂ)) := by
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  simp only [A, W, Z, root, FilterVector.diag, mul_diagonal, diagonal_mul, Matrix.smul_apply,
    Complex.real_smul, kronecker_apply, Marginal.effect, Marginal.scale]
  exact entry (C.row.pos a) (C.row.pos u) (C.den_pos hs (a,b)) (C.den_pos hs (u,w))
    (sub_pos.mpr hs.2) _ _

theorem B_eq (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : I) :
    C.B s i = Z (C.j s) ((1 : Matrix L L ℂ) ⊗ₖ (C.col.effect i)ᵀ) := by
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  simp only [B, W, Z, root, FilterVector.diag, mul_diagonal, diagonal_mul, Matrix.smul_apply,
    Complex.real_smul, kronecker_apply, Marginal.effect, Marginal.scale, transpose_apply,
    C.j_eq hs]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    entry (C.col.pos b) (C.col.pos w) (C.den_pos hs (a,b)) (C.den_pos hs (u,w))
      hs.1 (C.col.part i w b) ((1 : Matrix L L ℂ) a u)

private theorem sum_Z {α : Type} [Fintype α] [DecidableEq α]
    (k : α → ℝ) (hk : ∀ p, 0 ≤ k p) (T : I → Matrix α α ℂ) (ht : ∑ i, T i = 1) :
    ∑ i, Z k (T i) = FilterVector.diag k := by
  simp only [Z, ← Matrix.sum_mul, ← Matrix.mul_sum, ht, Matrix.mul_one, root,
    FilterVector.diag_mul]
  simp only [← sq, Real.sq_sqrt (hk _)]

theorem sum_A (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∑ i, C.A s i = FilterVector.diag (C.h s) := by
  simp_rw [C.A_eq hs]
  apply sum_Z _ (fun p => (C.h_mem hs p).1.le)
  conv => rhs; rw [← one_kronecker_one (m := L) (n := L)]
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  rw [Matrix.sum_apply]
  simp only [kronecker_apply, ← Finset.sum_mul, ← Matrix.sum_apply, C.row.sum_effect]

theorem sum_B (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∑ i, C.B s i = FilterVector.diag (C.j s) := by
  simp_rw [C.B_eq hs]
  apply sum_Z _ (fun p => (C.j_mem hs p).1.le)
  conv => rhs; rw [← one_kronecker_one (m := L) (n := L)]
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  rw [Matrix.sum_apply]
  simp only [kronecker_apply, transpose_apply, ← Finset.mul_sum,
    ← Matrix.sum_apply, C.col.sum_effect, one_apply, eq_comm]

theorem sum_AB (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∑ i, (C.A s i + C.B s i) = 1 := by
  rw [Finset.sum_add_distrib, C.sum_A hs, C.sum_B hs, FilterVector.diag, FilterVector.diag,
    diagonal_add]
  simp only [j, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel, diagonal_one]

theorem sum_v (hs : s ∈ Set.Ioo (0:ℝ) 1) : ∑ i, C.v s i = 0 := by
  simp only [v, Finset.sum_sub_distrib, ← Matrix.sum_mulVec, C.sum_AB hs, one_mulVec,
    total, sub_self]

end CapacityPositivity.Coordinates
end
end

/- Positivity.Readout -/
section
/-!
# Reading the memory operators at an edge

There are a ordinary letters and two auxiliary letters. The cycle code
uses zero for the sum and positive integers for individual letters. The
ordinary letters occupy the first a positions. A word index outside the
ordinary range is interpreted as the sum.
-/

noncomputable section
namespace CapacityPositivity.Readout

open FilterVector CapacityPositivity.Cycle
open scoped Matrix MatrixOrder ComplexOrder

variable {a d n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

def ordinary (i : Fin a) : Fin (a+2) := ⟨i.val, by omega⟩
def plus (a : ℕ) : Fin (a+2) := ⟨a,by omega⟩
def safe (a i : ℕ) := if i ≤ a then i else 0
def word (a : ℕ) (w : List ℕ) := (a+1) :: (a+1) :: w.map (safe a)

def labels (a : ℕ) : Words.Atom → List ℕ
  | .inl w => word a w
  | .inr (i,j) => [a+1,safe a i,a+1,safe a j]

def divisor : Words.Atom → ℕ
  | .inl _ => 2
  | .inr _ => 8

theorem labels_length (a : ℕ) (p : Words.Atom) : 2 ≤ (labels a p).length := by
  cases p with
  | inl w => simp [labels, word]
  | inr x => rcases x with ⟨i,j⟩; simp [labels]

theorem pick_bounds {M : Type} [Fintype M] [DecidableEq M] (X Y : Fin d → Matrix M M ℂ)
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) (ht : ∑ i, (X i + Y i) = 1) (r : ℕ) :
    0 ≤ pick X r ∧ pick X r ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · split
    · exact hx i
    · exact le_rfl
  · rw [← ht]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_right (hy i)
    · exact add_nonneg (hx i) (hy i)

variable (C : Coordinates (Fin (a+2)) L) {s : ℝ}

theorem left_bounds (hs : s ∈ Set.Ioo (0:ℝ) 1) (r : ℕ) :
    0 ≤ pick (C.A s) r ∧ pick (C.A s) r ≤ 1 :=
  pick_bounds _ _ (fun i => (C.A_psd hs i).nonneg) (fun i => (C.B_psd hs i).nonneg)
    (C.sum_AB hs) r

theorem right_bounds (hs : s ∈ Set.Ioo (0:ℝ) 1) (r : ℕ) :
    0 ≤ pick (C.B s) r ∧ pick (C.B s) r ≤ 1 :=
  pick_bounds _ _ (fun i => (C.B_psd hs i).nonneg) (fun i => (C.A_psd hs i).nonneg)
    (by simpa only [add_comm] using C.sum_AB hs) r

def A (s : ℝ) (i : ℕ) := pick (C.A s) (safe a i)
def B (s : ℝ) (i : ℕ) := pick (C.B s) (safe a i)

def V (s : ℝ) := length (C.v s (plus a))
def R (s : ℝ) := Real.sqrt (∑ i : Fin a, length (C.v s (ordinary i)) ^ 2)

theorem R_sq (s : ℝ) : R C s ^ 2 = ∑ i : Fin a, length (C.v s (ordinary i)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem R_zero (s : ℝ) (hv : ∀ i : Fin a, C.v s (ordinary i) = 0) : R C s = 0 := by
  simp [R, hv, FilterVector.length]

theorem R_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) (r : ℕ) (hr : r ≤ a) :
    length (pick (C.v s) r) ≤ R C s := by
  cases r with
  | zero =>
    rw [pick_zero, C.sum_v hs]
    simp [FilterVector.length, R]
  | succ r =>
    let i : Fin a := ⟨r,by omega⟩
    change length (pick (C.v s) ((ordinary i).val+1)) ≤ _
    rw [pick_letter]
    apply (sq_le_sq₀ (length_nonneg _) (show 0 ≤ R C s from Real.sqrt_nonneg _)).mp
    rw [R_sq]
    exact Finset.single_le_sum (f := fun j : Fin a => length (C.v s (ordinary j)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable [NeZero n]

def factorAt (s : ℝ) (l : Fin n → ℕ) :=
  factor (fun i => pick (C.A s) (l i)) (fun i => pick (C.B s) (l i))

def endpoint (s : ℝ) (l : Fin n → ℕ) (i : Fin n) :=
  Bundle.tensor (adj i) (pick (C.v s) (l i))

theorem factor_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) (hn : 2 ≤ n) (l : Fin n → ℕ)
    (i : Fin n) (x : (Fin n × Fin n) × L × L → ℂ) :
    length (factorAt C s l i *ᵥ x) ≤ 2 * length x :=
  Cycle.factor_bound _ _ (fun j => (left_bounds C hs (l j)).1)
    (fun j => (left_bounds C hs (l j)).2) (fun j => (right_bounds C hs (l j)).1)
    (fun j => (right_bounds C hs (l j)).2) hn i x

theorem marked_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) (hn : 2 ≤ n) (l : Fin n → ℕ)
    (b : Fin n) (hl : ∀ i, if i = 0 ∨ i = b then l i = a+1 else l i ≤ a) :
    ∃ w, endpoint C s l = endpoints 0 b (C.v s (plus a)) + w ∧
      ∀ i, length (w i) ≤ 2 * R C s := by
  let w := fun i => if i = 0 ∨ i = b then 0 else endpoint C s l i
  refine ⟨w,?_,?_⟩
  · funext i
    by_cases hi : i = 0 ∨ i = b
    · have hl' : l i = (plus a).val + 1 := by simpa only [if_pos hi, plus] using hl i
      simp only [Pi.add_apply, w, endpoints, if_pos hi, add_zero, endpoint, hl', pick_letter]
    · simp [w, endpoints, hi]
  · intro i
    by_cases hi : i = 0 ∨ i = b
    · have hr : 0 ≤ R C s := Real.sqrt_nonneg _
      simpa [w, hi, FilterVector.length] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr)
    · simp only [w, if_neg hi]
      exact (tensor_bound hn i _).trans
        (mul_le_mul_of_nonneg_left (R_bound C hs (l i) (by simpa only [if_neg hi] using hl i)) (by norm_num))

end CapacityPositivity.Readout
end
end

/- Positivity.Atom -/
section
/-!
# The two edge patterns

Adjacent marks give the sum of the two ordered words. Opposite marks
on a square give the symmetric mixed term. Two parallel marked edges
suffice for the empty word and for the individual squared norms.
-/

noncomputable section
namespace CapacityPositivity.Readout

open FilterVector CapacityPositivity.Cycle
open scoped Matrix MatrixOrder ComplexOrder Fin.NatCast

variable {a n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

theorem word_length (a : ℕ) (w : List ℕ) : (word a w).length = w.length + 2 := by
  simp [word]

theorem safe_le (a i : ℕ) : safe a i ≤ a := by unfold safe; split <;> omega

theorem word_mark (a : ℕ) (w : List ℕ) [NeZero (word a w).length]
    (i : Fin (word a w).length) :
    if i = 0 ∨ i = 0+1 then (word a w).get i = a+1 else (word a w).get i ≤ a := by
  have hn : 1 < (word a w).length := by rw [word_length]; omega
  have h1 : (1 : Fin (word a w).length).val = 1 := Nat.mod_eq_of_lt hn
  rw [zero_add]
  split
  · rename_i hi
    rcases hi with rfl | rfl
    · rfl
    · change (word a w)[(1 : Fin (word a w).length).val] = _
      simp only [h1]
      rfl
  · rename_i hi
    have hl : 2 ≤ i.val := by
      simp only [← Fin.val_inj, Fin.val_zero, h1] at hi
      omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
    rw [add_comm] at hj
    change (word a w)[i.val] ≤ a
    simp only [hj]
    simp only [word, List.getElem_cons_succ, List.getElem_map]
    exact safe_le _ _

theorem read_word {α : Type} (a : ℕ) (w : List ℕ) [NeZero (word a w).length] (f : ℕ → α) :
    (run (0+1+1 : Fin (word a w).length) ((word a w).length-2)).map
      (fun i => f ((word a w).get i)) = w.map (fun i => f (safe a i)) := by
  apply List.ext_getElem
  · simp only [List.length_map, run_length, word_length, Nat.add_sub_cancel]
  intro i hi hj
  rw [List.getElem_map, List.getElem_map]
  have hn := word_length a w
  have hi' : i+2 < (word a w).length := by simp only [List.length_map] at hj; omega
  have h1 : (1 : Fin (word a w).length).val = 1 := Nat.mod_eq_of_lt (show 1 < (word a w).length by omega)
  have hx (h : i < (run (0+1+1 : Fin (word a w).length) ((word a w).length-2)).length) :
      ((run (0+1+1 : Fin (word a w).length) ((word a w).length-2))[i]'h).val = i+2 := by
    simp only [run, List.getElem_ofFn, zero_add, Fin.val_add, h1, Fin.val_natCast]
    rw [Nat.mod_eq_of_lt (show 1+1 < (word a w).length by omega),
      Nat.mod_eq_of_lt (show i < (word a w).length by omega),
      Nat.mod_eq_of_lt (show 1+1+i < (word a w).length by omega)]
    omega
  simp only [List.get_eq_getElem, hx]
  simp only [word, List.getElem_cons_succ, List.getElem_map]

theorem marked {s : ℝ} (C : Coordinates (Fin (a+2)) L) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    [NeZero n] (hn : 2 ≤ n) (l : Fin n → ℕ) (b : Fin n)
    (hl : ∀ i, if i = 0 ∨ i = b then l i = a+1 else l i ≤ a)
    {h : ℝ} (hh : 0 < h) (ht : h * (2*n) ≤ 1/2)
    {f : Finset (Fin n) → ℝ} (he : Evaluates (factorAt C s l) (endpoint C s l) h f)
    {c T : ℝ} (hc : 1 ≤ c)
    (hd : difference (powerValue (factorAt C s l) (endpoints 0 b (C.v s (plus a)))
      (endpoints 0 b (C.v s (plus a))) (n-2)) = c*T) :
    |Cycle.estimate h f / c - T| ≤ (budget n : ℝ) * remainder h (V C s) (R C s) := by
  obtain ⟨w,hw,hw'⟩ := marked_bound C hs hn l b hl
  rw [hw] at he
  apply estimate_scaled _ _ w (Nat.sub_add_cancel hn) hh ht (length_nonneg _)
    (Real.sqrt_nonneg _) _ hw' (Readout.factor_bound C hs hn l) he hc hd
  intro i
  unfold endpoints
  split
  · exact tensor_bound hn i _
  · simp [length]

variable (C : Coordinates (Fin (a+2)) L) {s : ℝ}

theorem atom_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) (p : Words.Atom)
    [NeZero (labels a p).length]
    {h : ℝ} (hh : 0 < h) (ht : h * (2*(labels a p).length) ≤ 1/2)
    {f : Finset (Fin (labels a p).length) → ℝ}
    (he : Evaluates (factorAt C s (labels a p).get) (endpoint C s (labels a p).get) h f) :
    |Cycle.estimate h f / divisor p - Words.atom (A C s) (B C s) (C.v s (plus a)) p| ≤
      (budget (labels a p).length : ℝ) * remainder h (V C s) (R C s) := by
  have ha (r : ℕ) := (Matrix.nonneg_iff_posSemidef.mp (left_bounds C hs r).1).1
  have hb (r : ℕ) := (Matrix.nonneg_iff_posSemidef.mp (right_bounds C hs r).1).1
  cases p with
  | inl w =>
    have hn : 2 ≤ (word a w).length := by rw [word_length]; omega
    have : NeZero (word a w).length := ⟨by omega⟩
    apply marked C hs hn (word a w).get (0+1) (word_mark a w) hh ht he
      (by norm_num [divisor])
    have hd := adjacent_difference_two (fun i => pick (C.A s) ((word a w).get i))
      (fun i => pick (C.B s) ((word a w).get i))
      (fun i => ha _) (fun i => hb _) 0 hn (C.v s (plus a))
    simp only [read_word a w (pick (C.A s)), read_word a w (pick (C.B s))] at hd
    simp only [divisor, Nat.cast_ofNat, Words.atom, pair]
    exact hd
  | inr ij =>
    rcases ij with ⟨i,j⟩
    let l := (labels a (.inr (i,j))).get
    have hl : ∀ e : Fin 4, if e = 0 ∨ e = 2 then l e = a+1 else l e ≤ a := by
      intro e
      fin_cases e
      · rw [if_pos (by decide)]; rfl
      · rw [if_neg (by decide)]; exact safe_le a i
      · rw [if_pos (by decide)]; rfl
      · rw [if_neg (by decide)]; exact safe_le a j
    apply marked C hs (by decide : 2 ≤ 4) l 2 hl hh ht he (by norm_num [divisor])
    have hd := opposite_difference (fun e => pick (C.A s) (l e)) (fun e => pick (C.B s) (l e))
      (fun e => ha _) (fun e => hb _) (C.v s (plus a))
    unfold factorAt
    rw [hd]
    simp only [divisor, Nat.cast_ofNat, Words.atom, Complex.add_re, pair]
    rfl

theorem norm_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : Fin a)
    {h : ℝ} (hh : 0 < h) (ht : h * (2*(2:ℝ)) ≤ 1/2)
    {f : Finset (Fin 2) → ℝ}
    (he : Evaluates (factorAt C s (fun _ : Fin 2 => i.val+1))
      (endpoint C s (fun _ : Fin 2 => i.val+1)) h f) :
    |Cycle.estimate h f / 4 - length (C.v s (ordinary i)) ^ 2| ≤
      (budget 2 : ℝ) * (h * length (C.v s (ordinary i)) ^ 2) := by
  let l := fun _ : Fin 2 => i.val+1
  let v := C.v s (ordinary i)
  have hd := adjacent_difference_two (fun e => pick (C.A s) (l e))
    (fun e => pick (C.B s) (l e))
    (fun e => (Matrix.nonneg_iff_posSemidef.mp (left_bounds C hs _).1).1)
    (fun e => (Matrix.nonneg_iff_posSemidef.mp (right_bounds C hs _).1).1)
    0 le_rfl v
  have hg : endpoint C s l = endpoints 0 (0+1) v := by
    funext e
    have hmark : e = 0 ∨ e = 0+1 := by fin_cases e <;> decide
    change Bundle.tensor _ (pick (C.v s) ((ordinary i).val + 1)) = _
    rw [endpoints, if_pos hmark, pick_letter]
  have hd' : difference (powerValue (factorAt C s l) (endpoint C s l) (endpoint C s l) 0) =
      4 * length v^2 := by
    rw [hg, factorAt, hd]
    simp only [show 2-2 = 0 by rfl, run_zero, List.map_nil, List.prod_nil, Matrix.add_mulVec,
      Matrix.one_mulVec, dotProduct_add, Complex.add_re, ← pair_self, pair]
    ring
  have err := estimate_scaled (factorAt C s l) (endpoint C s l) 0
    (k := 0) (V := length v) (R := 0) rfl hh (by simpa using ht)
    (length_nonneg _) le_rfl
    (fun e => by
      change length (Bundle.tensor _ (pick (C.v s) ((ordinary i).val + 1))) ≤ _
      rw [pick_letter]
      exact tensor_bound le_rfl e v)
    (fun e => by simp [length]) (Readout.factor_bound C hs le_rfl l)
    (by rw [add_zero]; exact he) (by norm_num : (1:ℝ) ≤ 4) hd'
  simpa only [remainder, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, zero_add]
    using err

end CapacityPositivity.Readout
end
end


