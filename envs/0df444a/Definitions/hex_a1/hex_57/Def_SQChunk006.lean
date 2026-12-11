-- Prove2me | Definitions.hex_a1.hex_57.Def_SQChunk006
-- name    : SQChunk006
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:05:45.110576+00:00
-- url     : https://prove2.me/theorems/a15769d0-07a5-5f20-a4e2-bf7a082d2084
-- title:
--   Square exponentiation chunk 06
-- statement:
--   Chunk 06 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk005.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_06.metadata.json.

import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Definitions.hex_ad.hex_5b.Def_SQChunk005
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Integral.Interpolation -/
/-! # Polynomial interpolation over algebraic integers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral
open Finset Polynomial Matrix
open scoped Classical

theorem unit_nodes (n : ℕ) : ∃ v : Fin n → O,
    IsUnit (vandermonde v).det ∧ ∀ i, IsUnit (v i) := by
  obtain ⟨x, hx, h⟩ := nodes n
  exact ⟨_, h, fun i => hx.pow i.val⟩

def weight {n : ℕ} (v : Fin n → O) (i : Fin n) (d : ℕ) :=
  if h : d < n then (vandermonde v)⁻¹ ⟨d, h⟩ i else 0

theorem interpolate {n : ℕ} (v : Fin n → O) (h : IsUnit (vandermonde v).det)
    (p : Polynomial O) (d : ℕ) (hd : p.degree < Fintype.card (Fin n)) :
    p.coeff d = ∑ i, p.eval (v i) * weight v i d := by
  rw [Fintype.card_fin] at hd
  by_cases hd' : d < n
  · by_cases hp : p = 0
    · simp [hp]
    let a (i : Fin n) := p.coeff i.val
    let b (i : Fin n) := p.eval (v i)
    have he : (vandermonde v).mulVec a = b := by
      funext i
      unfold b
      rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hp).mpr hd), ← Fin.sum_univ_eq_sum_range]
      change (∑ j : Fin n, v i ^ j.val * a j) = ∑ j : Fin n, a j * v i ^ j.val
      exact sum_congr rfl (fun j _ => mul_comm (v i ^ j.val) (a j))
    have hh : (vandermonde v)⁻¹.mulVec b = a := by
      rw [← he, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
    have heq := congrFun hh ⟨d, hd'⟩
    simpa only [a, b, weight, dif_pos hd', Matrix.mulVec, dotProduct, mul_comm] using heq.symm
  · simp only [weight, dif_neg hd', mul_zero, sum_const_zero]
    exact coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast Nat.le_of_not_gt hd'))

/-- These integer powers are used only on units, apart from
nonnegative exponents. -/
scoped instance : Pow O ℤ := ⟨fun x i => if h : IsUnit x then ((h.unit ^ i : Oˣ) : O) else x ^ i.toNat⟩

theorem upow_add {x : O} (h : IsUnit x) (i j : ℤ) : x ^ (i + j) = x ^ i * x ^ j := by
  change (if h : IsUnit x then ((h.unit ^ (i + j) : Oˣ) : O) else _) =
    (if h : IsUnit x then ((h.unit ^ i : Oˣ) : O) else _) * (if h : IsUnit x then ((h.unit ^ j : Oˣ) : O) else _)
  simp only [dif_pos h, zpow_add, Units.val_mul]

theorem upow_nat (x : O) (i : ℕ) : x ^ (i : ℤ) = x ^ i := by
  change (if h : IsUnit x then ↑(h.unit ^ (i : ℤ)) else x ^ _) = _
  split <;> simp

/-- Shift signed exponents into a range of length six times the
branch count. Interpolation extracts the central coefficient. -/
theorem phases {M : ℕ} (_hM : 0 < M) :
    ∃ (ζ : O) (w : Fin (6 * M) → O), IsUnit ζ ∧
      ∀ e : ℤ, -(3 * (M : ℤ)) < e → e < 3 * (M : ℤ) →
        (∑ r : Fin (6 * M), w r * ζ ^ ((r : ℤ) * e)) = if e = 0 then 1 else 0 := by
  obtain ⟨ζ, hζ, h⟩ := nodes (6 * M)
  let v := fun i : Fin (6 * M) => ζ ^ i.val
  refine ⟨ζ, fun i => weight v i (3 * M) * ζ ^ ((i : ℤ) * (3 * M)), hζ, fun e hlo hhi => ?_⟩
  let n := (3 * (M : ℤ) + e).toNat
  have hn : (n : ℤ) = 3 * M + e := by unfold n; omega
  have hc := interpolate v h (X ^ n) (3 * M) (by
    rw [degree_X_pow, Fintype.card_fin]
    exact_mod_cast (show n < 6 * M by omega))
  rw [coeff_X_pow] at hc
  simp only [eval_pow, eval_X] at hc
  calc
    _ = ∑ i, v i ^ n * weight v i (3 * M) := by
      apply sum_congr rfl
      intro i _
      rw [mul_assoc, ← upow_add hζ, ← mul_add, ← hn, ← Nat.cast_mul, upow_nat, pow_mul, mul_comm]
    _ = _ := by rw [← hc]; congr 1; exact propext (by omega)

end OAI.LinearAlgebra.MatrixExponent.Integral

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior.Model -/
/-! # Bilinear formulas with a private product for each output -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior

/-- Coefficients of a decomposable bilinear form. -/
structure Product (F : Type*) (X Y : Type) where
  left : X → F
  right : Y → F

def Product.apply {F : Type*} [Mul F] {X Y : Type} (p : Product F X Y) (x : X) (y : Y) :=
  p.left x * p.right y

/-- Each output reads its own product and a linear combination of
common products. No other output reads the private product. -/
def Private {F : Type*} [Field F] {X Y Z : Type} (M : Z → X → Y → F) (r : ℕ) : Prop :=
  ∃ (a : Z → Product F X Y) (b : Fin r → Product F X Y) (c : Z → Fin r → F),
    ∀ z x y, M z x y = (a z).apply x y + ∑ l, c z l * (b l).apply x y

def PrivateProducts (F : Type*) [Field F] (i j k r : ℕ) : Prop :=
  Private (fun (z : Pos i j) (x : Pos i k) (y : Pos k j) =>
    if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then (1 : F) else 0) r

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile.Scale -/
section
/-!
# Dilation and the two one-coordinate slopes

Vary one width forward and the other backward by reciprocal factors.
Homogeneity gives the exact difference of the two log-prices. Taking
the limit in rational lower bounds on the increments needs no
differentiability of the two-width profile.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Filter
open scoped Topology

private theorem log_growth {x y p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h : r ≤ Real.exp (y / p) - Real.exp (x / p)) :
    p * r / (Real.exp (x / p) + r) ≤ y - x ∧ p * r / Real.exp (y / p) ≤ y - x := by
  let a := Real.exp (x / p)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < a + r := by positivity
  have hc : a + r ≤ Real.exp (y / p) := by unfold a; linarith
  have hd := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', show Real.log a = x / p from Real.log_exp _] at hd
  have he := Real.log_le_log hb hc
  rw [Real.log_exp] at he
  have heq : a / (a + r) - 1 = -r / (a + r) := by field_simp; ring
  rw [heq, neg_div] at hd
  have hlo : p * r / (a + r) ≤ y - x := by
    rw [mul_div_assoc, mul_comm, ← le_div_iff₀ hp, sub_div]
    linarith
  exact ⟨hlo, (div_le_div_of_nonneg_left (by positivity) hb hc).trans hlo⟩

theorem pair_growth (P : ℝ → ℝ → ℝ) {x y a b L M D : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hM : 0 < M) (hD : 0 ≤ D)
    (hscale : ∀ u : ℝ, 1 < u → P x (u * y) = P (x / u) y + D * Real.log u)
    (h₁ : ∀ t, y ≤ t → L * (t - y) ≤ Real.exp (P x t / a) - Real.exp (P x y / a))
    (h₂ : ∀ s, 0 < s → s ≤ x → M * (x - s) ≤ Real.exp (P x y / b) - Real.exp (P s y / b)) :
    a * y * (L / Real.exp (P x y / a)) + b * x * (M / Real.exp (P x y / b)) ≤ D := by
  let F (t : ℝ) := a * y * L / (Real.exp (P x y / a) + L * t * y) +
    b * x * M / ((1 + t) * Real.exp (P x y / b))
  have hbound (t : ℝ) (ht : 0 < t) : F t ≤ D := by
    have hu : 1 < 1 + t := by linarith
    have hx' : x / (1 + t) ≤ x := div_le_self hx.le hu.le
    have hy' : y ≤ (1 + t) * y := le_mul_of_one_le_left hy.le hu.le
    have hl := (log_growth ha (mul_nonneg hL.le (sub_nonneg.mpr hy')) (h₁ _ hy')).1
    have hr := (log_growth hb (mul_nonneg hM.le (sub_nonneg.mpr hx'))
      (h₂ _ (by positivity) hx')).2
    rw [show L * ((1 + t) * y - y) = L * t * y by ring, hscale (1 + t) hu] at hl
    have hh : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t)]
    apply le_of_mul_le_mul_right _ ht
    calc
      F t * t = a * (L * t * y) / (Real.exp (P x y / a) + L * t * y) +
          b * (M * (x - x / (1 + t))) / Real.exp (P x y / b) := by
        unfold F
        rw [show x - x / (1 + t) = x * t / (1 + t) by field_simp; ring]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ D * Real.log (1 + t) := by linarith only [hl, hr]
      _ ≤ D * t := mul_le_mul_of_nonneg_left hh hD
  have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := positivity)
  have hh : F 0 ≤ D := le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0))
    (Filter.Eventually.mono self_mem_nhdsWithin hbound)
  simpa [F, mul_div_assoc] using hh

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

/-!
# A continuum profile from integer dilations

Approximate each ray from below by a common rescaling of a lattice
point. Integer dilation makes every such lower bound valid eventually.
Slightly enlarging the target widths bounds arbitrary approximations
from above.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

structure Scaling (M : (ι → ℕ) → ℝ) : Prop where
  nonneg : ∀ L, 0 ≤ M L
  mono : Monotone M
  bound : ∀ L, M L ≤ ∑ i, (L i : ℝ)
  dilate : ∀ (k : ℕ) L, (k : ℝ) * M L ≤ M (fun i => k * L i)

private def candidates (M : (ι → ℕ) → ℝ) (t : ι → ℝ) : Set ℝ :=
  {v | ∃ L : ι → ℕ, ∃ c : ℝ, 0 < c ∧ (∀ i, c * L i < t i) ∧ v = c * M L}

def scale (M : (ι → ℕ) → ℝ) (t : ι → ℝ) := sSup (candidates M t)

namespace Scaling

variable {M : (ι → ℕ) → ℝ} (h : Scaling M) {t u : ι → ℝ} {c : ℝ}

omit [Fintype ι] in
private theorem inhabited (ht : ∀ i, 0 < t i) : (candidates M t).Nonempty :=
  ⟨1 * M 0, 0, 1, zero_lt_one, by simpa using ht, rfl⟩

include h

private theorem upper : ∑ i, t i ∈ upperBounds (candidates M t) := by
  rintro _ ⟨L, c, hc, hL, rfl⟩
  calc
    _ ≤ c * ∑ i, (L i : ℝ) := mul_le_mul_of_nonneg_left (h.bound L) hc.le
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => (hL i).le)

theorem scale_bound (ht : ∀ i, 0 < t i) : scale M t ≤ ∑ i, t i :=
  csSup_le (inhabited ht) h.upper

theorem le_scale {L : ι → ℕ} (hc : 0 < c) (hL : ∀ i, c * L i < t i) : c * M L ≤ scale M t :=
  le_csSup ⟨_, h.upper⟩ ⟨L, c, hc, hL, rfl⟩

theorem scale_nonneg (ht : ∀ i, 0 < t i) : 0 ≤ scale M t := by
  have := h.le_scale (L := 0) (t := t) zero_lt_one (by simpa using ht)
  simpa using (mul_nonneg zero_le_one (h.nonneg 0)).trans this

theorem scale_pos (ht : ∀ i, 0 < t i) {L : ι → ℕ} (hL : 0 < M L) : 0 < scale M t := by
  have he : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c * L i < t i := by
    apply eventually_all.mpr
    intro i
    have hd : Tendsto (fun c : ℝ => c * L i) (𝓝[>] 0) (𝓝 0) := by
      have h₀ : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h₀.mul_const (L i : ℝ)
    exact hd.eventually_lt_const (ht i)
  obtain ⟨c, hc, hc'⟩ := (he.and self_mem_nhdsWithin).exists
  exact (mul_pos hc' hL).trans_le (h.le_scale hc' hc)

theorem scale_mono (ht : ∀ i, 0 < t i) (htu : t ≤ u) : scale M t ≤ scale M u := by
  apply csSup_le (inhabited ht)
  rintro _ ⟨L, c, hc, hL, rfl⟩
  exact h.le_scale hc (fun i => (hL i).trans_le (htu i))

theorem scale_smul (ht : ∀ i, 0 < t i) (hc : 0 < c) : scale M (c • t) = c * scale M t := by
  have hu : ∀ i, 0 < (c • t) i := fun i => mul_pos hc (ht i)
  apply le_antisymm
  · apply csSup_le (inhabited hu)
    rintro _ ⟨L, a, ha, hL, rfl⟩
    have he : ∀ i, (a / c) * L i < t i := by
      intro i
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm (t i)]
      exact hL i
    have hh := h.le_scale (div_pos ha hc) he
    rwa [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm (scale M t)] at hh
  · rw [mul_comm, ← le_div_iff₀ hc]
    apply csSup_le (inhabited ht)
    rintro _ ⟨L, a, ha, hL, rfl⟩
    rw [le_div_iff₀ hc, mul_comm _ c, ← mul_assoc]
    apply h.le_scale (mul_pos hc ha)
    intro i
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (hL i) hc

private theorem enlarge (ht : ∀ i, 0 < t i) {b : ℝ} (hb : scale M t < b) :
    ∃ u : ι → ℝ, (∀ i, t i < u i) ∧ scale M u < b := by
  have he : ∀ᶠ c in 𝓝[>] (1 : ℝ), c * scale M t < b :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).eventually_lt_const (by simpa using hb)
  obtain ⟨c, hc, hc'⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨c • t, fun i => lt_mul_of_one_lt_left (ht i) hc', ?_⟩
  rwa [h.scale_smul ht (zero_lt_one.trans hc')]

theorem scale_continuous (ht : ∀ i, 0 < t i) : ContinuousAt (scale M) t := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨L, c, hc, hL, rfl⟩, ha'⟩ := exists_lt_of_lt_csSup (inhabited ht) ha
    have he : ∀ᶠ u in 𝓝 t, ∀ i, c * L i < u i := eventually_all.mpr
      (fun i => (continuous_apply i).continuousAt.tendsto.eventually_const_lt (hL i))
    exact he.mono fun _ hu => ha'.trans_le (h.le_scale hc hu)
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := h.enlarge ht hb
    have he : ∀ᶠ v in 𝓝 t, ∀ i, 0 < v i ∧ v i < u i := eventually_all.mpr (fun i =>
      (continuous_apply i).continuousAt.tendsto.eventually (Ioo_mem_nhds (ht i) (hu i)))
    exact he.mono fun _ hv => (h.scale_mono (fun i => (hv i).1) (fun i => (hv i).2.le)).trans_lt hu'

theorem limit (ht : ∀ i, 0 < t i) {α : Type*} {l : Filter α} {N : α → ℝ}
    (hN : Tendsto N l atTop) {L : α → ι → ℕ}
    (hL : ∀ i, Tendsto (fun n => (L n i : ℝ) / N n) l (𝓝 (t i))) :
    Tendsto (fun n => M (L n) / N n) l (𝓝 (scale M t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨W, c, hc, hW, rfl⟩, ha'⟩ := exists_lt_of_lt_csSup (inhabited ht) ha
    let k n := ⌈c * N n⌉₊
    have hk : Tendsto (fun n => (k n : ℝ) / N n) l (𝓝 c) :=
      (tendsto_nat_ceil_mul_div_atTop hc.le).comp hN
    have he : ∀ᶠ n in l, ∀ i, (k n : ℝ) / N n * W i < L n i / N n :=
      eventually_all.mpr (fun i => (hk.mul_const _).eventually_lt (hL i) (hW i))
    filter_upwards [hN.eventually_gt_atTop 0, he] with n hn he
    have hw : (fun i => k n * W i) ≤ L n := by
      intro i
      specialize he i
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn] at he
      exact_mod_cast he.le
    refine ha'.trans_le ((le_div_iff₀ hn).mpr ?_)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (h.nonneg W)).trans
      ((h.dilate _ _).trans (h.mono hw))
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := h.enlarge ht hb
    have he := eventually_all.mpr (fun i => (hL i).eventually_lt_const (hu i))
    filter_upwards [hN.eventually_gt_atTop 0, he] with n hn he
    refine lt_of_le_of_lt ?_ hu'
    rw [div_eq_inv_mul]
    apply h.le_scale (inv_pos.mpr hn)
    simpa only [← div_eq_inv_mul] using he

theorem floor_limit (ht : ∀ i, 0 < t i) :
    Tendsto (fun N : ℝ => M (fun i => ⌊N * t i⌋₊) / N) atTop (𝓝 (scale M t)) := by
  apply h.limit ht tendsto_id
  intro i
  simpa only [id_eq, mul_comm (t i)] using tendsto_nat_floor_mul_div_atTop (ht i).le

end Scaling
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

/-!
# Common slope of two coupled rows

Taking the supremum of a two-width quotient gives the common limiting
slope. A single tripling beyond the widths under test bounds that
quotient by every earlier secant, even at unequal widths.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Set

structure Curve (f g : ℝ → ℝ) (a : ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < f x
  concave : ConcaveOn ℝ (Ioi 0) f
  trip : ∀ x, 0 < x → 2 * f x + g x ≤ f (3 * x + a)

variable {f g : ℝ → ℝ} {a L x y z s t N : ℝ}

private theorem Curve.advance (h : Curve f g a) (ha : 0 < a) (hs : 0 < s) (ht : s < t)
    (hN : t ≤ N) (hL : L * (2 * N + a) = f N + g N) : L * (t - s) ≤ f t - f s := by
  have hN' : 0 < N := (hs.trans ht).trans_le hN
  have hz : N < 3 * N + a := by linarith
  have lo : L ≤ (f (3 * N + a) - f N) / (3 * N + a - N) :=
    (le_div_iff₀ (sub_pos.mpr hz)).2 (by linarith [h.trip N hN'])
  apply (le_div_iff₀ (sub_pos.mpr ht)).mp
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact lo.trans (h.concave.slope_anti_adjacent hs (hs.trans (ht.trans hz)) ht hz)
  · exact lo.trans ((h.concave.slope_anti_adjacent (hs.trans ht) (hN'.trans hz) hN hz).trans
      (h.concave.slope_anti_adjacent hs hN' ht hN))

private def ratios (f g : ℝ → ℝ) (a : ℝ) : Set ℝ :=
  {v | ∃ y z : ℝ, 0 < y ∧ 0 < z ∧ v = (f y + g z) / (y + z + a)}

def common (f g : ℝ → ℝ) (a : ℝ) := sSup (ratios f g a)

theorem common_comm (f g : ℝ → ℝ) (a : ℝ) : common f g a = common g f a := by
  unfold common
  congr 1
  ext v
  constructor <;> rintro ⟨y, z, hy, hz, rfl⟩ <;> exact ⟨z, y, hz, hy, by ring⟩

private theorem upper (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hs : 0 < s) (ht : s < t) : (f t - f s) / (t - s) ∈ upperBounds (ratios f g a) := by
  rintro _ ⟨y, z, hy, hz, rfl⟩
  let N := t + y + z
  have hN : 0 < N := by unfold N; linarith
  let L := (f N + g N) / (2 * N + a)
  have he : L * (2 * N + a) = f N + g N := div_mul_cancel₀ _ (by positivity)
  have h₁ := hf.advance ha hy (by unfold N; linarith : y < N) le_rfl he
  have h₂ := hg.advance ha hz (by unfold N; linarith : z < N) le_rfl (he.trans (add_comm _ _))
  have h₃ := hf.advance ha hs ht (by unfold N; linarith : t ≤ N) he
  refine le_trans ?_ ((le_div_iff₀ (sub_pos.mpr ht)).mpr h₃)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h₁, h₂, he])

theorem common_bound (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hy : 0 < y) (hz : 0 < z) : f y + g z ≤ common f g a * (y + z + a) := by
  apply (div_le_iff₀ (by positivity)).mp
  exact le_csSup ⟨_, upper ha hf hg zero_lt_one (by norm_num : (1 : ℝ) < 2)⟩ ⟨y, z, hy, hz, rfl⟩

theorem common_pos (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) : 0 < common f g a :=
  pos_of_mul_pos_left ((add_pos (hf.pos 1 zero_lt_one) (hg.pos 1 zero_lt_one)).trans_le
    (common_bound ha hf hg zero_lt_one zero_lt_one)) (by positivity)

theorem common_step (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hs : 0 < s) (ht : s ≤ t) : common f g a * (t - s) ≤ f t - f s := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  apply (le_div_iff₀ (sub_pos.mpr ht)).mp
  exact csSup_le ⟨_, 1, 1, zero_lt_one, zero_lt_one, rfl⟩ (upper ha hf hg hs ht)

theorem common_lower (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) (hx : 0 < x) :
    common f g a * x ≤ f x := by
  by_contra! he
  let L := common f g a
  have hL := common_pos ha hf hg
  let s := x - f x / L
  have hs : 0 < s := sub_pos.mpr ((div_lt_iff₀ hL).2 (by linarith))
  have hs' : s ≤ x := sub_le_self _ (div_nonneg (hf.pos _ hx).le hL.le)
  have h := common_step ha hf hg hs hs'
  have hh : L * (x - s) = f x := by unfold s; rw [sub_sub_cancel, mul_div_cancel₀ _ hL.ne']
  rw [hh] at h
  linarith [hf.pos _ hs]

theorem common_upper (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) (hx : 0 < x) :
    f x ≤ common f g a * (x + a) := by
  have he := common_lower ha hg hf hx
  rw [common_comm g f] at he
  linarith only [he, common_bound ha hf hg hx hx]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

section
/-!
# Strong minimum principle for a homogeneous defect

A positive value on one coordinate ray makes its integral decrease
strictly at first order under radial dilation. Telescoping the three
coordinate increments bounds any such decrease by an arbitrarily
small multiple of the dilation parameter.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Filter Set

variable {D : Vec → ℝ} {v w : Vec}

private theorem ray_vanishes (h : Regular D) (hc : Comparison D)
    (hv : Positive v) (hz : D v = 0) (k : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    D (move v k t) = 0 := by
  change ray D v k t = 0
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa
  have hn : ∀ u, 0 ≤ u → 0 ≤ ray D v k u := fun _ hu => h.nonneg _ (hv.move k hu)
  by_contra hne
  obtain ⟨B, hB, hdrop⟩ := dilation (h.continuous _ hv k) hn (by simpa)
    ⟨t, ht, (hn t ht.le).lt_of_ne' hne⟩
  obtain ⟨C, hC, hconv⟩ := h.convex v hv
  obtain ⟨E, hE, hswitch⟩ := hc v hv
  let S := v 0 + v 1 + v 2
  have hS : 0 < S := add_pos (add_pos (hv _) (hv _)) (hv _)
  have hmax (i : Fin 3) : v i ≤ S := by
    unfold S
    rw [← Fin.sum_univ_three]
    exact Finset.single_le_sum (fun j _ => (hv j).le) (Finset.mem_univ i)
  let R := B / (8 * (C * S + 1))
  have hR : 0 < R := by unfold R; positivity
  have hcost : 2 * C * S * R ≤ B / 4 := by
    have he : R * (8 * (C * S + 1)) = B := div_mul_cancel₀ _ (by positivity)
    linarith
  let r := R / (2 * Real.exp (2 * E + 4))
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2 * r ≤ R := by
    have he : r * (2 * Real.exp (2 * E + 4)) = R := div_mul_cancel₀ _ (by positivity)
    have he' : 1 ≤ Real.exp (2 * E + 4) := Real.one_le_exp (by linarith)
    nlinarith only [he, he', hr]
  have hlog : Real.log (R / (2 * r)) = 2 * E + 4 := by
    have he : R / (2 * r) = Real.exp (2 * E + 4) := by unfold r; field_simp
    rw [he, Real.log_exp]
  let ε := min 1 (r / (S * (2 * E + 6)))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := min_le_left _ _
  have hstep (i : Fin 3) : ε * v i * (2 * E + 6) ≤ r := calc
    _ ≤ ε * S * (2 * E + 6) := by gcongr; apply hmax
    _ ≤ r := by
      rw [mul_assoc]
      exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ζ := ε * B / 16
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hl := telescope h hv hz hC hE hconv
    (fun w hw i j => hswitch w hw i j ζ hζ) hε hε' hr hr' hlog hstep k
  obtain ⟨T, hT, hu, hl⟩ := ((eventually_ge_atTop 1).and ((hdrop ε hε hε').and hl)).exists
  have he : J D ((1 + ε) • v) k T =
      price (fun t => ray D v k (t / (1 + ε)) / (1 + ε)) (1 / T) T := by
    unfold J price
    apply intervalIntegral.integral_congr
    intro u hu
    have hu₀ : 0 ≤ u := (le_min (by positivity) (by positivity)).trans hu.1
    exact congrArg (· / u) (h.scale hv k (by positivity : 0 < 1 + ε) hu₀)
  rw [he] at hl
  change -2 * C * ε * S * R - 4 * ζ ≤ _ - price (ray D v k) (1 / T) T at hl
  unfold ζ at hl
  linarith only [hu, hl, mul_le_mul_of_nonneg_left hcost hε.le, mul_pos hε hB]

private theorem vanishes_above (h : Regular D) (hc : Comparison D)
    (hv : Positive v) (hz : D v = 0) (hvw : v ≤ w) : D w = 0 := by
  let p (n : ℕ) (i : Fin 3) := if i.val < n then w i else v i
  have hp (n : ℕ) : Positive (p n) := by
    intro i
    unfold p
    split_ifs
    · exact (hv i).trans_le (hvw i)
    · exact hv i
  have hh (i : Fin 3) (hi : D (p i.val) = 0) : D (p (i.val + 1)) = 0 := by
    have he : p (i.val + 1) = move (p i.val) i (w i - v i) := by
      funext j
      by_cases he : j = i
      · subst j; simp [move, p]
      · have hj : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp only [move, Function.update_of_ne he, p, hj]
    rw [he]
    exact ray_vanishes h hc (hp _) hi i (sub_nonneg.mpr (hvw i))
  have h₀ : p 0 = v := by funext i; simp [p]
  have h₃ : p 3 = w := by funext i; simp [p, i.isLt]
  rw [← h₃]
  exact hh 2 (hh 1 (hh 0 (h₀.symm ▸ hz)))

/-- A single interior zero forces vanishing throughout the positive orthant. -/
theorem vanishes (h : Regular D) (hc : Comparison D)
    (hv : Positive v) (hz : D v = 0) (hw : Positive w) : D w = 0 := by
  let s := ∑ i, v i / w i
  have hp (i) : 0 < v i / w i := div_pos (hv i) (hw i)
  have hs : 0 < s := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hvw : v ≤ s • w := by
    intro i
    exact (div_le_iff₀ (hw i)).mp
      (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i))
  have he := vanishes_above h hc hv hz hvw
  rw [h.homogeneous w hw s hs, div_eq_zero_iff] at he
  exact he.resolve_right hs.ne'

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section
/-!
# Matching intercepts at the three critical width pairs

Write each log-price as its first intercept plus a normalized
displacement. The two displacements in each row sum to at most
zero. Across an edge the two displacements sum to at least minus
the scaled defect. A displacement exceeding twice this error would
force the three intercepts to increase strictly around a cycle.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum

variable {u c d : Vec} {p : Fin 3 → Fin 3 → ℝ} {ε Δ : ℝ}

private theorem third (i j : Fin 3) (h : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- Price at a critical width pair, shared between its two orders. -/
structure Critical (u c d : Vec) (p : Fin 3 → Fin 3 → ℝ) (Δ : ℝ) : Prop where
  symm : ∀ i j, p i j = p j i
  row : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p i j + p i k ≤ 2 * c i
  edge : ∀ i j, i ≠ j →
    d i * u j * Real.exp ((c i - p i j) / d i) + d j * u i * Real.exp ((c j - p j i) / d j) ≤
      d i * u j + d j * u i + Δ

private theorem linearize {d u c p : ℝ} (hd : 0 < d) (hu : 0 ≤ u) :
    d * u + u * (c - p) ≤ d * u * Real.exp ((c - p) / d) := by
  calc
    _ = d * u * ((c - p) / d + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg hd.le hu)

private theorem cycle_bound {w : Fin 3 → Fin 3 → ℝ} {c : Vec} {B : ℝ}
    (hB : 0 ≤ B) (he : ∀ i j, i ≠ j → -B ≤ w i j + w j i)
    (hr : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → w i j + w i k ≤ 0)
    (hc : ∀ i j, 0 < w i j → w j i < 0 → c i < c j)
    (i j : Fin 3) (h : i ≠ j) : w i j ≤ 2 * B := by
  by_contra! hh
  obtain ⟨k, hik, hjk⟩ := third i j h
  have h₁ := hr i j k h hik hjk
  have h₂ := he i k hik
  have h₃ := hr k i j hik.symm hjk.symm h
  have h₄ := he k j hjk.symm
  have h₅ := hr j k i hjk h.symm hik.symm
  have e₁ := hc i j (by linarith) (by linarith)
  have e₂ := hc j k (by linarith) (by linarith)
  have e₃ := hc k i (by linarith) (by linarith)
  exact (e₁.trans (e₂.trans e₃)).false

/-- Uniform error at a critical pair. No upper bound on the arm
lengths or distances is needed. -/
theorem Critical.error (h : Critical u c d p Δ) (hd : Positive d) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) (hlo : ∀ i, ε ≤ u i) (hhi : ∀ i, u i ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    -3 * (Δ / ε ^ 2) ≤ p i j - c i ∧ p i j - c i ≤ 2 * (Δ / ε ^ 2) := by
  let w i j := (p i j - c i) / u i
  let B := Δ / ε ^ 2
  have hu i := hε.trans_le (hlo i)
  have hB : 0 ≤ B := by unfold B; positivity
  have heq i j : w i j * u i = p i j - c i := div_mul_cancel₀ _ (hu i).ne'
  have he i j (hij : i ≠ j) : -B ≤ w i j + w j i := by
    have hi := linearize (c := c i) (p := p i j) (hd i) (hu j).le
    have hj := linearize (c := c j) (p := p j i) (hd j) (hu i).le
    have hlow : -Δ ≤ (w i j + w j i) * (u i * u j) := by
      rw [show (w i j + w j i) * (u i * u j) = (w i j * u i) * u j + (w j i * u j) * u i by ring,
        heq, heq]
      linarith only [hi, hj, h.edge i j hij]
    apply le_of_mul_le_mul_right _ (mul_pos (hu i) (hu j))
    refine le_trans ?_ hlow
    have he : ε ^ 2 ≤ u i * u j := by rw [pow_two]; exact mul_le_mul (hlo i) (hlo j) hε.le (hu i).le
    have := mul_le_mul_of_nonneg_left he hB
    rw [show B * ε ^ 2 = Δ from div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hr i j k (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : w i j + w i k ≤ 0 := by
    unfold w
    rw [← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.row i j k hij hik hjk]) (hu i).le
  have hc i j (hi : 0 < w i j) (hj : w j i < 0) : c i < c j := by
    have h₁ := mul_pos hi (hu i)
    have h₂ := mul_neg_of_neg_of_pos hj (hu j)
    rw [heq] at h₁ h₂
    linarith [h.symm i j]
  have h₁ := cycle_bound hB he hr hc i j hij
  have h₂ : -3 * B ≤ w i j := by linarith [cycle_bound hB he hr hc j i hij.symm, he i j hij]
  rw [← heq]
  have h₃ := mul_le_of_le_one_right hB (hhi i)
  constructor
  · exact (by linarith : -3 * B ≤ -3 * B * u i).trans (mul_le_mul_of_nonneg_right h₂ (hu i).le)
  · exact (mul_le_mul_of_nonneg_right h₁ (hu i).le).trans (by linarith : 2 * B * u i ≤ 2 * B)

theorem Critical.intercepts (h : Critical u c d p Δ) (hd : Positive d) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) (hlo : ∀ i, ε ≤ u i) (hhi : ∀ i, u i ≤ 1) (i j : Fin 3) :
    c i - c j ≤ 5 * (Δ / ε ^ 2) := by
  by_cases he : i = j
  · subst j; rw [sub_self]; positivity
  linarith only [(h.error hd hΔ hε hlo hhi he).1, (h.error hd hΔ hε hlo hhi (Ne.symm he)).2,
    h.symm i j]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

/-! # Critical estimates from polynomial width profiles -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum

abbrev PairPrices := Fin 3 → Fin 3 → ℝ → ℝ → ℝ

def row (P : PairPrices) (d u : Vec) (i j : Fin 3) (t : ℝ) : ℝ :=
  Real.exp (P i j (u i) t / d i)

structure Family (P : PairPrices) (d u : Vec) (D : ℝ) : Prop where
  symm : ∀ i j x y, P i j x y = P j i y x
  scale : ∀ i j, i ≠ j → ∀ s x y : ℝ, 0 < s → 0 < x → 0 < y →
    P i j (s * x) (s * y) = P i j x y + D * Real.log s
  curve : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Curve (row P d u i j) (row P d u i k) (u i)

/-- Common slope at first width `u i`. -/
def rate (P : PairPrices) (d u : Vec) (i : Fin 3) : ℝ :=
  common (row P d u i (i + 1)) (row P d u i (i + 2)) (u i)

def intercept (P : PairPrices) (d u : Vec) (i : Fin 3) : ℝ :=
  d i * Real.log (rate P d u i)

variable {P : PairPrices} {d u : Vec} {D Δ : ℝ} {i j k : Fin 3}

theorem rate_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rate P d u i = common (row P d u i j) (row P d u i k) (u i) := by
  have he : (i + 1 = j ∧ i + 2 = k) ∨ (i + 1 = k ∧ i + 2 = j) := by omega
  unfold rate
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, common_comm]

theorem Family.rate_pos (h : Family P d u D) (hu : Positive u) (i : Fin 3) :
    0 < rate P d u i :=
  common_pos (hu i) (h.curve i (i + 1) (i + 2) (by omega) (by omega) (by omega))
    (h.curve i (i + 2) (i + 1) (by omega) (by omega) (by omega))

theorem other (_hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_cases he : i + 1 = j
  · exact ⟨i + 2, by omega, by omega⟩
  · exact ⟨i + 1, by omega, Ne.symm he⟩

theorem Family.step (h : Family P d u D) (hu : Positive u) (hij : i ≠ j)
    {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    rate P d u i * (y - x) ≤ row P d u i j y - row P d u i j x := by
  obtain ⟨k, hik, hjk⟩ := other hij
  rw [rate_eq hij hik hjk]
  exact common_step (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm) hx hy

private theorem log_pair {x y u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.exp (x / u) + Real.exp (y / u) ≤ 2 * v) : x + y ≤ 2 * (u * Real.log v) := by
  have he (z : ℝ) : z / u - Real.log v + 1 ≤ Real.exp (z / u) / v := by
    simpa [Real.exp_sub, Real.exp_log hv] using Real.add_one_le_exp (z / u - Real.log v)
  have hh := add_le_add (he x) (he y)
  rw [← add_div (Real.exp _)] at hh
  have hv' := (div_le_iff₀ hv).mpr h
  have he' : (x + y) / u ≤ 2 * Real.log v := by rw [add_div]; linarith only [hh, hv']
  linarith only [(div_le_iff₀ hu).mp he']

theorem Family.critical (h : Family P d u D) (hu : Positive u) (hd : Positive d)
    (hD : 0 ≤ D) (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i + u j + u k = 2)
    (hg : ∀ i j, i ≠ j → D = d i * u j + d j * u i + Δ) :
    Critical u (intercept P d u) d (fun i j => P i j (u i) (u j)) Δ := by
  refine ⟨fun i j => h.symm _ _ _ _, ?_, ?_⟩
  · intro i j k hij hik hjk
    apply log_pair (hd i) (h.rate_pos hu i)
    have hb := common_bound (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm)
      (hu j) (hu k)
    rw [← rate_eq hij hik hjk, hs j k i hjk hij.symm hik.symm, mul_comm] at hb
    exact hb
  · intro i j hij
    have he (i j : Fin 3) :
        Real.exp ((intercept P d u i - P i j (u i) (u j)) / d i) =
          rate P d u i / Real.exp (P i j (u i) (u j) / d i) := by
      rw [intercept, sub_div, mul_div_cancel_left₀ _ (hd i).ne', Real.exp_sub,
        Real.exp_log (h.rate_pos hu i)]
    rw [he, he, h.symm j i, ← hg i j hij]
    apply pair_growth (P i j) (hu i) (hu j) (hd i) (hd j)
      (h.rate_pos hu i) (h.rate_pos hu j) hD
    · intro t ht
      have he := h.scale i j hij t (u i / t) (u j) (by linarith)
        (div_pos (hu i) (by linarith)) (hu j)
      rwa [mul_div_cancel₀ _ (by linarith : t ≠ 0)] at he
    · intro t ht
      exact h.step hu hij (hu j) ht
    · intro t ht ht'
      have hs := h.step hu hij.symm ht ht'
      simpa only [row, h.symm j i] using hs

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

/-! # Global two-input envelope and a sector estimate near contact -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum

variable {P : PairPrices} {d u : Vec} {D : ℝ} (h : Family P d u D)
  (hu : Positive u) (hd : Positive d) {i j k : Fin 3}

def ratio (P : PairPrices) (d u : Vec) (i j : Fin 3) (y : ℝ) : ℝ :=
  row P d u i j y / rate P d u i

def model (P : PairPrices) (d u : Vec) (D : ℝ) (i : Fin 3) (x y : ℝ) : ℝ :=
  intercept P d u i + (D - d i) * Real.log (x / u i) + d i * Real.log y

include h hu in
theorem Family.ratio_pos (i j) (y : ℝ) : 0 < ratio P d u i j y :=
  div_pos (Real.exp_pos _) (h.rate_pos hu i)

include h hu hd in
theorem Family.ratio_eq (i j) (y : ℝ) :
    ratio P d u i j y = Real.exp ((P i j (u i) y - intercept P d u i) / d i) := by
  rw [intercept, sub_div, mul_div_cancel_left₀ _ (hd i).ne', Real.exp_sub,
    Real.exp_log (h.rate_pos hu i)]
  rfl

include h hu in
theorem Family.ratio_bounds (hij : i ≠ j) {y : ℝ} (hy : 0 < y) :
    y ≤ ratio P d u i j y ∧ ratio P d u i j y ≤ y + u i := by
  obtain ⟨k, hik, hjk⟩ := other hij
  unfold ratio
  rw [le_div_iff₀ (h.rate_pos hu i), div_le_iff₀ (h.rate_pos hu i), rate_eq hij hik hjk]
  have h₁ := h.curve i j k hij hik hjk
  have h₂ := h.curve i k j hik hij hjk.symm
  exact ⟨by rw [mul_comm]; exact common_lower (hu i) h₁ h₂ hy,
    by rw [mul_comm]; exact common_upper (hu i) h₁ h₂ hy⟩

include h hu hd in
theorem Family.price_eq (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    P i j x y = model P d u D i x ((x / u i) * ratio P d u i j (y / (x / u i))) := by
  let t := x / u i
  have ht : 0 < t := div_pos hx (hu i)
  have he := h.scale i j hij t (u i) (y / t) ht (hu i) (div_pos hy ht)
  rw [show t * u i = x from div_mul_cancel₀ _ (hu i).ne', mul_div_cancel₀ _ ht.ne'] at he
  rw [he, model, Real.log_mul ht.ne' (h.ratio_pos hu i j _).ne',
    h.ratio_eq hu hd, Real.log_exp, mul_add, mul_div_cancel₀ _ (hd i).ne']
  unfold t
  ring

private theorem model_mono (hp : 0 ≤ d i) {x s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    model P d u D i x s ≤ model P d u D i x t := by
  unfold model
  gcongr

include h hu hd in
theorem Family.envelope (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    model P d u D i x y ≤ P i j x y ∧ P i j x y ≤ model P d u D i x (y + x) := by
  rw [h.price_eq hu hd hij hx hy]
  let t := x / u i
  have ht : 0 < t := div_pos hx (hu i)
  obtain ⟨hl, hr⟩ := h.ratio_bounds hu hij (div_pos hy ht)
  have he : t * (y / t) = y := mul_div_cancel₀ _ ht.ne'
  have he' : t * u i = x := div_mul_cancel₀ _ (hu i).ne'
  have hlo := mul_le_mul_of_nonneg_left hl ht.le
  have hhi := mul_le_mul_of_nonneg_left hr ht.le
  rw [he] at hlo
  rw [mul_add, he, he'] at hhi
  exact ⟨model_mono (hd i).le hy hlo, model_mono (hd i).le (hy.trans_le hlo) hhi⟩

include h hu in
theorem Family.ratio_sum (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ratio P d u i j x + ratio P d u i k y ≤ x + y + u i := by
  unfold ratio
  rw [← add_div, div_le_iff₀ (h.rate_pos hu i), mul_comm, rate_eq hij hik hjk]
  exact common_bound (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm) hx hy

include h hu in
theorem Family.ratio_step (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    y - x ≤ ratio P d u i j y - ratio P d u i j x := by
  rw [ratio, ratio, ← sub_div, le_div_iff₀ (h.rate_pos hu i), mul_comm]
  exact h.step hu hij hx hy

include h hu hd in
/-- Control the excess at every width by its value in the companion
row at a single critical width. -/
theorem Family.ratio_contact {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i + u j + u k = 2)
    (herr : ∀ i j, i ≠ j → -E ≤ P i j (u i) (u j) - intercept P d u i)
    (hij : i ≠ j) {y : ℝ} (hy : 0 < y) :
    ratio P d u i j y ≤ y + 1 - u j + E / d i ∧
      (u j ≤ y → Real.exp (-E / d i) * (y + 1 - u j) ≤ ratio P d u i j y) := by
  obtain ⟨k, hik, hjk⟩ := other hij
  have hlo {j : Fin 3} (hij : i ≠ j) : Real.exp (-E / d i) ≤ ratio P d u i j (u j) := by
    rw [h.ratio_eq hu hd]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (herr i j hij) (hd i).le)
  constructor
  · have he := (Real.add_one_le_exp (-E / d i)).trans (hlo hik)
    rw [neg_div] at he
    linarith only [he, hs i j k hij hik hjk, h.ratio_sum hu hij hik hjk hy (hu k)]
  · intro h'
    have he : Real.exp (-E / d i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE) (hd i).le)
    linarith only [hlo hij, h.ratio_step hu hij (hu j) h',
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h')]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup.Directions -/
/-! # The one-sided coordinate derivatives of an exponent -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Set

def vary (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) (t : ℝ) : ℝ :=
  ![L (a + t) b c, L a (b + t) c, L a b (c + t)] e

def partialRight (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) : ℝ :=
  derivWithin (vary L a b c e) (Ici 0) 0

end OAI.LinearAlgebra.MatrixExponent.Rectangle

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Rectangle.Speedup.Model -/
/-! # Parameters of the finite border-rank inequality -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

def largest (i j k : ℕ) := max (i * j) (max (i * k) (j * k))

def value (F : Type*) [Field F] (i j k : ℕ) : ℝ :=
  Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k))

def slope (F : Type*) [Field F] (i j k : ℕ) : ℝ :=
  Real.log (value F i j k) / Real.log ((i : ℝ) * j * k)

def Speedup.cStar : ℝ := sSup {y | ∃ v : ℝ, 2 < v ∧ y = ((v - 1) ^ (3 / 4 : ℝ) - 1) / v}

end OAI.LinearAlgebra.MatrixExponent.Rectangle

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Geometry.Jacobian -/
universe u w

section
/-! # Elimination with coefficients in a valuation ring -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  (A : Subalgebra K E) (hA : ∀ x : E, x ∈ A ∨ x⁻¹ ∈ A)
  {I : Type} [Fintype I] [DecidableEq I]

include hA in
/-- Pick a nonzero pivot dividing every entry over the valuation ring. -/
private theorem pivot (v : I → E) {k : I} (hk : v k ≠ 0) :
    ∃ m, v m ≠ 0 ∧ ∀ i, v i / v m ∈ A := by
  have aux (s : Finset I) : ∃ m, v m ≠ 0 ∧ ∀ i ∈ s, v i / v m ∈ A := by
    induction s using Finset.induction_on with
    | empty => exact ⟨k, hk, by simp⟩
    | insert j _ _ ih =>
      obtain ⟨m, hm, hr⟩ := ih
      simp only [mem_insert, forall_eq_or_imp]
      by_cases h : v j / v m ∈ A
      · exact ⟨m, hm, h, hr⟩
      have hj : v j ≠ 0 := fun e => h (by simp [e])
      have h' : v m / v j ∈ A := by simpa using (hA _).resolve_left h
      refine ⟨j, hj, by simp [hj], fun i hi => ?_⟩
      rw [← div_mul_div_cancel₀ hm]
      exact A.mul_mem (hr i hi) h'
  simpa using aux univ

include hA in
/-- The surviving columns are kept equal to the standard basis columns.
Subtracting a multiple of row `m` therefore preserves all of them except `m`. -/
theorem eliminate {d : ℕ} (w : Fin d → I → E) :
    ∃ (S : Finset I) (P : Matrix I I A), Fintype.card I - d ≤ S.card ∧
      (∀ i ∈ S, ∀ j ∈ S, P i j = if i = j then 1 else 0) ∧
      ∀ i l, ∑ j, (P i j : E) * w l j = 0 := by
  suffices ∃ (S : Finset I) (P : Matrix I I A), Fintype.card I - d ≤ S.card ∧
      (∀ i j, j ∈ S → P i j = if i = j then 1 else 0) ∧
      ∀ i l, ∑ j, (P i j : E) * w l j = 0 by
    obtain ⟨S, P, hS, hP, h⟩ := this
    exact ⟨S, P, hS, fun i _ => hP i, h⟩
  induction d with
  | zero => exact ⟨univ, 1, by simp, fun _ _ _ => rfl, fun _ l => Fin.elim0 l⟩
  | succ d ih =>
    obtain ⟨S, P, hS, hP, h⟩ := ih (fun l => w l.succ)
    let v i := ∑ j, (P i j : E) * w 0 j
    by_cases hz : ∀ i, v i = 0
    · exact ⟨S, P, by omega, hP, fun i => Fin.cases (hz i) (h i)⟩
    obtain ⟨k, hk⟩ := not_forall.mp hz
    obtain ⟨m, hm, hr⟩ := pivot A hA v hk
    let r (i : I) : A := ⟨v i / v m, hr i⟩
    let Q : Matrix I I A := fun i j => P i j - r i * P m j
    refine ⟨S.erase m, Q, ?_, ?_, ?_⟩
    · exact (Nat.sub_le_sub_right hS 1).trans pred_card_le_card_erase
    · intro i j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      simp only [Q, hP m j hj, if_neg hne.symm, mul_zero, sub_zero, hP i j hj]
    · intro i l
      change ∑ j, ((P i j : E) - (v i / v m) * (P m j : E)) * w l j = 0
      simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      induction l using Fin.cases with
      | zero => exact sub_eq_zero.mpr (div_mul_cancel₀ (v i) hm).symm
      | succ l => rw [h i l, h m l, mul_zero, sub_zero]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section
/-! # Existence and descent of common zeros in finitely many variables -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open MvPolynomial

theorem point_of_proper {k K : Type*} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
    {I : Type*} [Finite I] (s : Set (MvPolynomial I k)) (h : Ideal.span s ≠ ⊤) :
    ∃ x : I → K, ∀ p ∈ s, aeval x p = 0 := by
  obtain ⟨J, hJ, hs⟩ := Ideal.exists_le_maximal (Ideal.span s) h
  obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  exact ⟨x, fun p hp => (mem_vanishingIdeal_singleton_iff x p).mp (hs (Ideal.subset_span hp))⟩

theorem descend_point {F K : Type*} [Field F] [Field K] [IsAlgClosed F] [Algebra F K]
    {I : Type*} [Finite I] (s : Set (MvPolynomial I F)) (z : I → K)
    (h : ∀ p ∈ s, aeval z p = 0) :
    ∃ v : I → F, ∀ p ∈ s, eval v p = 0 := by
  have hz : z ∈ zeroLocus K (Ideal.span s) := by rw [zeroLocus_span]; exact h
  have hs : Ideal.span s ≠ ⊤ := by
    intro he
    rw [he, zeroLocus_top] at hz
    exact hz
  obtain ⟨v, hv⟩ := point_of_proper (K:=F) s hs
  exact ⟨v, hv⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-!
# Generic parameters in a finite union of polynomial projections

If a system has no solution over the generic parameters, localization
produces a nonzero polynomial vanishing on every ground-field parameter
where that system has a solution. The product of finitely many such
obstructions cannot vanish on the whole parameter space.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {F K P J : Type*} [Field F] [Field K] [Algebra F K]

private def curry : MvPolynomial (P ⊕ J) F →+* MvPolynomial J (MvPolynomial P F) :=
  eval₂Hom (C.comp C) (Sum.elim (C ∘ X) X)

private theorem curry_eval (x : P → K) (y : J → K) (p : MvPolynomial (P ⊕ J) F) :
    eval₂ (aeval x).toRingHom y (curry p) = aeval (Sum.elim x y) p := by
  have h : (eval₂Hom (aeval (R:=F) x).toRingHom y).comp curry = (aeval (Sum.elim x y)).toRingHom := by
    apply ringHom_ext
    · intro a; simp [curry]
    · rintro (i|i) <;> simp [curry]
  exact DFunLike.congr_fun h p

attribute [local instance] algebraMvPolynomial

private theorem solve_localized {R : Type*} [CommRing R] [IsDomain R] [IsAlgClosed K]
    [Finite J] (f : R →+* K) (hf : Function.Injective f) (s : Set (MvPolynomial J R))
    (h : ∀ a : R, C a ∈ Ideal.span s → a = 0) : ∃ y : J → K, ∀ p ∈ s, eval₂ f y p = 0 := by
  let L := FractionRing R
  let g : L →+* K := IsFractionRing.lift hf
  let _ : Algebra L K := g.toAlgebra
  have hg : (algebraMap L K).comp (algebraMap R L) = f :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap hf a
  have hs : Ideal.span (map (algebraMap R L) '' s) ≠ ⊤ := by
    rw [← Ideal.map_span, ← MvPolynomial.algebraMap_def]
    apply (IsLocalization.map_algebraMap_ne_top_iff_disjoint
      ((nonZeroDivisors R).map (C (σ:=J))) (MvPolynomial J L) (Ideal.span s)).mpr
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ hm
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (h a hm)
  obtain ⟨y, hy⟩ := point_of_proper (K:=K) _ hs
  refine ⟨y, fun p hp => ?_⟩
  simpa only [aeval_def, eval₂_map, hg] using hy _ ⟨p, hp, rfl⟩

private theorem obstruction [Finite J] [IsAlgClosed K] {x : P → K} (hx : AlgebraicIndependent F x)
    (s : Set (MvPolynomial (P ⊕ J) F)) (h : ¬ ∃ y : J → K, ∀ p ∈ s, aeval (Sum.elim x y) p = 0) :
    ∃ q : MvPolynomial P F, q ≠ 0 ∧ ∀ (v : P → F) (y : J → F),
      (∀ p ∈ s, eval (Sum.elim v y) p = 0) → eval v q = 0 := by
  have ex : ∃ q : MvPolynomial P F, C q ∈ Ideal.span (curry '' s) ∧ q ≠ 0 := by
    by_contra! hn
    obtain ⟨y, hy⟩ := solve_localized (aeval (R:=F) x).toRingHom hx (curry '' s) hn
    exact h ⟨y, fun p hp => (curry_eval x y p).symm.trans (hy _ ⟨p, hp, rfl⟩)⟩
  obtain ⟨q, hq, hn⟩ := ex
  refine ⟨q, hn, fun v y he => ?_⟩
  have hold : Ideal.span (curry '' s) ≤ RingHom.ker (eval₂Hom (aeval v).toRingHom y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact (curry_eval v y p).trans (he p hp)
  have hc : eval₂ (aeval v).toRingHom y (C q) = 0 := hold hq
  rw [eval₂_C] at hc
  exact hc

theorem generic_point [IsAlgClosed F] [IsAlgClosed K] {X A : Type*} [Fintype A]
    {x : X → K} (hx : AlgebraicIndependent F x) (J : A → Type*) [∀ i, Finite (J i)]
    (S : (i : A) → Set (MvPolynomial (X ⊕ J i) F))
    (h : ∀ v : X → F, ∃ i, ∃ w : J i → F, ∀ p ∈ S i, eval (Sum.elim v w) p = 0) :
    ∃ i, ∃ w : J i → K, ∀ p ∈ S i, aeval (Sum.elim x w) p = 0 := by
  by_contra hn
  have fails (i : A) : ¬ ∃ w : J i → K, ∀ p ∈ S i, aeval (Sum.elim x w) p = 0 :=
    fun a => hn ⟨i, a⟩
  choose q hq hzero using fun i => obstruction hx (S i) (fails i)
  have ne : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  apply ne
  apply MvPolynomial.funext
  intro v
  obtain ⟨i, w, hw⟩ := h v
  rw [map_zero, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i v w hw)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section
/-!
# The local ring of an algebraic deformation

At the selected point of a normalized curve the residue field is
the field of constants. The deformation parameter is a power of a
uniformizer times a unit. Essential finite generation will give
a uniform bound on the poles of a derivation.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

structure Branch (K E : Type*) [Field K] [Field E] [Algebra K E] (t : E) where
  ring : Subalgebra K E
  res : ring →ₐ[K] K
  val : ∀ x : E, x ∈ ring ∨ x⁻¹ ∈ ring
  π : ring
  nonzero : (π : E) ≠ 0
  zero : res π = 0
  residue : ∀ x : ring, ∃ b : ring, (x : E) = algebraMap K E (res x) + (π : E) * b
  factor : ∃ e : ℕ, ∃ u : ringˣ, t = (π : E) ^ (e + 1) * (u.val : E)
  clear : ∀ x : E, ∃ m : ℕ, (π : E) ^ m * x ∈ ring
  generated : ∃ B : Subalgebra K E, B.FG ∧ B ≤ ring ∧
    ∀ x : ring, ∃ a b : B, (b : E)⁻¹ ∈ ring ∧ (x : E) = (a : E) / (b : E)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section
/-!
# Lengths of prime chains below a fixed point

Keep the lower prime explicit so that chains can be concatenated
in a product ring and mapped to a quotient. The final upper bound
need not itself be a member of the chain.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

variable {R S : Type*} [CommRing R] [CommRing S]

inductive Chain : Ideal R → Ideal R → ℕ → Prop
  | nil {p m} : p.IsPrime → p ≤ m → Chain p m 0
  | cons {p q m n} : p.IsPrime → p < q → Chain q m n → Chain p m (n + 1)

namespace Chain
variable {p q m : Ideal R} {n : ℕ}

theorem prime (h : Chain p m n) : p.IsPrime := by cases h <;> assumption

theorem le (h : Chain p m n) : p ≤ m := by
  induction h with
  | nil _ e => exact e
  | cons _ h _ ih => exact h.le.trans ih

theorem lt (h : Chain p m (n + 1)) : p < m := by
  cases h with | cons _ h t => exact h.trans_le t.le

theorem weaken (h : Chain p q n) (hm : q ≤ m) : Chain p m n := by
  induction h with
  | nil hp he => exact .nil hp (he.trans hm)
  | cons hp he _ ih => exact .cons hp he (ih hm)

theorem start (h : Chain q m n) (hp : p.IsPrime) (hsub : p ≤ q) : Chain p m n := by
  cases h with
  | nil _ he => exact .nil hp (hsub.trans he)
  | cons _ he h => exact .cons hp (hsub.trans_lt he) h

theorem append {k : ℕ} (h : Chain p q n) (g : Chain q m k) : Chain p m (k + n) := by
  induction h with
  | nil hp he => exact g.start hp he
  | cons hp he _ ih => exact .cons hp he (ih g)

theorem bound (h : Chain p m n) : p.height + n ≤ m.height := by
  induction h with
  | nil _ e => simpa using Ideal.height_mono e
  | cons hp e h ih =>
    have := hp
    have := h.prime
    rw [Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc]
    exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime e) _).trans ih

theorem length_le (h : Chain p m n) : (n : ℕ∞) ≤ m.height := le_add_self.trans h.bound

theorem transport (f : Ideal R → Ideal S) (hf : Monotone f)
    (hp : ∀ i, i.IsPrime → (f i).IsPrime)
    (he : ∀ i j, i.IsPrime → j.IsPrime → f i = f j → i = j)
    (h : Chain p m n) : Chain (f p) (f m) n := by
  induction h with
  | nil e hm => exact .nil (hp _ e) (hf hm)
  | cons e hi g ih =>
    exact .cons (hp _ e) (lt_of_le_of_ne (hf hi.le) (fun hu => hi.ne (he _ _ e g.prime hu))) ih

variable {I : Ideal R}

private theorem quotient (h : Chain p m n) (hi : I ≤ p) :
    Chain (p.map (Ideal.Quotient.mk I)) (m.map (Ideal.Quotient.mk I)) n := by
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hp (j : Ideal R) (h : j.IsPrime) (e : I ≤ j) : (j.map f).IsPrime := by
    have := h
    exact Ideal.map_isPrime_of_surjective hf (I.mk_ker.trans_le e)
  have he (j : Ideal R) (e : I ≤ j) : (j.map f).comap f = j := by
    rw [Ideal.comap_map_of_surjective' _ hf, I.mk_ker, sup_eq_left.mpr e]
  induction h with
  | nil h e => exact .nil (hp _ h hi) (Ideal.map_mono e)
  | cons h e _ ih =>
    refine .cons (hp _ h hi) (lt_of_le_of_ne (Ideal.map_mono e.le) ?_) (ih (hi.trans e.le))
    intro eq
    exact e.ne ((he _ hi).symm.trans ((congrArg (Ideal.comap f) eq).trans (he _ (hi.trans e.le))))

theorem equations [IsNoetherianRing R] {σ : Type} [Fintype σ] (y : σ → R)
    (hm : m ∈ (I ⊔ Ideal.span (Set.range y)).minimalPrimes) (h : Chain p m n) (hi : I ≤ p) :
    n ≤ Fintype.card σ := by
  classical
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let s := Finset.univ.image (f ∘ y)
  have he : Ideal.span (s : Set (R ⧸ I)) = (Ideal.span (Set.range y)).map f := by
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp, Ideal.map_span]
  have hk : m.map f ∈ (Ideal.span (s : Set (R ⧸ I))).minimalPrimes := by
    rw [he, Ideal.minimalPrimes_map_of_surjective hf, I.mk_ker, sup_comm]
    exact ⟨m, hm, rfl⟩
  have hb := (h.quotient hi).length_le.trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hk)
  exact (ENat.natCast_le_natCast.mp hb).trans Finset.card_image_le

end Chain
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-!
# Derivatives on a normalized curve commute with specialization

A derivation fixing the deformation parameter has a uniform pole
bound on the local ring. Differentiating the ramification relation
improves the bound on the uniformizer by one. Subtracting each
element's residue then improves the bound on the whole ring.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Branch

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]
  [Algebra K E] {t : E} (b : Branch K E t) (D : Derivation F E E)
  (d : Derivation F K K) (he : ∀ x, D (algebraMap K E x) = algebraMap K E (d x))

def bounded (m : ℕ) := ∀ x ∈ b.ring, (b.π : E) ^ m * D x ∈ b.ring

include he in
theorem pole_bound : ∃ m, b.bounded D m := by
  classical
  obtain ⟨B, ⟨s, rfl⟩, hB, hfrac⟩ := b.generated
  choose l hl using fun x : E => b.clear (D x)
  let m := s.sup l
  let c := (b.π : E) ^ m
  have hc : c ∈ b.ring := b.ring.pow_mem b.π.property _
  have ha {x : E} (hx : x ∈ Algebra.adjoin K (↑s : Set E)) : c * D x ∈ b.ring := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := l) hx)
      change (b.π : E) ^ m * D x ∈ b.ring
      rw [show m = l x + k from hk, add_comm, pow_add, mul_assoc]
      exact b.ring.mul_mem (b.ring.pow_mem b.π.property _) (hl x)
    | algebraMap x => rw [he]; exact b.ring.mul_mem hc (b.ring.algebraMap_mem _)
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact b.ring.add_mem hx hy
    | mul x y hx hy ex ey =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm c x, mul_left_comm c y]
      exact b.ring.add_mem (b.ring.mul_mem (hB hx) ey) (b.ring.mul_mem (hB hy) ex)
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨p, q, hi, hr⟩ := hfrac ⟨x, hx⟩
  change x = (p : E) / (q : E) at hr
  change c * D x ∈ b.ring
  rw [hr, D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm c, mul_sub,
    mul_left_comm c (q : E), mul_left_comm c (p : E)]
  exact b.ring.mul_mem (b.ring.pow_mem hi _) (b.ring.sub_mem
    (b.ring.mul_mem (hB q.property) (ha p.property)) (b.ring.mul_mem (hB p.property) (ha q.property)))

variable [CharZero K] (ht : D t = 0)

omit [Algebra F K] in
include ht in
private theorem uniformizer : ∃ c x : b.ring, D (b.π : E) = (b.π : E) * c * D (x : E) := by
  obtain ⟨e, u, hu⟩ := b.factor
  let v : E := u.val
  let q : E := b.π
  have hh : D (q ^ (e + 1) * v) = 0 := by rw [← hu]; exact ht
  rw [D.leibniz, D.leibniz_pow] at hh
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ] at hh
  have hv : q * D v + (↑(e + 1) : E) * v * D q = 0 := by
    apply (mul_eq_zero.mp (show q ^ e * (q * D v + (↑(e + 1) : E) * v * D q) = 0 from ?_)).resolve_left
      (pow_ne_zero _ b.nonzero)
    calc
      _ = q ^ e * q * D v + v * ((↑(e + 1) : E) * (q ^ e * D q)) := by ring
      _ = _ := hh
  let k := ((↑(e + 1) : K))⁻¹
  let c : b.ring := -(algebraMap K b.ring k) * (u⁻¹).val
  have eqn : (c : E) * ((↑(e + 1) : E) * v) = -1 := by
    have hk : k * (↑(e + 1) : K) = 1 := inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero e)
    have hu' : ((u⁻¹).val : E) * v = 1 := congrArg Subtype.val (Units.inv_mul u)
    calc
      _ = -(algebraMap K E k * (↑(e + 1) : E)) * (((u⁻¹).val : E) * v) := by
        change (-(algebraMap K E k) * _) * _ = _
        ring
      _ = -1 := by rw [← map_natCast (algebraMap K E), ← map_mul, hk, map_one, hu', mul_one]
  refine ⟨c, u.val, ?_⟩
  change D q = q * (c : E) * D v
  calc
    _ = -((c : E) * ((↑(e + 1) : E) * v)) * D q := by rw [eqn, neg_neg, one_mul]
    _ = (c : E) * (-((↑(e + 1) : E) * v * D q)) := by ring
    _ = _ := by rw [neg_eq_of_add_eq_zero_left hv]; ring

include he ht in
theorem regular (a : b.ring) : D (a : E) ∈ b.ring := by
  obtain ⟨c, x, hu⟩ := b.uniformizer D ht
  have step (m : ℕ) (h : b.bounded D (m + 1)) : b.bounded D m := by
    intro y hy
    obtain ⟨z, hz⟩ := b.residue ⟨y, hy⟩
    let s := b.res ⟨y, hy⟩
    change y = algebraMap K E s + (b.π : E) * z at hz
    rw [hz, map_add, he, D.leibniz, smul_eq_mul, smul_eq_mul, hu]
    rw [show (b.π : E) ^ m * (algebraMap K E (d s) + ((b.π : E) * D (z : E) + (z : E) * ((b.π : E) * c * D (x : E)))) =
      (b.π : E) ^ m * algebraMap K E (d s) + ((b.π : E) ^ (m + 1) * D (z : E) + (z : E) * c * ((b.π : E) ^ (m + 1) * D (x : E))) by ring]
    exact b.ring.add_mem (b.ring.mul_mem (b.ring.pow_mem b.π.property _) (b.ring.algebraMap_mem _))
      (b.ring.add_mem (h _ z.property) (b.ring.mul_mem (b.ring.mul_mem z.property c.property) (h _ x.property)))
  obtain ⟨m, hm⟩ := b.pole_bound D d he
  induction m with
  | zero => simpa using hm _ a.property
  | succ m ih => exact ih (step m hm)

def lift (a : b.ring) : b.ring := ⟨D (a : E), b.regular D d he ht a⟩

theorem specialize (a : b.ring) : b.res (b.lift D d he ht a) = d (b.res a) := by
  obtain ⟨c, x, hu⟩ := b.uniformizer D ht
  obtain ⟨z, hz⟩ := b.residue a
  let g := b.lift D d he ht
  have h : g a = algebraMap K b.ring (d (b.res a)) + b.π * (g z + z * c * g x) := by
    apply Subtype.ext
    change D (a : E) = algebraMap K E _ + (b.π : E) * (D (z : E) + (z : E) * c * D (x : E))
    conv_lhs => rw [hz, map_add, he, D.leibniz, smul_eq_mul, smul_eq_mul, hu]
    ring
  change b.res (g a) = _
  rw [h, map_add, b.res.commutes, map_mul, b.zero, zero_mul, add_zero]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Branch
end

section
/-!
# Derivations as maps to dual numbers

The first coordinate records the field embedding and the second records the derivation.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

variable {F K E : Type u} [Field F] [Field K] [Field E]

def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]

def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # Concatenating chains of primes in independent blocks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Chain
open Finset
open scoped Classical

variable {J : Type} [Fintype J] {R : J → Type*} [∀ j, CommRing (R j)] {S : Type*} [CommRing S]

theorem product (D : (∀ j, Ideal (R j)) → Ideal S) (hm : Monotone D)
    (hp : ∀ I, (∀ j, (I j).IsPrime) → (D I).IsPrime)
    (he : ∀ I I', (∀ j, (I j).IsPrime) → (∀ j, (I' j).IsPrime) → D I = D I' → I = I')
    {P Q : ∀ j, Ideal (R j)} (hq : ∀ j, (Q j).IsPrime) {n : ℕ} (h : ∀ j, Chain (P j) (Q j) n) :
    Chain (D P) (D Q) (Fintype.card J * n) := by
  let g (s : Finset J) j := if j ∈ s then Q j else P j
  have hg (s : Finset J) (j : J) : (g s j).IsPrime := by
    unfold g
    split
    · exact hq j
    · exact (h j).prime
  have step (s : Finset J) (j : J) (hj : j ∉ s) : Chain (D (g s)) (D (g (insert j s))) n := by
    let f (P : Ideal (R j)) := Function.update (g s) j P
    have hf (a : Ideal (R j)) (ha : a.IsPrime) (k : J) : (f a k).IsPrime := by
      by_cases e : k = j
      · subst k; simpa [f] using ha
      · simpa [f, e] using hg s k
    have hmono : Monotone f := by
      intro a b hab k
      by_cases e : k = j
      · subst k; simpa [f] using hab
      · simp [f, e]
    have hleft : f (P j) = g s := by
      funext k
      by_cases e : k = j
      · subst k; simp [f, g, hj]
      · simp [f, e]
    have hright : f (Q j) = g (insert j s) := by
      funext k
      by_cases e : k = j
      · subst k; simp [f, g]
      · simp [f, g, e]
    rw [← hleft, ← hright]
    apply (h j).transport (D ∘ f) (hm.comp hmono) (fun a ha => hp _ (hf a ha))
    intro a b ha hb heq
    simpa only [f, Function.update_self] using congrFun (he _ _ (hf a ha) (hf b hb) heq) j
  have aux (s : Finset J) : Chain (D (g ∅)) (D (g s)) (s.card * n) := by
    induction s using Finset.induction with
    | empty => rw [card_empty, zero_mul]; exact .nil (hp _ (hg _)) le_rfl
    | @insert j s hj ih =>
      rw [card_insert_of_notMem hj, Nat.succ_mul, add_comm]
      exact ih.append (step s j hj)
  simpa [g] using aux univ

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Chain
end

/-!
# Lifting values on independent elements to dual numbers

A field of characteristic zero is formally smooth over any subfield.
It is also formally smooth over the polynomial subalgebra generated
by independent elements, since passing to its fraction field is a
localization. Consequently we can specify first-order increments
on the generators and on the coefficient field simultaneously.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
private theorem smooth (K E : Type u) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type u} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type u} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type w} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # Independent coordinates and derivations of field extensions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
variable {F K E : Type u} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

/-- Prescribe increments over an arbitrary derivation on the coefficient field. -/
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type w} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩

/-- The infinitesimal increments of an independent family may be prescribed arbitrarily. -/
theorem derivation_of_independent {ι : Type w} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩

/-- Extend a derivation of the coefficient field, holding a transcendental element fixed. -/
theorem exists_derivation_extension [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {t : E} (ht : Transcendental K t) (D : Derivation F K K) :
    ∃ D' : Derivation F E E,
      (∀ x, D' (algebraMap K E x) = algebraMap K E (D x)) ∧ D' t = 0 := by
  have h : AlgebraicIndependent K (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  obtain ⟨D', he, hzero⟩ := extend_derivation h D (fun _ => 0)
  exact ⟨D', he, hzero ()⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # An algebraically closed extension with new independent coordinates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
abbrev Free (K : Type u) [Field K] (σ : Type) := AlgebraicClosure (FractionRing (MvPolynomial σ K))

namespace Free

variable (K : Type u) [Field K] (σ : Type)

private abbrev P := MvPolynomial σ K
private abbrev R := FractionRing (P K σ)

def point (i : σ) : Free K σ :=
  algebraMap (R K σ) (Free K σ) (algebraMap (P K σ) (R K σ) (MvPolynomial.X i))

private theorem injective_map {A B : Type u} [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] [Algebra A B] [IsScalarTower K A B] {x : σ → A}
    (h : AlgebraicIndependent K x) (hf : Function.Injective (algebraMap A B)) :
    AlgebraicIndependent K (fun i => algebraMap A B (x i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A B) hf

theorem independent : AlgebraicIndependent K (point K σ) := by
  have hr := injective_map K σ (MvPolynomial.algebraicIndependent_X σ K)
    (IsFractionRing.injective (P K σ) (R K σ))
  exact injective_map K σ hr (algebraMap (R K σ) (Free K σ)).injective

variable {K} {F : Type u} [Field F] [Algebra F K] [CharZero K]

theorem derivation (D : Derivation F K K) :
    ∃ D' : Derivation F (Free K σ) (Free K σ),
      (∀ a, D' (algebraMap K (Free K σ) a) = algebraMap K (Free K σ) (D a)) ∧
      ∀ i, D' (point K σ i) = 0 :=
  extend_derivation (independent K σ) D (fun _ => 0)

end Free
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section
/-!
# The Jacobian at a point with algebraically independent images

Given arbitrary derivatives of the images, extend to a derivation of the field.
The polynomial chain rule writes the prescribed derivatives as the Jacobian
times the derivatives of the coordinates.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {ι : Type}

theorem derivation_aeval [Fintype ι] (D : Derivation F K K) (a : ι → K)
    (p : MvPolynomial ι F) :
    D (aeval a p) = ∑ j, aeval a (pderiv j p) * D (a j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]

noncomputable def jacobian (G : ι → MvPolynomial ι F) (a : ι → K) : Matrix ι ι K :=
  fun i j => aeval a (pderiv j (G i))

theorem isUnit_jacobian [CharZero K] [Fintype ι] [DecidableEq ι]
    (G : ι → MvPolynomial ι F) (a : ι → K)
    (ha : AlgebraicIndependent F (fun i => aeval a (G i))) :
    IsUnit (jacobian G a) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨D, hD⟩ := derivation_of_independent ha v
  refine ⟨fun j => D (a j), funext fun i => ?_⟩
  exact (derivation_aeval D a (G i)).symm.trans (hD i)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section
/-!
# Normalization over the parameter

The integral closure of the parameter algebra in the function field is Dedekind.
It is contained in the integral closure of the original affine algebra, so
points above the original algebra restrict to points on this model.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open scoped IntermediateField.algebraAdjoinAdjoin

theorem curve {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    (R : Subalgebra K E) [IsFractionRing R E] (fg : R.FG) (t : R)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin K {(t : E)}) E) :
    ∃ B : Subalgebra K E, B.FG ∧ B ≤ (integralClosure R E).restrictScalars K ∧
      (t : E) ∈ B ∧ IsFractionRing B E ∧ IsDedekindDomain B := by
  classical
  let A := Algebra.adjoin K {(t : E)}
  let F := IntermediateField.adjoin K {(t : E)}
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    let f := Polynomial.aeval (R := K) (t : E)
    exact IsPrincipalIdealRing.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.FiniteType K R := R.fg_iff_finiteType.mp fg
  have : Algebra.EssFiniteType R E := .of_isLocalization E (nonZeroDivisors R)
  have : Algebra.EssFiniteType K E := .comp K R E
  have : Algebra.EssFiniteType F E := .of_comp K F E
  have : Algebra.IsAlgebraic F E := alg
  have : Module.Finite F E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let C := integralClosure A E
  have : Module.Finite A C := IsIntegralClosure.finite A F E C
  have ft : Algebra.FiniteType K C :=
    (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton (t : E))).trans
      (inferInstance : Algebra.FiniteType A C)
  refine ⟨C.restrictScalars K, (Subalgebra.fg_iff_finiteType _).mpr ft, ?_, ?_,
    IsIntegralClosure.isFractionRing_of_finite_extension A F E C,
    integralClosure.isDedekindDomain A F E⟩
  · have h : A ≤ R := Algebra.adjoin_le (Set.singleton_subset_iff.mpr t.property)
    let _ := (Subalgebra.inclusion h).toAlgebra
    have : IsScalarTower A R E := Subalgebra.inclusion.isScalarTower_right h E
    exact fun x hx => (show IsIntegral A x from hx).tower_top
  · exact isIntegral_algebraMap (R := A) (A := E)
      (x := ⟨(t : E), Algebra.self_mem_adjoin_singleton K (t : E)⟩)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # The branch parameters of a discrete valuation ring -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open IsDiscreteValuationRing

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
    (O : Subalgebra K E) [IsFractionRing O E] [IsDiscreteValuationRing O]

theorem mem_or_inv (x : E) : x ∈ O ∨ x⁻¹ ∈ O := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Or.inl (hy ▸ y.property)
  · exact Or.inr (hy ▸ y.property)

private theorem clear_denominator (π : O) (hirr : Irreducible π) (x : E) :
    ∃ m : ℕ, (π : E) ^ m * x ∈ O := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective O x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨m, u, hu⟩ := eq_unit_mul_pow_irreducible hb' hirr
  have hf : π ^ m = (u⁻¹ : Oˣ).val * b := by rw [hu]; simp
  have ht : (π : E) ^ m = ((u⁻¹ : Oˣ).val : E) * (b : E) := congrArg Subtype.val hf
  refine ⟨m, ?_⟩
  change (a : E) / (b : E) = x at he
  rw [ht, ← he, mul_assoc, mul_div_cancel₀ _ (show (b : E) ≠ 0 by simpa)]
  exact O.mul_mem (u⁻¹ : Oˣ).val.property a.property

def discreteBranch (φ : O →ₐ[K] K) (t : O) (hne : t ≠ 0) (hz : φ t = 0)
    (gen : ∃ B : Subalgebra K E, B.FG ∧ B ≤ O ∧
      ∀ x : O, ∃ a b : B, (b : E)⁻¹ ∈ O ∧ (x : E) = (a : E) / (b : E)) : Branch K E (t : E) := by
  let π := (exists_irreducible O).choose
  have hirr : Irreducible π := (exists_irreducible O).choose_spec
  have hker : RingHom.ker φ = Ideal.span {π} :=
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ
      (fun x => ⟨algebraMap K O x, by simp⟩))).trans ((irreducible_iff_uniformizer π).mp hirr)
  refine ⟨O, φ, mem_or_inv O, π, by simpa using hirr.ne_zero, ?_, ?_, ?_, clear_denominator O π hirr, gen⟩
  · change π ∈ RingHom.ker φ
    rw [hker, Ideal.mem_span_singleton]
  · intro x
    have hx : x - algebraMap K O (φ x) ∈ RingHom.ker φ := by simp
    rw [hker, Ideal.mem_span_singleton] at hx
    obtain ⟨b, hb⟩ := hx
    exact ⟨b, congrArg Subtype.val (sub_eq_iff_eq_add'.mp hb)⟩
  · obtain ⟨m, u, hu⟩ := eq_unit_mul_pow_irreducible hne hirr
    cases m with
    | zero =>
      have ht : IsUnit t := by rw [hu, pow_zero, mul_one]; exact u.isUnit
      exact ((ht.map φ).ne_zero hz).elim
    | succ m =>
      rw [mul_comm] at hu
      exact ⟨m, u, congrArg Subtype.val hu⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end


