-- Prove2me | solution 1 for PriceCapacities.LowerBound.section_10_7_small_k_z_gt_two
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T16:09:57.8319+00:00
-- url     : https://prove2.me/submissions/ce575cbc-a428-4de8-802c-c413f0ab9266

import Definitions.hex_be.hex_d8.Def_PriceCapacities_LowerBound_CapacitatedCoreset

namespace SmallKVertexProof

section

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u

structure WeightedPointSet (X : Type u) where
  weight : X →₀ ℝ
  nonneg : ∀ x, 0 ≤ weight x

namespace WeightedPointSet

variable {X : Type u}

def support (P : WeightedPointSet X) : Finset X := P.weight.support

def supportSize (P : WeightedPointSet X) : ℕ := P.support.card

def sum (P : WeightedPointSet X) (f : X → ℝ) : ℝ :=
  ∑ x ∈ P.support, P.weight x * f x

def mass (P : WeightedPointSet X) : ℝ := P.sum (fun _ => 1)

@[simp] theorem mem_support (P : WeightedPointSet X) (x : X) :
    x ∈ P.support ↔ 0 < P.weight x := by
  simp only [support, Finsupp.mem_support_iff]
  exact ⟨fun hx => lt_of_le_of_ne (P.nonneg x) (Ne.symm hx), ne_of_gt⟩

@[simp] theorem weight_eq_zero (P : WeightedPointSet X) (x : X) :
    P.weight x = 0 ↔ x ∉ P.support := by
  simp only [support, Finsupp.notMem_support_iff]

@[simp] theorem mass_eq_sum (P : WeightedPointSet X) :
    P.mass = ∑ x ∈ P.support, P.weight x := by
  simp [mass, sum]

theorem sum_nonneg (P : WeightedPointSet X) {f : X → ℝ}
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : 0 ≤ P.sum f := by
  exact Finset.sum_nonneg fun x hx => mul_nonneg (P.nonneg x) (hf x hx)

theorem mass_nonneg (P : WeightedPointSet X) : 0 ≤ P.mass :=
  P.sum_nonneg (by intros; norm_num)

theorem sum_mono (P : WeightedPointSet X) {f g : X → ℝ}
    (h : ∀ x ∈ P.support, f x ≤ g x) : P.sum f ≤ P.sum g := by
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.nonneg x)

theorem sum_sub (P : WeightedPointSet X) (f g : X → ℝ) :
    P.sum (fun x => f x - g x) = P.sum f - P.sum g := by
  simp [sum, mul_sub, Finset.sum_sub_distrib]

theorem sum_const_mul (P : WeightedPointSet X) (c : ℝ) (f : X → ℝ) :
    P.sum (fun x => c * f x) = c * P.sum f := by
  simp [sum, ← Finset.mul_sum, mul_left_comm]

@[simp] theorem sum_const (P : WeightedPointSet X) (c : ℝ) :
    P.sum (fun _ => c) = P.mass * c := by
  simp [sum, ← Finset.sum_mul]

theorem weight_le_mass (P : WeightedPointSet X) (x : X) :
    P.weight x ≤ P.mass := by
  classical
  by_cases hx : x ∈ P.support
  · rw [mass_eq_sum]
    exact Finset.single_le_sum (fun y _ => P.nonneg y) hx
  · rw [(P.weight_eq_zero x).2 hx]
    exact P.mass_nonneg

theorem weight_zero_of_mass_zero (P : WeightedPointSet X) (h : P.mass = 0) (x : X) :
    P.weight x = 0 := by
  have := P.weight_le_mass x
  have := P.nonneg x
  linarith

/-- The distinct, unit-weight input convention used in Theorem 10.1. -/
def ofFinset (s : Finset X) : WeightedPointSet X := by
  classical
  refine ⟨Finsupp.onFinset s (fun x => if x ∈ s then 1 else 0) ?_, ?_⟩
  · intro x hx
    by_contra hn
    simp [hn] at hx
  · intro x
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> norm_num

@[simp] theorem ofFinset_weight (s : Finset X) (x : X) :
    (ofFinset s).weight x = if x ∈ s then 1 else 0 := rfl

@[simp] theorem ofFinset_support (s : Finset X) : (ofFinset s).support = s := by
  classical
  ext x
  simp only [mem_support, ofFinset_weight]
  split_ifs <;> simp_all

@[simp] theorem ofFinset_mass (s : Finset X) : (ofFinset s).mass = (s.card : ℝ) := by
  classical
  simp [mass_eq_sum, ofFinset_weight]

theorem ofFinset_sum (s : Finset X) (f : X → ℝ) :
    (ofFinset s).sum f = ∑ x ∈ s, f x := by
  classical
  simp [sum, ofFinset_weight]

def restrict (P : WeightedPointSet X) (s : Set X) : WeightedPointSet X := by
  classical
  refine ⟨P.weight.filter (fun x => x ∈ s), ?_⟩
  intro x
  simp only [Finsupp.filter_apply]
  split_ifs
  · exact P.nonneg x
  · exact le_rfl

@[simp] theorem restrict_weight (P : WeightedPointSet X) (s : Set X) (x : X) :
    (P.restrict s).weight x = if x ∈ s then P.weight x else 0 := rfl

@[simp] theorem restrict_support (P : WeightedPointSet X) (s : Set X) :
    (P.restrict s).support = P.support.filter (fun x => x ∈ s) := rfl

theorem restrict_sum (P : WeightedPointSet X) (s : Set X) (f : X → ℝ) :
    (P.restrict s).sum f = ∑ x ∈ P.support, if x ∈ s then P.weight x * f x else 0 := by
  classical
  simp only [sum, restrict_support, Finset.sum_filter, restrict_weight, ite_mul]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hs : x ∈ s <;> simp [hs]

end WeightedPointSet

/-- Coordinates on R^d. Costs use the explicit L2 formula in `squaredDistance`,
never the default function-space (supremum) metric. -/
abbrev Euclidean (d : ℕ) := Fin d → ℝ

def dot {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i

def normSq {I : Type*} [Fintype I] (x : I → ℝ) : ℝ := dot x x

def squaredDistance {I : Type*} [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

theorem squaredDistance_nonneg {I : Type*} [Fintype I] (x y : I → ℝ) :
    0 ≤ squaredDistance x y := Finset.sum_nonneg (by intros; exact sq_nonneg _)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

/-- A fixed linear, norm-preserving inclusion of a pattern coordinate block.
Keeping this explicit prevents a measurement theorem from accidentally
quantifying over all ambient directions. -/
structure EuclideanEmbedding (r d : ℕ) where
  toFun : Euclidean r → Euclidean d
  map_add : ∀ v w, toFun (v + w) = toFun v + toFun w
  map_smul : ∀ (a : ℝ) v, toFun (a • v) = a • toFun v
  normSq_map : ∀ v, normSq (toFun v) = normSq v

instance {r d : ℕ} : CoeFun (EuclideanEmbedding r d)
    (fun _ => Euclidean r → Euclidean d) := ⟨EuclideanEmbedding.toFun⟩

variable {I : Type*} [Fintype I]

theorem dot_comm (x y : I → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_add_right (x y z : I → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_right (c : ℝ) (x y : I → ℝ) : dot x (c • y) = c * dot x y := by
  simp [dot, ← Finset.mul_sum, mul_left_comm]

theorem normSq_nonneg (x : I → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem squaredDistance_eq (x y : I → ℝ) :
    squaredDistance x y = normSq x + normSq y - 2 * dot x y := by
  unfold squaredDistance normSq dot
  calc
    ∑ i, (x i - y i) ^ 2 = ∑ i, (x i * x i + y i * y i - 2 * (x i * y i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

def absProjection (θ y : I → ℝ) : ℝ := |dot θ y|

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

/-- The tangent bound for a positive-radius power cost, after the normalization
of Section 10.4. It also covers z = 1 and zero query distance. -/
theorem localization_power_tangent (z ρ R : ℝ) (hz : 1 ≤ z) (hρ : 0 < ρ) (hR : 0 ≤ R) :
    z * (ρ*R-ρ^2) ≤ ρ^(2-z) * (R^z-ρ^z) := by
  have hh := one_add_mul_self_le_rpow_one_add
    (s := R/ρ-1) (by linarith [div_nonneg hR hρ.le]) hz
  rw [show 1+(R/ρ-1) = R/ρ by ring, Real.div_rpow hR hρ.le] at hh
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg ρ)
  have hpow : ρ^(2-z) = ρ^2 / ρ^z := by rw [Real.rpow_sub hρ, Real.rpow_two]
  rw [hpow]
  have hpos := Real.rpow_pos_of_pos hρ z
  field_simp [hpos.ne', hρ.ne'] at hp ⊢
  nlinarith only [hp]

private theorem branch_tangent (ρ R u s : ℝ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hd : R^2 = ρ^2 + 2*s + u^2) (hcs : s^2 ≤ ρ^2*u^2) :
    0 ≤ ρ*R-ρ^2-s := by
  have hh : (ρ^2+s)^2 ≤ (ρ*R)^2 := by
    rw [mul_pow,hd]
    nlinarith only [hcs]
  have h := (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (mul_nonneg hρ.le hR))
  linarith only [(le_abs_self (ρ^2+s)).trans h]

/-- The baseline's height-one coordinate supplies a dimension-free positive
remainder, quadratic in the unit ball and linear beyond it, as in (28). -/
theorem localization_height_one (ρ R u s : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 3)
    (hR : 0 ≤ R) (hu : 0 ≤ u) (hd : R^2 = ρ^2 + 2*s + u^2)
    (hcs : s^2 ≤ (ρ^2-1)*u^2) :
    min (u^2) u / 24 ≤ ρ*R-ρ^2-s := by
  have hcs' : s^2 ≤ ρ^2*u^2 := by nlinarith only [hcs,sq_nonneg u]
  have hs : s ≤ ρ*u := by
    rw [← mul_pow] at hcs'
    have := (sq_le_sq.mp hcs').trans_eq (abs_of_nonneg (mul_nonneg hρ.le hu))
    exact (le_abs_self s).trans this
  have hR' : R ≤ ρ+u := by
    have h : R^2 ≤ (ρ+u)^2 := by nlinarith only [hs,hd]
    simpa only [abs_of_nonneg hR,abs_of_nonneg (add_nonneg hρ.le hu)] using sq_le_sq.mp h
  let B := ρ*R-ρ^2-s
  have hB : 0 ≤ B := branch_tangent _ _ _ _ hρ hR hd hcs'
  have hprod : u^2 ≤ B * (ρ*R+ρ^2+s) := by
    dsimp [B]
    calc
      u^2 ≤ ρ^2*u^2-s^2 := by nlinarith only [hcs]
      _ = _ := by linear_combination -(ρ^2)*hd
  have hden : ρ*R+ρ^2+s ≤ 6*(3+u) := by
    have h₁ := mul_le_mul_of_nonneg_left hR' hρ.le
    have h₂ := mul_le_mul_of_nonneg_right hρ' (add_nonneg hρ.le hu)
    have h₃ := mul_le_mul_of_nonneg_left hρ' (by norm_num : (0:ℝ)≤3)
    dsimp only [B] at hB
    nlinarith only [hB,h₁,h₂,h₃]
  have h := hprod.trans (mul_le_mul_of_nonneg_left hden hB)
  change min _ _ / 24 ≤ B
  by_cases hsmall : u ≤ 1
  · apply (div_le_iff₀ (by norm_num)).2
    apply (min_le_left _ _).trans
    nlinarith only [h,mul_nonneg hB (sub_nonneg.mpr hsmall)]
  · have hlarge : 1 ≤ u := le_of_not_ge hsmall
    have hpos : 0 < u := by linarith
    apply (div_le_iff₀ (by norm_num)).2
    apply (min_le_right _ _).trans
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [h,mul_nonneg hB (sub_nonneg.mpr hlarge)]

/-- Growth of any fixed branch. The barycenter identity is expressed by the
vanishing of its first variation in the displacement direction. -/
theorem localization_fixed_branch {L : Type*} [Fintype L] (o : L)
    (weight ρ R s : L → ℝ) (z u : ℝ) (hz : 1 ≤ z) (hu : 0 ≤ u)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o) (hρ : ∀ l, 0 < ρ l)
    (hρ₀ : ρ o ≤ 3) (hR : ∀ l, 0 ≤ R l)
    (hd : ∀ l, (R l)^2 = (ρ l)^2 + 2*s l + u^2)
    (hcs : ∀ l, (s l)^2 ≤ (ρ l)^2 * u^2)
    (hheight : (s o)^2 ≤ ((ρ o)^2-1)*u^2)
    (hbary : ∑ l, weight l * s l = 0) :
    z/48 * min (u^2) u ≤ ∑ l, weight l * (ρ l)^(2-z) * ((R l)^z-(ρ l)^z) := by
  classical
  let B l := ρ l * R l - (ρ l)^2 - s l
  have hB l : 0 ≤ B l := branch_tangent _ _ _ _ (hρ l) (hR l) (hd l) (hcs l)
  have hBo : min (u^2) u / 24 ≤ B o :=
    localization_height_one _ _ _ _ (hρ o) hρ₀ (hR o) hu (hd o) hheight
  have hz' : 0 ≤ z := by linarith
  have hsum : weight o * B o ≤ ∑ l, weight l * B l :=
    single_le_sum (fun l _ => mul_nonneg (hw l) (hB l)) (mem_univ o)
  have ht l := mul_le_mul_of_nonneg_left (localization_power_tangent z (ρ l) (R l) hz
    (hρ l) (hR l)) (hw l)
  calc
    _ ≤ z * (weight o * B o) := by
      have hg := mul_le_mul hw₀ hBo (by positivity : 0 ≤ min (u^2) u/24) (hw o)
      nlinarith only [mul_le_mul_of_nonneg_left hg hz']
    _ ≤ z * ∑ l, weight l * B l := mul_le_mul_of_nonneg_left hsum hz'
    _ = ∑ l, weight l * (z * (ρ l * R l - (ρ l)^2)) := by
      have he : ∑ l, weight l * B l = ∑ l, weight l * (ρ l * R l - (ρ l)^2) := by
        calc
          _ = ∑ l, (weight l * (ρ l*R l-(ρ l)^2) - weight l*s l) := by
            apply sum_congr rfl
            intro l _
            dsimp [B]
            ring
          _ = _ := by rw [sum_sub_distrib, hbary, sub_zero]
      rw [he, mul_sum]
      apply sum_congr rfl
      intro l _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro l _
      simpa only [mul_assoc] using ht l

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {V L : Type*} [Fintype V] [Fintype L]

/-- Center with projected coordinates c and orthogonal height h, evaluated
on the data hyperplane. -/
def liftedRadius (p c : V → ℝ) (h : ℝ) : ℝ := Real.sqrt (squaredDistance p c + h^2)

theorem liftedRadius_sq (p c : V → ℝ) (h : ℝ) :
    liftedRadius p c h ^ 2 = squaredDistance p c + h^2 :=
  Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg h))

private theorem branch_distance_square (p y c : V → ℝ) (h : ℝ) :
    liftedRadius y c h ^ 2 = liftedRadius p c h ^ 2 +
      2 * dot (y-p) (p-c) + squaredDistance y p := by
  rw [liftedRadius_sq, liftedRadius_sq]
  unfold dot squaredDistance
  rw [Finset.mul_sum, add_right_comm _ (h^2), add_right_comm _ (h^2)]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

private theorem projection_cauchy (p y c : V → ℝ) :
    dot (y-p) (p-c)^2 ≤ squaredDistance p c * squaredDistance y p := by
  simpa only [dot,squaredDistance,Pi.sub_apply,mul_comm] using
    sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun i => y i-p i) (fun i => p i-c i)

private theorem branch_barycenter_cancellation (weight : L → ℝ) (p y : V → ℝ)
    (c : L → V → ℝ) (hweight : ∑ l, weight l = 1)
    (hp : ∀ i, ∑ l, weight l * c l i = p i) :
    ∑ l, weight l * dot (y-p) (p-c l) = 0 := by
  unfold dot
  simp only [Pi.sub_apply, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = (y i-p i) * (p i * (∑ l, weight l) - ∑ l, weight l*c l i) := by
      rw [mul_sum,mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro l _
      ring
    _ = 0 := by rw [hweight,hp]; ring

def localizationBranch (weight height : L → ℝ) (c : L → V → ℝ)
    (z : ℝ) (p y : V → ℝ) : ℝ :=
  ∑ l, weight l * (liftedRadius p (c l) (height l))^(2-z) *
    ((liftedRadius y (c l) (height l))^z - (liftedRadius p (c l) (height l))^z)

/-- A height-one baseline and the projected barycenter give (28) for each
branch. All radii in the potential are the actual distances of its centers
from their common minimizing point. -/
theorem localizationBranch_growth (o : L) (weight height : L → ℝ) (c : L → V → ℝ)
    (z : ℝ) (p y : V → ℝ) (hz : 1 ≤ z) (hweight : ∑ l, weight l = 1)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o)
    (hp : ∀ i, ∑ l, weight l * c l i = p i)
    (hheight : height o = 1) (hρ : ∀ l, 0 < liftedRadius p (c l) (height l))
    (hbase : liftedRadius p (c o) (height o) ≤ 3) :
    z/48 * min (squaredDistance y p) (Real.sqrt (squaredDistance y p)) ≤
      localizationBranch weight height c z p y := by
  let u := Real.sqrt (squaredDistance y p)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u^2 = squaredDistance y p := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  nth_rw 1 [← hu₂]
  change z/48 * min (u^2) u ≤ _
  apply localization_fixed_branch o weight
    (fun l => liftedRadius p (c l) (height l)) (fun l => liftedRadius y (c l) (height l))
    (fun l => dot (y-p) (p-c l)) z u hz hu hw hw₀ hρ hbase (fun _ => Real.sqrt_nonneg _)
  · intro l
    rw [hu₂]
    exact branch_distance_square p y (c l) _
  · intro l
    rw [liftedRadius_sq, hu₂]
    exact (projection_cauchy p y (c l)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _))
  · rw [liftedRadius_sq, hheight, one_pow, add_sub_cancel_right, hu₂]
    exact projection_cauchy p y (c o)
  · exact branch_barycenter_cancellation weight p y c hweight hp

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

def average {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {L : Type*} [Fintype L]

theorem weighted_sum_sum (P : WeightedPointSet X) (f : L → X → ℝ) :
    P.sum (fun x => ∑ l, f l x) = ∑ l, P.sum (f l) := by
  unfold WeightedPointSet.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem restrict_sum_le (P : WeightedPointSet X) (s : Set X) (f : X → ℝ)
    (hf : ∀ x ∈ P.support, 0 ≤ f x) : (P.restrict s).sum f ≤ P.sum f := by
  rw [WeightedPointSet.restrict_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hs : x ∈ s
  · simp [hs]
  · simp only [hs, if_false]
    exact mul_nonneg (P.nonneg x) (hf x hx)

/-- The mass consequence of coercivity, used to pass from (28) to (29). -/
theorem mass_localization_from_potential (Q : WeightedPointSet X) (far : Set X)
    (Ψ : X → ℝ) (c budget : ℝ) (hc : 0 < c)
    (hΨ : ∀ y ∈ Q.support, 0 ≤ Ψ y)
    (hfar : ∀ y ∈ Q.support, y ∈ far → c ≤ Ψ y)
    (hbudget : Q.sum Ψ ≤ budget) :
    (Q.restrict far).mass ≤ budget / c := by
  have hnear : (Q.restrict far).sum (fun _ => c) ≤ (Q.restrict far).sum Ψ := by
    apply WeightedPointSet.sum_mono
    intro y hy
    have hy' : y ∈ Q.support ∧ y ∈ far := by
      simpa only [WeightedPointSet.restrict_support, Finset.mem_filter] using hy
    exact hfar y hy'.1 hy'.2
  rw [WeightedPointSet.sum_const] at hnear
  apply (le_div_iff₀ hc).2
  exact hnear.trans ((restrict_sum_le Q far Ψ hΨ).trans hbudget)

def queryPotential (coeff : L → ℝ) (g : L → X → ℝ) (a : L → ℝ) (x : X) : ℝ :=
  ∑ l, coeff l * (g l x - a l)

theorem queryPotential_sum (P : WeightedPointSet X)
    (coeff : L → ℝ) (g : L → X → ℝ) (a : L → ℝ) :
    P.sum (queryPotential coeff g a) = ∑ l, coeff l * (P.sum (g l) - P.mass * a l) := by
  change P.sum (fun x => ∑ l, coeff l * (g l x - a l)) = _
  rw [weighted_sum_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [WeightedPointSet.sum_const_mul, WeightedPointSet.sum_sub, WeightedPointSet.sum_const]

/-- Constants in the potential cancel because capacitated coresets have exact mass. -/
theorem queryPotential_comparison (P Q : WeightedPointSet X)
    (hmass : Q.mass = P.mass) (coeff : L → ℝ) (g : L → X → ℝ) (a e : L → ℝ)
    (hcoeff : ∀ l, 0 ≤ coeff l)
    (hcompare : ∀ l, |Q.sum (g l) - P.sum (g l)| ≤ e l) :
    |Q.sum (queryPotential coeff g a) - P.sum (queryPotential coeff g a)| ≤
      ∑ l, coeff l * e l := by
  have heq : Q.sum (queryPotential coeff g a) - P.sum (queryPotential coeff g a) =
      ∑ l, coeff l * (Q.sum (g l) - P.sum (g l)) := by
    rw [queryPotential_sum, queryPotential_sum, ← Finset.sum_sub_distrib, hmass]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [heq]
  calc
    |∑ l, coeff l * (Q.sum (g l) - P.sum (g l))| ≤
        ∑ l, |coeff l * (Q.sum (g l) - P.sum (g l))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, coeff l * e l := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, abs_of_nonneg (hcoeff l)]
      exact mul_le_mul_of_nonneg_left (hcompare l) (hcoeff l)

end CapacitatedCoresets
end
end

section

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u}

/-- A finite minimum. Its value at an empty index type is irrelevant to queries. -/
def finiteMin {I : Type*} [Fintype I] (f : I → ℝ) : ℝ := sInf (Set.range f)

theorem finiteMin_le {I : Type*} [Fintype I] (f : I → ℝ) (i : I) :
    finiteMin f ≤ f i := by
  exact csInf_le (Set.finite_range f).bddBelow ⟨i, rfl⟩

theorem le_finiteMin {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (a : ℝ) (h : ∀ i, a ≤ f i) : a ≤ finiteMin f := by
  apply le_csInf (Set.range_nonempty f)
  rintro _ ⟨i, rfl⟩
  exact h i

theorem finiteMin_attained {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ i, f i = finiteMin f := by
  exact (Set.range_nonempty f).csInf_mem (Set.finite_range f)

def FeasibleLoad {k : ℕ} (n : ℝ) (h : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ h i) ∧ ∑ i, h i = n

structure Assignment (P : WeightedPointSet X) {k : ℕ} (h : Fin k → ℝ) where
  entry : P.support → Fin k → ℝ
  nonneg : ∀ x i, 0 ≤ entry x i
  row_sum : ∀ x, ∑ i, entry x i = P.weight x
  col_sum : ∀ i, ∑ x, entry x i = h i

namespace Assignment

variable {P : WeightedPointSet X} {k : ℕ} {h : Fin k → ℝ}

def cost (a : Assignment P h) (c : X → Fin k → ℝ) : ℝ :=
  ∑ x, ∑ i, a.entry x i * c x i

theorem cost_nonneg (a : Assignment P h) {c : X → Fin k → ℝ}
    (hc : ∀ x i, 0 ≤ c x i) : 0 ≤ a.cost c := by
  exact Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (a.nonneg x i) (hc x i)

theorem loads_feasible (a : Assignment P h) : FeasibleLoad P.mass h := by
  constructor
  · intro i
    rw [← a.col_sum i]
    exact Finset.sum_nonneg fun x _ => a.nonneg x i
  · simp_rw [← a.col_sum]
    rw [Finset.sum_comm]
    simp_rw [a.row_sum]
    simp [WeightedPointSet.mass_eq_sum, Finset.sum_attach]

end Assignment

theorem assignment_exists (P : WeightedPointSet X) {k : ℕ} {h : Fin k → ℝ}
    (hh : FeasibleLoad P.mass h) : Nonempty (Assignment P h) := by
  classical
  by_cases hn : P.mass = 0
  · have hw (x : P.support) : P.weight x = 0 := P.weight_zero_of_mass_zero hn x
    have hhz (i : Fin k) : h i = 0 := by
      have hle : h i ≤ ∑ j, h j :=
        Finset.single_le_sum (fun j _ => hh.1 j) (Finset.mem_univ i)
      rw [hh.2, hn] at hle
      exact le_antisymm hle (hh.1 i)
    exact ⟨{
      entry := fun _ _ => 0
      nonneg := by intros; exact le_rfl
      row_sum := by intro x; simp [hw x]
      col_sum := by intro i; simp [hhz i] }⟩
  · have hnpos : 0 < P.mass := lt_of_le_of_ne P.mass_nonneg (Ne.symm hn)
    refine ⟨{
      entry := fun x i => P.weight x * h i / P.mass
      nonneg := fun x i => div_nonneg (mul_nonneg (P.nonneg x) (hh.1 i)) P.mass_nonneg
      row_sum := ?_
      col_sum := ?_ }⟩
    · intro x
      rw [← Finset.sum_div, ← Finset.mul_sum, hh.2]
      exact mul_div_cancel_right₀ _ hn
    · intro i
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hmass : (∑ x : P.support, P.weight x) = P.mass := by
        simp [WeightedPointSet.mass_eq_sum, Finset.sum_attach]
      rw [hmass]
      exact mul_div_cancel_left₀ _ hn

/-- The exact-load transportation objective, for an arbitrary nonnegative cost matrix. -/
def transportCost (P : WeightedPointSet X) {k : ℕ}
    (c : X → Fin k → ℝ) (h : Fin k → ℝ) : ℝ :=
  sInf (Set.range (fun a : Assignment P h => a.cost c))

theorem transportCost_le_assignment (P : WeightedPointSet X) {k : ℕ}
    {h : Fin k → ℝ} {c : X → Fin k → ℝ} (hc : ∀ x i, 0 ≤ c x i)
    (a : Assignment P h) : transportCost P c h ≤ a.cost c := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨b, rfl⟩; exact b.cost_nonneg hc⟩
  · exact ⟨a, rfl⟩

theorem le_transportCost (P : WeightedPointSet X) {k : ℕ}
    {h : Fin k → ℝ} (hh : FeasibleLoad P.mass h) (c : X → Fin k → ℝ)
    {r : ℝ} (hr : ∀ a : Assignment P h, r ≤ a.cost c) :
    r ≤ transportCost P c h := by
  letI := assignment_exists P hh
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  exact hr a

/-- Real exponents cover Section 11; integer z is imposed only in Theorem 10.1. -/
def euclideanDistance {d : ℕ} (x y : Euclidean d) : ℝ :=
  Real.sqrt (squaredDistance x y)

def euclideanCost {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : ℝ := euclideanDistance x (C i) ^ z

theorem euclideanCost_nonneg {d k : ℕ} (z : ℝ) (C : Fin k → Euclidean d)
    (x : Euclidean d) (i : Fin k) : 0 ≤ euclideanCost z C x i :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

def capacitatedCost {d k : ℕ} (P : WeightedPointSet (Euclidean d)) (z : ℝ)
    (C : Fin k → Euclidean d) (h : Fin k → ℝ) : ℝ :=
  transportCost P (euclideanCost z C) h

def ordinaryCost (P : WeightedPointSet X) {k : ℕ} (c : X → Fin k → ℝ) : ℝ :=
  P.sum (fun x => finiteMin (c x))

def IsCapacitatedCoreset {d : ℕ} (P Q : WeightedPointSet (Euclidean d))
    (k : ℕ) (z ε : ℝ) : Prop :=
  Q.mass = P.mass ∧ ∀ m, 0 < m → m ≤ k → ∀ C : Fin m → Euclidean d,
    ∀ h : Fin m → ℝ, FeasibleLoad P.mass h →
      |capacitatedCost Q z C h - capacitatedCost P z C h| ≤
        ε * capacitatedCost P z C h

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {k : ℕ}

def inducedLoads (P : WeightedPointSet X) (choose : X → Fin k) : Fin k → ℝ :=
  fun i => ∑ x : P.support, if choose x = i then P.weight x else 0

def deterministicAssignment (P : WeightedPointSet X) (choose : X → Fin k) :
    Assignment P (inducedLoads P choose) where
  entry := fun x i => if choose x = i then P.weight x else 0
  nonneg := by
    intro x i
    split_ifs
    · exact P.nonneg x
    · exact le_rfl
  row_sum := by intro x; simp
  col_sum := by intro i; rfl

theorem deterministicAssignment_cost (P : WeightedPointSet X) (choose : X → Fin k)
    (c : X → Fin k → ℝ) :
    (deterministicAssignment P choose).cost c = P.sum (fun x => c x (choose x)) := by
  unfold Assignment.cost
  calc
    (∑ x : P.support, ∑ i, (deterministicAssignment P choose).entry x i * c x i) =
        ∑ x : P.support, P.weight x * c x (choose x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [deterministicAssignment, ite_mul]
    _ = _ := Finset.sum_coe_sort P.support (fun x => P.weight x * c x (choose x))

theorem ordinary_le_assignment (P : WeightedPointSet X) (c : X → Fin k → ℝ)
    {h : Fin k → ℝ} (a : Assignment P h) : ordinaryCost P c ≤ a.cost c := by
  calc
    ordinaryCost P c = ∑ x : P.support, P.weight x * finiteMin (c x) := by
      exact (Finset.sum_coe_sort P.support (fun x => P.weight x * finiteMin (c x))).symm
    _ ≤ ∑ x : P.support, ∑ i, a.entry x i * c x i := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        P.weight x * finiteMin (c x) = ∑ i, a.entry x i * finiteMin (c x) := by
          rw [← Finset.sum_mul, a.row_sum]
        _ ≤ ∑ i, a.entry x i * c x i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (finiteMin_le _ i) (a.nonneg x i)
    _ = a.cost c := rfl

def minimizingChoice [Nonempty (Fin k)] (c : X → Fin k → ℝ) (x : X) : Fin k :=
  Classical.choose (finiteMin_attained (c x))

theorem minimizingChoice_spec [Nonempty (Fin k)] (c : X → Fin k → ℝ) (x : X) :
    c x (minimizingChoice c x) = finiteMin (c x) :=
  Classical.choose_spec (finiteMin_attained (c x))

theorem exists_minimizing_assignment [Nonempty (Fin k)]
    (P : WeightedPointSet X) (c : X → Fin k → ℝ) :
    ∃ h : Fin k → ℝ, ∃ a : Assignment P h,
      FeasibleLoad P.mass h ∧ a.cost c = ordinaryCost P c := by
  let a := deterministicAssignment P (minimizingChoice c)
  refine ⟨inducedLoads P (minimizingChoice c), a, a.loads_feasible, ?_⟩
  rw [deterministicAssignment_cost]
  apply Finset.sum_congr rfl
  intro x hx
  exact congrArg (fun v => P.weight x * v) (minimizingChoice_spec c x)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {k : ℕ}

def priceSum (h β : Fin k → ℝ) : ℝ := ∑ i, h i * β i

def pricedCost (P : WeightedPointSet X) (c : X → Fin k → ℝ)
    (β : Fin k → ℝ) (γ : ℝ) : ℝ :=
  ordinaryCost P (fun x i => γ * c x i + β i)

theorem Assignment.cost_affine {P : WeightedPointSet X} {h : Fin k → ℝ}
    (a : Assignment P h) (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) :
    a.cost (fun x i => γ * c x i + β i) = γ * a.cost c + priceSum h β := by
  have hprice : (∑ x : P.support, ∑ i, a.entry x i * β i) = priceSum h β := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, a.col_sum]
    rfl
  have hrow (x : P.support) :
      (∑ i, a.entry x i * (γ * c x i + β i)) =
        γ * (∑ i, a.entry x i * c x i) + ∑ i, a.entry x i * β i := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold Assignment.cost
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hprice]

theorem priced_le_transport_add [Nonempty (Fin k)] (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) (hγ : 0 < γ)
    {h : Fin k → ℝ} (hh : FeasibleLoad P.mass h) :
    pricedCost P c β γ ≤ γ * transportCost P c h + priceSum h β := by
  have hb : (pricedCost P c β γ - priceSum h β) / γ ≤ transportCost P c h := by
    apply le_transportCost P hh c
    intro a
    have ha := ordinary_le_assignment P (fun x i => γ * c x i + β i) a
    rw [a.cost_affine] at ha
    apply (div_le_iff₀ hγ).2
    change pricedCost P c β γ ≤ _ at ha
    linarith
  have hb' := (div_le_iff₀ hγ).1 hb
  linarith

theorem exists_priced_assignment [Nonempty (Fin k)] (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (β : Fin k → ℝ) (γ : ℝ) :
    ∃ h : Fin k → ℝ, ∃ a : Assignment P h,
      FeasibleLoad P.mass h ∧ pricedCost P c β γ = γ * a.cost c + priceSum h β := by
  obtain ⟨h, a, hh, ha⟩ := exists_minimizing_assignment P (fun x i => γ * c x i + β i)
  refine ⟨h, a, hh, ?_⟩
  rw [a.cost_affine] at ha
  exact ha.symm

/-- The sandwich `V_P(1-eps) <= V_Q(1) <= V_P(1+eps)` from the paper. -/
theorem priced_sandwich [Nonempty (Fin k)] (P Q : WeightedPointSet X)
    (c : X → Fin k → ℝ) (hc : ∀ x i, 0 ≤ c x i)
    (β : Fin k → ℝ) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hmass : Q.mass = P.mass)
    (hcore : ∀ h, FeasibleLoad P.mass h →
      |transportCost Q c h - transportCost P c h| ≤ ε * transportCost P c h) :
    pricedCost P c β (1 - ε) ≤ pricedCost Q c β 1 ∧
      pricedCost Q c β 1 ≤ pricedCost P c β (1 + ε) := by
  constructor
  · obtain ⟨h, a, hhQ, ha⟩ := exists_priced_assignment Q c β 1
    have hhP : FeasibleLoad P.mass h := by rw [← hmass]; exact hhQ
    have hp := priced_le_transport_add P c β (1 - ε) (sub_pos.mpr hε₁) hhP
    have hlow := (abs_le.mp (hcore h hhP)).1
    have hupper := transportCost_le_assignment Q hc a
    linarith
  · obtain ⟨h, a, hhP, ha⟩ := exists_priced_assignment P c β (1 + ε)
    have hhQ : FeasibleLoad Q.mass h := by rw [hmass]; exact hhP
    have hp := priced_le_transport_add Q c β 1 (by norm_num) hhQ
    have hupper := (abs_le.mp (hcore h hhP)).2
    have ha' := transportCost_le_assignment P hc a
    have hmul := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1 + ε by linarith)
    linarith

theorem finiteMin_backward_increment [Nonempty (Fin k)]
    (a b : Fin k → ℝ) (ε : ℝ) (j : Fin k)
    (hj : (1 - ε) * a j + b j = finiteMin (fun i => (1 - ε) * a i + b i)) :
    finiteMin (fun i => a i + b i) -
      finiteMin (fun i => (1 - ε) * a i + b i) ≤ ε * a j := by
  have h := finiteMin_le (fun i => a i + b i) j
  rw [← hj]
  linarith

/-- The slope of the lower envelope of affine functions decreases. -/
theorem finiteMin_forward_increment [Nonempty (Fin k)]
    (a b : Fin k → ℝ) (ε : ℝ) (hε : 0 < ε) (j : Fin k)
    (hj : (1 - ε) * a j + b j = finiteMin (fun i => (1 - ε) * a i + b i)) :
    finiteMin (fun i => (1 + ε) * a i + b i) -
      finiteMin (fun i => a i + b i) ≤ ε * a j := by
  obtain ⟨i, hi⟩ := finiteMin_attained (fun i => a i + b i)
  have hminus := finiteMin_le (fun i => (1 - ε) * a i + b i) i
  have hone := finiteMin_le (fun i => a i + b i) j
  rw [← hj] at hminus
  rw [← hi] at hone
  have hcost : a i ≤ a j := by nlinarith
  have hplus := finiteMin_le (fun i => (1 + ε) * a i + b i) i
  rw [← hi]
  have hscaled := mul_le_mul_of_nonneg_left hcost (le_of_lt hε)
  linarith

/-- The generic finite-cost version of Lemma 10.5. -/
theorem priced_comparison [Nonempty (Fin k)] (P Q : WeightedPointSet X)
    (c : X → Fin k → ℝ) (hc : ∀ x i, 0 ≤ c x i)
    (β : Fin k → ℝ) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hmass : Q.mass = P.mass)
    (hcore : ∀ h, FeasibleLoad P.mass h →
      |transportCost Q c h - transportCost P c h| ≤ ε * transportCost P c h)
    (choose : X → Fin k)
    (hchoose : ∀ x ∈ P.support,
      (1 - ε) * c x (choose x) + β (choose x) =
        finiteMin (fun i => (1 - ε) * c x i + β i)) :
    |pricedCost Q c β 1 - pricedCost P c β 1| ≤
      ε * P.sum (fun x => c x (choose x)) := by
  have hs := priced_sandwich P Q c hc β ε (le_of_lt hε₀) hε₁ hmass hcore
  have hback : pricedCost P c β 1 - pricedCost P c β (1 - ε) ≤
      ε * P.sum (fun x => c x (choose x)) := by
    have h := P.sum_mono (fun x hx =>
      finiteMin_backward_increment (c x) β ε (choose x) (hchoose x hx))
    simpa [pricedCost, ordinaryCost, one_mul,
      WeightedPointSet.sum_sub, WeightedPointSet.sum_const_mul] using h
  have hforward : pricedCost P c β (1 + ε) - pricedCost P c β 1 ≤
      ε * P.sum (fun x => c x (choose x)) := by
    have h := P.sum_mono (fun x hx =>
      finiteMin_forward_increment (c x) β ε hε₀ (choose x) (hchoose x hx))
    simpa [pricedCost, ordinaryCost, one_mul,
      WeightedPointSet.sum_sub, WeightedPointSet.sum_const_mul] using h
  exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Lemma 10.5, for the Euclidean coreset definition in this project. -/
theorem lemma10_5_priced_comparison {d K m : ℕ}
    {P Q : WeightedPointSet (Euclidean d)} {z ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hcore : IsCapacitatedCoreset P Q K z ε)
    (hm : 0 < m) (hmK : m ≤ K) (C : Fin m → Euclidean d) (β : Fin m → ℝ)
    (choose : Euclidean d → Fin m)
    (hchoose : ∀ x ∈ P.support,
      (1 - ε) * euclideanCost z C x (choose x) + β (choose x) =
        finiteMin (fun i => (1 - ε) * euclideanCost z C x i + β i)) :
    |pricedCost Q (euclideanCost z C) β 1 - pricedCost P (euclideanCost z C) β 1| ≤
      ε * P.sum (fun x => euclideanCost z C x (choose x)) := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact priced_comparison P Q _ (euclideanCost_nonneg z C) β ε hε₀ hε₁ hcore.1
    (hcore.2 m hm hmK C) choose hchoose

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L] {J : L → Type*}
    [∀ l, Fintype (J l)] [∀ l, Nonempty (J l)]

def familyRadius (c : ∀ l, J l → V → ℝ) (height : L → ℝ) (l : L) (y : V → ℝ) :=
  finiteMin (fun j => liftedRadius y (c l j) (height l))

def localizationPotential (c : ∀ l, J l → V → ℝ) (height weight ρ : L → ℝ)
    (z : ℝ) (y : V → ℝ) :=
  ∑ l, weight l * ρ l ^ (2-z) * ((familyRadius c height l y)^z - (ρ l)^z)

/-- Equation (28) after minimizing independently over the center families.
Here p assigns the projected barycenter to each tuple of centers. -/
theorem localizationPotential_growth (o : L) (c : ∀ l, J l → V → ℝ)
    (height weight ρ : L → ℝ) (p : (∀ l, J l) → V → ℝ) (z : ℝ) (hz : 1 ≤ z)
    (hw : ∀ l, 0 ≤ weight l) (hw₀ : 1/2 ≤ weight o) (hweightSum : ∑ l, weight l = 1)
    (hρ : ∀ l, 0 < ρ l) (hρ₀ : ρ o ≤ 3) (hheight : height o = 1)
    (hbar : ∀ a i, ∑ l, weight l * c l (a l) i = p a i)
    (hrad : ∀ a l, liftedRadius (p a) (c l (a l)) (height l) = ρ l)
    (y : V → ℝ) :
    let D := finiteMin (fun a => Real.sqrt (squaredDistance y (p a)))
    z/48 * min (D^2) D ≤ localizationPotential c height weight ρ z y := by
  classical
  let D := finiteMin (fun a => Real.sqrt (squaredDistance y (p a)))
  have hn : 0 ≤ D := le_finiteMin _ _ (fun _ => Real.sqrt_nonneg _)
  choose a ha using fun l => finiteMin_attained (fun j => liftedRadius y (c l j) (height l))
  have hD : D ≤ Real.sqrt (squaredDistance y (p a)) := finiteMin_le _ a
  have hs : D^2 ≤ squaredDistance y (p a) :=
    (pow_le_pow_left₀ hn hD 2).trans_eq (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  change z/48 * min (D^2) D ≤ _
  calc
    _ ≤ z/48 * min (squaredDistance y (p a)) (Real.sqrt (squaredDistance y (p a))) :=
      mul_le_mul_of_nonneg_left (min_le_min hs hD) (by positivity)
    _ ≤ localizationBranch weight height (fun l => c l (a l)) z (p a) y :=
      localizationBranch_growth o weight height _ z _ _ hz hweightSum hw hw₀ (hbar a) hheight
        (fun l => (hrad a l).symm ▸ hρ l) ((hrad a o).symm ▸ hρ₀)
    _ = _ := by
      unfold localizationBranch localizationPotential familyRadius
      simp_rw [hrad a, ha]

/-- The scalar cost of a circle perturbation. -/
theorem localization_circle_upper (z ρ R τ : ℝ) (hz : 1 ≤ z)
    (hρ : 1 ≤ ρ) (hτ : τ^2 ≤ 1) (hR : 0 ≤ R) (hR₂ : R^2 ≤ ρ^2 + τ^2) :
    ρ^(2-z) * (R^z-ρ^z) ≤ (2^z-1)*τ^2 := by
  have hp : 0 < ρ := by linarith
  have hp₂ : 0 < ρ^2 := by positivity
  let s := τ^2 / ρ^2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := (div_le_one₀ hp₂).mpr (by nlinarith)
  have hquot : R/ρ ≤ 1+s := by
    rw [div_le_iff₀ hp]
    have he : (1+s)*ρ = (ρ^2+τ^2)/ρ := by dsimp [s]; field_simp <;> ring
    rw [he,le_div_iff₀ hp]
    nlinarith [sq_nonneg (R-ρ),sq_nonneg τ]
  have hconv := (convexOn_rpow hz).2 (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (sub_nonneg.mpr hs₁) hs
    (show 1-s+s=1 by ring)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at hconv
  rw [show 1-s+s*2=1+s by ring] at hconv
  have hR' := (Real.rpow_le_rpow (div_nonneg hR hp.le) hquot (by linarith : 0 ≤ z)).trans hconv
  rw [Real.div_rpow hR hp.le] at hR'
  have h := mul_le_mul_of_nonneg_left hR' hp₂.le
  have he : ρ^(2-z) = ρ^2/ρ^z := by rw [Real.rpow_sub hp,Real.rpow_two]
  rw [he]
  dsimp only [s] at h
  field_simp [hp.ne',(Real.rpow_pos_of_pos hp z).ne'] at h ⊢
  nlinarith only [h]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

/-- Lemma 10.5 at zero prices. Every input tie gives the same unpriced cost. -/
theorem localization_nearest_comparison {d k m : ℕ} {z ε : ℝ}
    {P Q : WeightedPointSet (Euclidean d)} (he : 0 < ε) (h₁ : ε < 1)
    (hc : IsCapacitatedCoreset P Q k z ε) (hm : 0 < m) (hmk : m ≤ k)
    (C : Fin m → Euclidean d) :
    let g := fun x => finiteMin (euclideanCost z C x)
    |Q.sum g - P.sum g| ≤ ε * P.sum g := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose a ha using fun x => finiteMin_attained (euclideanCost z C x)
  have hf (x : Euclidean d) :
      (1-ε)*euclideanCost z C x (a x) + (0:Fin m → ℝ) (a x) =
        finiteMin (fun i => (1-ε)*euclideanCost z C x i + (0:Fin m → ℝ) i) := by
    simp only [Pi.zero_apply, add_zero]
    apply le_antisymm
    · apply le_finiteMin
      intro i
      rw [ha x]
      exact mul_le_mul_of_nonneg_left (finiteMin_le _ i) (by linarith)
    · exact finiteMin_le _ (a x)
  have h := lemma10_5_priced_comparison he h₁ hc hm hmk C 0 a (fun x _ => hf x)
  simpa only [pricedCost, ordinaryCost, Pi.zero_apply, one_mul, add_zero, ha] using h

/-- Summing the zero-price estimates for the localization potential gives
its budget on Q in terms of its value on P and the ideal squared radii. -/
theorem localization_weighted_budget {X L : Type*} [Fintype L]
    (P Q : WeightedPointSet X) (weight ρ : L → ℝ) (g : L → X → ℝ)
    (z ε : ℝ) (hmass : Q.mass = P.mass) (hweight : ∀ l, 0 ≤ weight l)
    (hρ : ∀ l, 0 < ρ l)
    (hcompare : ∀ l, |Q.sum (g l)-P.sum (g l)| ≤ ε * P.sum (g l)) :
    let Ψ := queryPotential (fun l => weight l * ρ l ^ (2-z)) g (fun l => ρ l^z)
    Q.sum Ψ ≤ (1+ε)*P.sum Ψ + ε*P.mass*∑ l, weight l*(ρ l)^2 := by
  let a l := weight l * ρ l^(2-z)
  have ha l : 0 ≤ a l := mul_nonneg (hweight l) (Real.rpow_nonneg (hρ l).le _)
  let Ψ := queryPotential a g (fun l => ρ l^z)
  have h := (abs_le.mp (queryPotential_comparison P Q hmass a g (fun l => (ρ l)^z) (fun l => ε*P.sum (g l)) ha hcompare)).2
  change Q.sum Ψ - P.sum Ψ ≤ _ at h
  have hsplit : ∑ l, a l * (ε*P.sum (g l)) =
      ε*(P.sum Ψ + P.mass * ∑ l, weight l*(ρ l)^2) := by
    dsimp only [Ψ]
    rw [queryPotential_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro l _
    have hr : ρ l^(2-z) * ρ l^z = (ρ l)^2 := by
      rw [← Real.rpow_add (hρ l),sub_add_cancel,Real.rpow_two]
    dsimp only [a]
    linear_combination ε*P.mass*weight l*hr
  rw [hsplit] at h
  change Q.sum Ψ ≤ (1+ε)*P.sum Ψ + _
  linarith

/-- Equations (28)–(29), with explicit constants. The two distance
conditions concern actual input and coreset support points. -/
theorem localization_mass_from_growth {X L : Type*} [Fintype L]
    (P Q : WeightedPointSet X) (far : Set X) (D : X → ℝ)
    (weight ρ : L → ℝ) (g : L → X → ℝ) (z ε η τ : ℝ)
    (hz : 1 ≤ z) (he : 0 < ε) (h₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hτ : τ^2 ≤ ε) (hmass : Q.mass = P.mass) (hweightSum : ∑ l, weight l = 1)
    (hw : ∀ l, 0 ≤ weight l) (hρ : ∀ l, 1 ≤ ρ l)
    (hcompare : ∀ l, |Q.sum (g l)-P.sum (g l)| ≤ ε * P.sum (g l))
    (hcircle : ∀ l x, x ∈ P.support → ∃ R : ℝ, 0 ≤ R ∧
      R^2 ≤ (ρ l)^2 + τ^2 ∧ g l x ≤ R^z)
    (hD : ∀ x, 0 ≤ D x) (hfar : ∀ x ∈ Q.support, x ∈ far → 3*η/4 ≤ D x)
    (hgrowth : ∀ x ∈ Q.support, z/48*min ((D x)^2) (D x) ≤
      queryPotential (fun l => weight l * ρ l ^ (2-z)) g (fun l => ρ l^z) x) :
    (Q.restrict far).mass ≤ ε * P.mass * (2*(2^z-1) + ∑ l, weight l*(ρ l)^2) /
      (z/48 * (3*η/4)^2) := by
  let Ψ := queryPotential (fun l => weight l * ρ l^(2-z)) g (fun l => ρ l^z)
  have hz' : 0 < z := by linarith
  have hpow : 0 ≤ (2:ℝ)^z-1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hz'.le)
  have hpoint (x : X) (hx : x ∈ P.support) : Ψ x ≤ (2^z-1)*τ^2 := by
    calc
      _ ≤ ∑ l, weight l * ((2^z-1)*τ^2) := by
        apply sum_le_sum
        intro l _
        obtain ⟨R,hR,hR₂,hl⟩ := hcircle l x hx
        have h := localization_circle_upper z (ρ l) R τ hz (hρ l) (hτ.trans h₁) hR hR₂
        have hc : 0 ≤ ρ l^(2-z) := Real.rpow_nonneg (by linarith [hρ l]) _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hc).trans h) (hw l)
      _ = _ := by rw [← sum_mul, hweightSum,one_mul]
  have hP := P.sum_mono (f := Ψ) (g := fun _ => (2^z-1)*τ^2) hpoint
  rw [WeightedPointSet.sum_const] at hP
  have hQ := localization_weighted_budget P Q weight ρ g z ε hmass hw
    (fun l => by linarith [hρ l]) hcompare
  change Q.sum Ψ ≤ (1+ε)*P.sum Ψ + _ at hQ
  apply mass_localization_from_potential Q far Ψ _ _ (by positivity)
  · intro x hx
    exact (mul_nonneg (by positivity) (le_min (sq_nonneg _) (hD x))).trans (hgrowth x hx)
  · intro x hx hf
    have ht := hfar x hx hf
    have hs : 0 ≤ 3*η/4 := by positivity
    have hsmall : 3*η/4 ≤ 1 := by linarith
    apply le_trans _ (hgrowth x hx)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_min (pow_le_pow_left₀ hs ht 2) (by nlinarith only [ht,mul_nonneg hs (sub_nonneg.mpr hsmall)])
  · have hn := P.mass_nonneg
    have h := hP.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hτ hpow) hn)
    have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+ε by linarith)
    have hconst := mul_nonneg (sub_nonneg.mpr h₁) (mul_nonneg hn (mul_nonneg hpow he.le))
    nlinarith only [hQ,hb,hconst]

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def cubeSign (b : Bool) : ℝ := if b then 1 else -1

theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset

abbrev GridFamily (D d : ℕ) := Bool ⊕ (Fin D ⊕ Fin d)
abbrev GridChoices (B q D d : ℕ) : GridFamily D d → Type
  | .inl false => Fin B
  | .inl true => Fin q
  | .inr _ => Bool

instance (B q D d : ℕ) (l : GridFamily D d) : Fintype (GridChoices B q D d l) := by
  cases l with
  | inl b => cases b <;> exact inferInstanceAs (Fintype (Fin _))
  | inr _ => exact inferInstanceAs (Fintype Bool)
instance (B q D d : ℕ) [NeZero B] [NeZero q] (l : GridFamily D d) :
    Nonempty (GridChoices B q D d l) := by
  cases l with
  | inl b => cases b
             · exact ⟨(0 : Fin B)⟩
             · exact ⟨(0 : Fin q)⟩
  | inr _ => exact ⟨false⟩

def spike {I : Type*} [DecidableEq I] (i : I) (t : ℝ) (j : I) := if j= i then t else 0

theorem dot_spike_right {I : Type*} [Fintype I] [DecidableEq I]
    (y : I → ℝ) (i : I) (t : ℝ) : dot y (spike i t) = y i*t := by
  simp [dot,spike,mul_ite]
theorem spike_norm_sq {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (t : ℝ) : dot (spike i t) (spike i t) = t^2 := by
  rw [dot_spike_right]; simp [spike,pow_two]

def gridSigns {d : ℕ} (x : Fin d → Bool) (r : ℝ) (i : Fin d) :=
  r * cubeSign (x i) / Real.sqrt d

theorem gridSigns_norm_sq {d : ℕ} [NeZero d] (x : Fin d → Bool) (r : ℝ) :
    dot (gridSigns x r) (gridSigns x r) = r^2 := by
  have h : ∀ i, gridSigns x r i * gridSigns x r i = r^2/(d:ℝ) := by
    intro i
    dsimp only [gridSigns]
    rw [← sq, div_pow, mul_pow, cubeSign_sq, Real.sq_sqrt (Nat.cast_nonneg d), mul_one]
  simp only [dot,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [NeZero.ne d]

variable {B q D d : ℕ} {E : Type*}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D d : ℕ} {E : Type*} [Fintype E]

theorem grid_dot_zero {I : Type*} [Fintype I] (x : I → ℝ) : dot x 0 = 0 := by simp [dot]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u v

namespace WeightedPointSet

variable {X : Type u} {I : Type v} [Fintype I]

def indexedSites (p : I → X) : Finset X := Finset.univ.image p

@[simp] theorem mem_indexedSites (p : I → X) (x : X) :
    x ∈ indexedSites p ↔ ∃ i, p i = x := by simp [indexedSites]

theorem indexedSites_card (p : I → X) (hp : Function.Injective p) :
    (indexedSites p).card = Fintype.card I := by
  exact (Finset.card_image_of_injective _ hp).trans Finset.card_univ

theorem ofIndexed_sum (p : I → X) (hp : Function.Injective p) (f : X → ℝ) :
    (ofFinset (indexedSites p)).sum f = ∑ i, f (p i) := by
  rw [ofFinset_sum, indexedSites]
  exact Finset.sum_image (fun i _ j _ hij => hp hij)

end WeightedPointSet

variable {I : Type u} [Fintype I]

/-- Reindex an arbitrary finite orthogonal coordinate block by `Fin d`. -/
def toCoordinates (x : I → ℝ) : Euclidean (Fintype.card I) :=
  fun i => x ((Fintype.equivFin I).symm i)

theorem toCoordinates_injective : Function.Injective (@toCoordinates I _) := by
  intro x y h
  funext i
  have hi := congrFun h ((Fintype.equivFin I) i)
  simpa [toCoordinates] using hi

@[simp] theorem dot_toCoordinates (x y : I → ℝ) :
    dot (toCoordinates x) (toCoordinates y) = dot x y := by
  exact (Fintype.equivFin I).symm.sum_comp (fun i => x i * y i)

@[simp] theorem normSq_toCoordinates (x : I → ℝ) :
    normSq (toCoordinates x) = normSq x := dot_toCoordinates x x

@[simp] theorem squaredDistance_toCoordinates (x y : I → ℝ) :
    squaredDistance (toCoordinates x) (toCoordinates y) = squaredDistance x y := by
  exact (Fintype.equivFin I).symm.sum_comp (fun i => (x i - y i) ^ 2)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {V : Type*} [Fintype V]

theorem dot_add_left (x y z : V → ℝ) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm (x + y) z, dot_add_right, dot_comm z x, dot_comm z y]

theorem dot_smul_left (c : ℝ) (x y : V → ℝ) : dot (c • x) y = c * dot x y := by
  rw [dot_comm (c • x) y, dot_smul_right, dot_comm y x]

theorem normSq_add (x y : V → ℝ) :
    normSq (x + y) = normSq x + normSq y + 2 * dot x y := by
  unfold normSq
  rw [dot_add_right, dot_add_left, dot_add_left, dot_comm y x]
  ring

theorem normSq_smul (c : ℝ) (x : V → ℝ) : normSq (c • x) = c ^ 2 * normSq x := by
  unfold normSq
  rw [dot_smul_right, dot_smul_left]
  ring

theorem squaredDistance_eq_normSq_sub (x y : V → ℝ) :
    squaredDistance x y = normSq (x - y) := by
  unfold squaredDistance normSq dot
  apply Finset.sum_congr rfl
  intro i hi
  simp [pow_two]

variable {R B : Type*} [Fintype R] [Fintype B]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real

/-- The m equally spaced angles, chosen in the injectivity interval (−π,π]. -/
def regularAngle {m : ℕ} (j : Fin m) := 2*π*((j:ℝ)+1)/m-π
def regularCircle {m : ℕ} (τ : ℝ) (j : Fin m) : Fin 2 → ℝ :=
  ![τ*cos (regularAngle j), τ*sin (regularAngle j)]

theorem regularCircle_norm_sq {m : ℕ} (τ : ℝ) (j : Fin m) : normSq (regularCircle τ j) = τ^2 := by
  simp only [normSq,dot,Fin.sum_univ_two,regularCircle,Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  nlinarith only [congrArg (fun x : ℝ => τ^2*x) (sin_sq_add_cos_sq (regularAngle j))]

theorem regularCircle_injective (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    Function.Injective (@regularCircle m τ) := by
  intro i j hij
  have hcos := congrFun hij (0:Fin 2)
  have hsin := congrFun hij (1:Fin 2)
  change τ*cos (regularAngle i) = τ*cos (regularAngle j) at hcos
  change τ*sin (regularAngle i) = τ*sin (regularAngle j) at hsin
  have he : Complex.exp ((regularAngle i:ℂ)*Complex.I) =
      Complex.exp ((regularAngle j:ℂ)*Complex.I) := by
    simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      mul_left_cancel₀ hτ.ne' hcos,mul_left_cancel₀ hτ.ne' hsin]
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have bounds (a : Fin m) : -π < regularAngle a ∧ regularAngle a ≤ π := by
    have ha : (a:ℝ)+1 ≤ m := by exact_mod_cast a.isLt
    unfold regularAngle
    constructor
    · have h : 0 < 2*π*((a:ℝ)+1)/m := by positivity
      linarith
    · have h := (div_le_iff₀ hm).2 (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*π))
      linarith
  have hb (a : Fin m) : (((regularAngle a:ℂ)*Complex.I)).im = regularAngle a := by simp
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa only [hb] using (bounds i).1)
    (by simpa only [hb] using (bounds i).2) (by simpa only [hb] using (bounds j).1)
    (by simpa only [hb] using (bounds j).2) he
  have hh := congrArg Complex.im h
  rw [hb,hb] at hh
  unfold regularAngle at hh
  have hcast : (i:ℝ) = (j:ℝ) := by
    field_simp at hh
    nlinarith [Real.pi_pos]
  exact Fin.ext (by exact_mod_cast hcast)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem squaredDistance_eq_zero_iff {d : ℕ} (x y : Euclidean d) :
    squaredDistance x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i - y i) ^ 2 ≤ squaredDistance x y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
    rw [h] at hi
    have hz : (x i - y i) ^ 2 = 0 := le_antisymm hi (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl
    simp [squaredDistance]

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem normSq_eq_zero_iff {d : ℕ} (x : Euclidean d) : normSq x = 0 ↔ x = 0 := by
  simpa only [squaredDistance_eq_normSq_sub, sub_zero] using squaredDistance_eq_zero_iff x 0

def orthogonalityMap {I : Type*} [Fintype I] {d : ℕ} (v : I → Euclidean d) :
    Euclidean d →ₗ[ℝ] (I → ℝ) where
  toFun := fun e i => dot e (v i)
  map_add' := by
    intro x y
    funext i
    exact dot_add_left x y (v i)
  map_smul' := by
    intro c x
    funext i
    exact dot_smul_left c x (v i)

/-- Fewer than d homogeneous inner-product constraints leave a unit vector. -/
theorem exists_unit_orthogonal {I : Type*} [Fintype I] {d : ℕ}
    (v : I → Euclidean d) (hcard : Fintype.card I < d) :
    ∃ e : Euclidean d, normSq e = 1 ∧ ∀ i, dot e (v i) = 0 := by
  let L := orthogonalityMap v
  have hdim : Module.finrank ℝ (I → ℝ) < Module.finrank ℝ (Euclidean d) := by
    simpa only [Euclidean, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hcard
  have hker : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hn : 0 < normSq x := lt_of_le_of_ne (normSq_nonneg x)
    (Ne.symm (fun h => hx₀ ((normSq_eq_zero_iff x).mp h)))
  have hs : 0 < Real.sqrt (normSq x) := Real.sqrt_pos.mpr hn
  refine ⟨(1 / Real.sqrt (normSq x)) • x, ?_, ?_⟩
  · rw [normSq_smul, one_div_pow, Real.sq_sqrt (le_of_lt hn)]
    field_simp
  · intro i
    rw [dot_smul_left]
    have hz : L x = 0 := hx
    have hi := congrFun hz i
    change dot x (v i) = 0 at hi
    rw [hi, mul_zero]

def fromCoordinates {V : Type*} [Fintype V] (x : Euclidean (Fintype.card V)) : V → ℝ :=
  fun i => x (Fintype.equivFin V i)

theorem toCoordinates_fromCoordinates {V : Type*} [Fintype V]
    (x : Euclidean (Fintype.card V)) : toCoordinates (fromCoordinates (V := V) x) = x := by
  funext i
  simp only [toCoordinates, fromCoordinates, Equiv.apply_symm_apply]

theorem dot_toCoordinates_left {V : Type*} [Fintype V] (x : V → ℝ)
    (y : Euclidean (Fintype.card V)) :
    dot (toCoordinates x) y = dot x (fromCoordinates (V := V) y) := by
  calc
    dot (toCoordinates x) y = dot (toCoordinates x)
        (toCoordinates (fromCoordinates (V := V) y)) :=
      congrArg (fun w => dot (toCoordinates x) w) (toCoordinates_fromCoordinates y).symm
    _ = _ := dot_toCoordinates _ _

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def l2Equiv (d : ℕ) : Euclidean d ≃ EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm

theorem euclideanDistance_eq_dist {d : ℕ} (x y : Euclidean d) :
    euclideanDistance x y = dist (l2Equiv d x) (l2Equiv d y) := by
  rw [EuclideanSpace.dist_eq]
  simp only [l2Equiv, WithLp.equiv_symm_apply, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  rfl

theorem euclideanDistance_nonneg {d : ℕ} (x y : Euclidean d) :
    0 ≤ euclideanDistance x y := Real.sqrt_nonneg _

@[simp] theorem euclideanDistance_self {d : ℕ} (x : Euclidean d) :
    euclideanDistance x x = 0 := by rw [euclideanDistance_eq_dist, dist_self]

theorem euclideanDistance_comm {d : ℕ} (x y : Euclidean d) :
    euclideanDistance x y = euclideanDistance y x := by
  simp only [euclideanDistance_eq_dist, dist_comm]

theorem euclideanDistance_triangle {d : ℕ} (x y z : Euclidean d) :
    euclideanDistance x z ≤ euclideanDistance x y + euclideanDistance y z := by
  simp only [euclideanDistance_eq_dist]
  exact dist_triangle _ _ _

theorem abs_euclideanDistance_sub_le {d : ℕ} (x y c : Euclidean d) :
    |euclideanDistance x c - euclideanDistance y c| ≤ euclideanDistance x y := by
  have h₁ := euclideanDistance_triangle x y c
  have h₂ := euclideanDistance_triangle y x c
  rw [euclideanDistance_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CapacitatedCoresets
end
end

section

noncomputable section

namespace CapacitatedCoresets

def logScale (k : ℕ) (ε : ℝ) : ℝ := 1 + Real.log ((k : ℝ) / ε)

theorem logScale_eq_paper (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    logScale k ε = Real.log (Real.exp 1 * k / ε) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hε' : ε ≠ 0 := ne_of_gt hε
  rw [show Real.exp 1 * k / ε = Real.exp 1 * ((k : ℝ) / ε) by ring]
  rw [Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hk' hε'), Real.log_exp]
  rfl

/-- The distinct unweighted, exact-mass conclusion of Theorem 10.1. -/
def CapacitatedHardInstance (k : ℕ) (z ε bound : ℝ) : Prop :=
  ∃ d : ℕ, ∃ P : Finset (Euclidean d),
    (k : ℝ) / ε ≤ (P.card : ℝ) ∧
    ∀ Q : WeightedPointSet (Euclidean d),
      IsCapacitatedCoreset (WeightedPointSet.ofFinset P) Q k z ε →
        bound ≤ (Q.supportSize : ℝ)

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {A C I J T : Type*}
variable [Fintype A] [Fintype C] [Fintype I] [Fintype J] [Fintype T]

theorem disjoint_support_count (Q : WeightedPointSet X) (s : A → Finset X)
    (hsub : ∀ a, s a ⊆ Q.support)
    (hdis : ∀ a b, a ≠ b → Disjoint (s a) (s b)) :
    ∑ a, (s a).card ≤ Q.supportSize := by
  classical
  have hd : (↑(Finset.univ : Finset A) : Set A).PairwiseDisjoint s := by
    intro a ha b hb hab
    exact hdis a b hab
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
  exact hsub a hx

/-- An allocation has at most one cell label for every retained site. -/
structure RepresentativeAllocation (Q : WeightedPointSet X) (A C : Type*) where
  sites : A → C → Finset X
  subset_support : ∀ a c, sites a c ⊆ Q.support
  disjoint : ∀ p q : A × C, p ≠ q →
    Disjoint (sites p.1 p.2) (sites q.1 q.2)

namespace RepresentativeAllocation

def count {Q : WeightedPointSet X} (s : RepresentativeAllocation Q A C)
    (a : A) (c : C) : ℕ := (s.sites a c).card

theorem total_count_le {Q : WeightedPointSet X} (s : RepresentativeAllocation Q A C) :
    (∑ a, ∑ c, (s.count a c : ℝ)) ≤ (Q.supportSize : ℝ) := by
  have hn := disjoint_support_count Q (fun p : A × C => s.sites p.1 p.2)
    (fun p => s.subset_support p.1 p.2) s.disjoint
  have hr : ((∑ p : A × C, (s.sites p.1 p.2).card : ℕ) : ℝ) ≤ Q.supportSize :=
    by exact_mod_cast hn
  simpa [count, Fintype.sum_prod_type] using hr

end RepresentativeAllocation

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {d : ℕ} {A I J T : Type*}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype T]

def pointNeighborhood (s : Finset (Euclidean d)) (η : ℝ) : Set (Euclidean d) :=
  {y | ∃ p ∈ s, euclideanDistance y p ≤ η}

def farFromInput (s : Finset (Euclidean d)) (η : ℝ) : Set (Euclidean d) :=
  {y | ∀ p ∈ s, η < euclideanDistance y p}

structure GroupGeometry (d : ℕ) (A I J : Type*)
    [Fintype A] [Fintype I] [Fintype J] where
  input : Finset (Euclidean d)
  group : A → I → J → Finset (Euclidean d)
  subset_input : ∀ a i j, group a i j ⊆ input
  covers_input : ∀ p ∈ input, ∃ a i j, p ∈ group a i j
  radius : ℝ
  radius_pos : 0 < radius
  disjoint_neighborhoods : ∀ p q : A × (I × J), p ≠ q →
    Disjoint (pointNeighborhood (group p.1 p.2.1 p.2.2) radius)
      (pointNeighborhood (group q.1 q.2.1 q.2.2) radius)

namespace GroupGeometry

def near (G : GroupGeometry d A I J) (a : A) (i : I) (j : J) : Set (Euclidean d) :=
  pointNeighborhood (G.group a i j) G.radius

def nearMeasure (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (i : I) (j : J) : WeightedPointSet (Euclidean d) := Q.restrict (G.near a i j)

def farMeasure (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d)) :
    WeightedPointSet (Euclidean d) := Q.restrict (farFromInput G.input G.radius)

/-- E_aij(theta), with the circle-realized, unit-weight input group. -/
def projectionError (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (i : I) (j : J) (θ : Euclidean d) : ℝ :=
  (G.nearMeasure Q a i j).sum (absProjection θ) -
    (WeightedPointSet.ofFinset (G.group a i j)).sum (absProjection θ)

def allocation (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d)) :
    RepresentativeAllocation Q A (I × J) where
  sites := fun a p => (G.nearMeasure Q a p.1 p.2).support
  subset_support := by
    intro a p
    exact Finset.filter_subset _ _
  disjoint := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro y hyp hyq
    have hyp' : y ∈ G.near p.1 p.2.1 p.2.2 := (Finset.mem_filter.mp hyp).2
    have hyq' : y ∈ G.near q.1 q.2.1 q.2.2 := (Finset.mem_filter.mp hyq).2
    exact Set.disjoint_left.mp (G.disjoint_neighborhoods p q hpq) hyp' hyq'

@[simp] theorem allocation_count (G : GroupGeometry d A I J)
    (Q : WeightedPointSet (Euclidean d)) (a : A) (i : I) (j : J) :
    (G.allocation Q).count a (i, j) = (G.nearMeasure Q a i j).supportSize := rfl

/-- A point is far from all input points iff it lies in none of the group
neighborhoods. This relates the restriction to the paper's Q_far. -/
theorem far_iff (G : GroupGeometry d A I J) (y : Euclidean d) :
    y ∈ farFromInput G.input G.radius ↔ ∀ a i j, y ∉ G.near a i j := by
  constructor
  · intro hy a i j hnear
    obtain ⟨p, hp, hdist⟩ := hnear
    exact (not_le.mpr (hy p (G.subset_input a i j hp))) hdist
  · intro hy p hp
    obtain ⟨a, i, j, hgroup⟩ := G.covers_input p hp
    by_contra hn
    exact hy a i j ⟨p, hgroup, le_of_not_gt hn⟩

end GroupGeometry

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def positiveKernel {I : Type*} [Fintype I] (α ell β : ℝ) (u v : I → ℝ) : ℝ :=
  β ^ α - (β - 2 * ell * max (dot u v) 0) ^ α

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {A I J T : Type*}
variable [Fintype A] [Fintype I] [Fintype J] [Fintype T]

def localizedReduction {r : ℕ} {Q : WeightedPointSet X}
    (allocation : RepresentativeAllocation Q A (I × J))
    (α ell : ℝ) (β : X → ℝ) (u : X → Euclidean r)
    (a : A) (i : I) (j : J) (v : Euclidean r) : ℝ :=
  ∑ y ∈ allocation.sites a (i, j), Q.weight y * positiveKernel α ell (β y) (u y) v

end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators

namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

theorem weighted_sum_congr {X : Type*} (P : WeightedPointSet X) {f g : X → ℝ}
    (h : ∀ x ∈ P.support, f x = g x) : P.sum f = P.sum g := by
  apply sum_congr rfl
  intro x hx
  rw [h x hx]

/-- Realizing a family's heights gives an actual zero-price query on the
common data hyperplane. The coreset hypothesis allows any family of size at most k. -/
theorem familyRadius_comparison {N k : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    {P Q : WeightedPointSet (Euclidean N)} (z ε : ℝ) (hz : 0 ≤ z) (he : 0 < ε)
    (h₁ : ε < 1) (hc : IsCapacitatedCoreset P Q k z ε) (hcard : Fintype.card J ≤ k)
    (c : J → Euclidean N) (h : ℝ) (e : Euclidean N) (he₁ : normSq e = 1)
    (hcₑ : ∀ i, dot (c i) e = 0) (hP : ∀ x ∈ P.support, dot x e=0)
    (hQ : ∀ x ∈ Q.support, dot x e=0) :
    let g := fun x => (finiteMin (fun j => liftedRadius x (c j) h))^z
    |Q.sum g-P.sum g| ≤ ε*P.sum g := by
  classical
  let C : Fin (Fintype.card J) → Euclidean N := fun i => c ((Fintype.equivFin J).symm i) + h • e
  let g := fun x => (finiteMin (fun j => liftedRadius x (c j) h))^z
  have hd (x : Euclidean N) (hx : dot x e=0) (j : J) :
      euclideanDistance x (c j+h•e) = liftedRadius x (c j) h := by
    unfold euclideanDistance liftedRadius
    congr 1
    rw [squaredDistance_eq, squaredDistance_eq, normSq_add,normSq_smul,dot_smul_right,
      dot_add_right,dot_smul_right,hcₑ,he₁,hx]
    ring
  have hfun (x : Euclidean N) (hx : dot x e=0) :
      finiteMin (euclideanCost z C x) = g x := by
    let f := fun j => liftedRadius x (c j) h
    have hf (j : J) : 0 ≤ f j := Real.sqrt_nonneg _
    have hmin : 0 ≤ finiteMin f := le_finiteMin _ _ hf
    have hterm (i : Fin (Fintype.card J)) :
        euclideanCost z C x i = (f ((Fintype.equivFin J).symm i))^z := by
      exact congrArg (fun v : ℝ => v^z) (hd x hx _)
    obtain ⟨j,hj⟩ := finiteMin_attained f
    apply le_antisymm
    · apply (finiteMin_le _ ((Fintype.equivFin J) j)).trans
      rw [hterm, Equiv.symm_apply_apply, hj]
    · apply le_finiteMin
      intro i
      rw [hterm]
      exact Real.rpow_le_rpow hmin (finiteMin_le _ _) hz
  have hcomp := localization_nearest_comparison he h₁ hc Fintype.card_pos hcard C
  simpa only [weighted_sum_congr P (fun x hx => hfun x (hP x hx)),
    weighted_sum_congr Q (fun x hx => hfun x (hQ x hx))] using hcomp

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets

namespace CapacitatedCoresets
open Finset

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

def measurementSquare {V : Type*} [Fintype V] (y c : V → ℝ) (N : ℝ) := normSq y+N-2*dot y c

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

def prescribedCenter {d : ℕ} (e c : Euclidean d) (N : ℝ) :=
  c + Real.sqrt (N-normSq c) • e

theorem prescribedCenter_square {d : ℕ} (e c y : Euclidean d) (N : ℝ)
    (he : normSq e=1) (hc : dot c e=0) (hy : dot y e=0) (hN : normSq c ≤ N) :
    squaredDistance y (prescribedCenter e c N) = measurementSquare y c N := by
  rw [squaredDistance_eq,prescribedCenter,normSq_add,normSq_smul,dot_smul_right,
    dot_add_right,dot_smul_right,he,hc,hy,Real.sq_sqrt (sub_nonneg.mpr hN)]
  unfold measurementSquare
  ring

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q : ℕ}

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

def measuringReference (b s β l : ℝ) := min b (s+β-l)

def measuringU (b s β L : ℝ) := measuringReference b s β 0-measuringReference b s β L

theorem measuringReference_le {b s β l l' : ℝ} (h : l ≤ l') :
    measuringReference b s β l' ≤ measuringReference b s β l :=
  min_le_min_left _ (by linarith)

theorem measuringU_bounds (b s β L : ℝ) (hL : 0 ≤ L) :
    0 ≤ measuringU b s β L ∧ measuringU b s β L ≤ L := by
  have hr := measuringReference_le (b:=b) (s:=s) (β:=β) hL
  refine ⟨sub_nonneg.mpr hr,?_⟩
  unfold measuringU measuringReference
  rcases le_total b (s+β-L) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith)]
    linarith
  · rw [min_eq_right h]
    linarith [min_le_right b (s+β-0)]

theorem measuring_active_reference (b s β L : ℝ) (hL : 0 ≤ L) (hr : s+β ≤ b) :
    measuringU b s β L= L := by
  unfold measuringU measuringReference
  rw [min_eq_right (by linarith),min_eq_right (by linarith)]
  ring

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

theorem finiteMin_equivalence [Nonempty I] [Nonempty J] (e : I ≃ J) (f : J → ℝ) :
    finiteMin (fun i => f (e i))= finiteMin f := by
  apply le_antisymm
  · apply le_finiteMin
    intro j
    simpa using finiteMin_le (fun i => f (e i)) (e.symm j)
  · apply le_finiteMin
    intro i
    exact finiteMin_le _ _

theorem finiteMin_congr' {f g : I → ℝ} (h : ∀ i, f i = g i) : finiteMin f= finiteMin g :=
  congrArg finiteMin (funext h)

theorem measured_family_comparison {d k : ℕ} [Nonempty J]
    {P Q : WeightedPointSet (Euclidean d)} {ε z : ℝ} (he : 0 < ε) (he₁ : ε < 1)
    (hc : IsCapacitatedCoreset P Q k z ε) (hk : Fintype.card J ≤ k)
    (C : J → Euclidean d) (β : J → ℝ) (w : Euclidean d → J → ℝ) (budget : Euclidean d → ℝ)
    (hreal : ∀ y, y ∈ P.support ∨ y ∈ Q.support → ∀ j, euclideanDistance y (C j)^z = w y j)
    (hbudget : ∀ y ∈ P.support, ∀ j,
      (1-ε)*w y j+β j = finiteMin (fun i => (1-ε)*w y i+β i) → w y j ≤ budget y) :
    |Q.sum (fun y => finiteMin (fun j => w y j+β j))-P.sum (fun y => finiteMin (fun j => w y j+β j))|
      ≤ ε*P.sum budget := by
  classical
  let e := (Fintype.equivFin J).symm
  let n := Fintype.card J
  letI : NeZero n := ⟨Fintype.card_ne_zero⟩
  let c (j : Fin n) := C (e j)
  let p (j : Fin n) := β (e j)
  let cost := euclideanCost z c
  let choose (y : Euclidean d) := Classical.choose (finiteMin_attained (fun i => (1-ε)*cost y i+p i))
  have hchoice (y : Euclidean d) := Classical.choose_spec (finiteMin_attained (fun i => (1-ε)*cost y i+p i))
  have hmin (y : Euclidean d) (hy : y ∈ P.support ∨ y ∈ Q.support) (γ : ℝ) :
      finiteMin (fun i => γ*cost y i+p i) = finiteMin (fun j => γ*w y j+β j) := by
    calc
      _ = finiteMin (fun i : Fin n => γ*w y (e i)+β (e i)) :=
        finiteMin_congr' fun i => by rw [show cost y i= w y (e i) from hreal y hy _]
      _ = _ := finiteMin_equivalence e (fun j => γ*w y j+β j)
  have h := lemma10_5_priced_comparison he he₁ hc Fintype.card_pos hk c p choose (fun y _ => hchoice y)
  have hsum (T : WeightedPointSet (Euclidean d)) (hT : ∀ y ∈ T.support, y ∈ P.support ∨ y ∈ Q.support) :
      pricedCost T cost p 1 = T.sum (fun y => finiteMin (fun j => w y j+β j)) := by
    apply weighted_sum_congr T
    intro y hy
    simpa only [one_mul] using hmin y (hT y hy) 1
  change |pricedCost Q cost p 1-pricedCost P cost p 1| ≤ _ at h
  rw [hsum Q (fun _ hy => Or.inr hy),hsum P (fun _ hy => Or.inl hy)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ he.le
  apply P.sum_mono
  intro y hy
  have hj := hchoice y
  change (1-ε)*cost y (choose y)+p (choose y) = _ at hj
  have hh : cost y (choose y)= w y (e (choose y)) := hreal y (Or.inl hy) _
  rw [hh,hmin y (Or.inl hy)] at hj
  change cost y (choose y) ≤ _
  exact hh.le.trans (hbudget y hy _ hj)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}

theorem measureMinBool (f : Bool → ℝ) : finiteMin f= min (f true) (f false) :=
  le_antisymm (le_min (finiteMin_le _ _) (finiteMin_le _ _))
    (le_finiteMin _ _ fun b => by cases b <;> simp)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}

attribute [local instance] Classical.propDecidable

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset Real
variable {B q D r s : ℕ}

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real Finset
theorem measurement_baseline_stability {α R x η : ℝ} (hα : 1 ≤ 2*α) (hR : 0 ≤ R) (hR₁ : R ≤ 4)
    (hx : 0 ≤ x) (hη : η ≤ 1) (hclose : |x-sqrt R| ≤ η) :
    |x^(2*α)-R^α| ≤ (2*α*3^(2*α-1))*η := by
  have hS := Real.sqrt_nonneg R
  have hS' : sqrt R ≤ 2 := by nlinarith [Real.sq_sqrt hR]
  have hx' : x ≤ 3 := by linarith [(abs_le.mp hclose).2]
  have hder (y : ℝ) := Real.hasDerivAt_rpow_const (x:=y) (p:=2*α) (Or.inr hα)
  have hbound (y : ℝ) (hy : y ∈ Set.Icc 0 3) :
      ‖deriv (fun v : ℝ => v^(2*α)) y‖ ≤ 2*α*3^(2*α-1) := by
    rw [(hder y).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [hy.1] : 0 ≤ 2*α*y^(2*α-1))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 (by linarith)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => (hder y).differentiableAt) hbound
    (convex_Icc 0 3) (show sqrt R ∈ Set.Icc 0 3 by exact ⟨hS,by linarith⟩)
    (show x ∈ Set.Icc 0 3 from ⟨hx,hx'⟩)
  have he : (sqrt R)^(2*α) = R^α := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hR]; congr 1; ring
  simp only [Real.norm_eq_abs,he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hclose (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)))

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {I X : Type*} [Fintype I]

/-- Integrating a function over a finite disjoint family and its complement.
This applies equally to the mass identity and to signed interpolated costs. -/
theorem weighted_partition_sum (Q : WeightedPointSet X) (s : I → Set X) (far : Set X)
    (hdis : ∀ i j, i≠j → Disjoint (s i) (s j))
    (hfar : ∀ x, x ∈ far ↔ ∀ i, x ∉ s i) (f : X → ℝ) :
    Q.sum f=(Q.restrict far).sum f+∑ i, (Q.restrict (s i)).sum f := by
  classical
  simp only [WeightedPointSet.restrict_sum]
  rw [Finset.sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ far
  · have hn := (hfar x).mp hx
    simp [hx,hn]
  · rw [hfar] at hx
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    have hsum : (∑ j, if x ∈ s j then Q.weight x*f x else 0)= Q.weight x*f x := by
      rw [sum_eq_single i,if_pos hi]
      · intro j _ hji
        exact if_neg (fun hj => Set.disjoint_left.mp (hdis j i hji) hj hi)
      · simp
    have hf := fun h => ((hfar x).mp h i) hi
    simp only [if_neg hf,zero_add]
    exact hsum.symm

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets.GroupGeometry
open Finset
variable {d : ℕ} {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]
variable (G : GroupGeometry d A I J)

theorem measure_partition (Q : WeightedPointSet (Euclidean d)) (f : Euclidean d → ℝ) :
    Q.sum f = (G.farMeasure Q).sum f + ∑ a, ∑ i, ∑ j, (G.nearMeasure Q a i j).sum f := by
  let s (v : A × I × J) := G.near v.1 v.2.1 v.2.2
  have hh := weighted_partition_sum Q s (farFromInput G.input G.radius)
    (fun g h hn => G.disjoint_neighborhoods g h hn) (fun y => by
      rw [G.far_iff]; exact ⟨fun h ⟨a,i,j⟩ => h a i j,fun h a i j => h (a,i,j)⟩) f
  simpa only [Fintype.sum_prod_type,s,nearMeasure,farMeasure] using hh

def nearMass (Q : WeightedPointSet (Euclidean d)) (a : A) :=
  ∑ i, ∑ j, (G.nearMeasure Q a i j).mass

theorem mass_partition (Q : WeightedPointSet (Euclidean d)) :
    ∑ a, G.nearMass Q a = Q.mass-(G.farMeasure Q).mass := by
  have h := G.measure_partition Q (fun _ => 1)
  change Q.mass = (G.farMeasure Q).mass+∑ a, G.nearMass Q a at h
  linarith

end CapacitatedCoresets.GroupGeometry
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {A L : Type*} [Fintype A] [Nonempty A] [Fintype L]

/-- Equation (33), with the priced error denoted by E. -/
theorem far_contributions_total (ν U : A → ℝ) (n far cap E : ℝ)
    (hmass : ∑ a, ν a = n - far)
    (htest : ∀ a, cap * ν a + U a ≤ n * cap / Fintype.card A + E) :
    ∑ a, U a ≤ cap * far + (Fintype.card A : ℝ) * E := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : cap * (∑ a, ν a) + ∑ a, U a ≤ n * cap + (Fintype.card A : ℝ) * E := by
    calc
      cap * (∑ a, ν a) + ∑ a, U a = ∑ a, (cap * ν a + U a) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _a : A, (n * cap / Fintype.card A + E) :=
        Finset.sum_le_sum (fun a _ => htest a)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hA]
        <;> ring
  rw [hmass] at hs
  linarith

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {X : Type*}

theorem paired_absolute_budget (P Q : WeightedPointSet X) (f g : X → ℝ) (E F : ℝ)
    (hf : |Q.sum f-P.sum f| ≤ E) (hg : |Q.sum g-P.sum g| ≤ F) :
    |Q.sum (fun x => f x-g x)-P.sum (fun x => f x-g x)| ≤ E+F := by
  rw [WeightedPointSet.sum_sub,WeightedPointSet.sum_sub]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hf).1,(abs_le.mp hg).2],
    by linarith [(abs_le.mp hf).2,(abs_le.mp hg).1]⟩

variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq J]
variable {d r : ℕ}
theorem GroupGeometry.single_copy_test (G : GroupGeometry d A I J) (Q : WeightedPointSet (Euclidean d))
    (a : A) (L : ℝ) (U : Euclidean d → ℝ)
    (hnear : ∀ a' i j x, x ∈ (G.nearMeasure Q a' i j).support → U x= if a'= a then L else 0) :
    Q.sum U=(G.farMeasure Q).sum U+L*G.nearMass Q a := by
  have hs (a' : A) (i : I) (j : J) : (G.nearMeasure Q a' i j).sum U =
      if a'= a then L*(G.nearMeasure Q a' i j).mass else 0 := by
    rw [weighted_sum_congr _ (hnear a' i j),WeightedPointSet.sum_const]
    by_cases ha : a'= a <;> simp [ha,mul_comm]
  rw [G.measure_partition Q U]
  simp [hs,GroupGeometry.nearMass,sum_ite_irrel,mul_sum]

variable {B q D r s M k : ℕ} [NeZero B] [NeZero q] [NeZero D] [NeZero M]

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real
abbrev VertexIndex (D : ℕ) := Fin D → Bool
abbrev VertexAxis (D s : ℕ) := (Fin D ⊕ Fin 2) ⊕ Fin s
abbrev VertexSpace (D s : ℕ) := Euclidean (Fintype.card (VertexAxis D s))
def vertexBlocks {D s : ℕ} (v : Fin D → ℝ) (p : Fin 2 → ℝ) (e : Fin s → ℝ) : VertexAxis D s → ℝ :=
  Sum.elim (Sum.elim v p) e
theorem vertex_dot {D s : ℕ} (a a' : Fin D → ℝ) (b b' : Fin 2 → ℝ) (e e' : Fin s → ℝ) :
    dot (vertexBlocks a b e) (vertexBlocks a' b' e') = dot a a'+dot b b'+dot e e' := by
  simp [dot,vertexBlocks,Fintype.sum_sum_type]

def vertexIdeal {D : ℕ} (s : ℕ) (a : VertexIndex D) : VertexSpace D s :=
  toCoordinates (vertexBlocks (gridSigns a 1) 0 0)
def vertexSite {D m : ℕ} (s : ℕ) (τ : ℝ) (v : VertexIndex D × Fin m) : VertexSpace D s :=
  toCoordinates (vertexBlocks (gridSigns v.1 1) (regularCircle τ v.2) 0)
def vertexGroup {D : ℕ} (s m : ℕ) (τ : ℝ) (a : VertexIndex D) :=
  WeightedPointSet.indexedSites (fun j : Fin m => vertexSite s τ (a,j))
def vertexInput (D s m : ℕ) (τ : ℝ) := WeightedPointSet.indexedSites (@vertexSite D m s τ)

theorem vertex_sign_separation {D : ℕ} [NeZero D] (a b : VertexIndex D) (hne : a≠b) :
    4/(D:ℝ) ≤ squaredDistance (gridSigns a 1) (gridSigns b 1) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have h := single_le_sum (f:=fun i => (gridSigns a 1 i-gridSigns b 1 i)^2)
    (fun i (_ : i∈univ) => sq_nonneg _) (mem_univ j)
  have heq : (gridSigns a 1 j-gridSigns b 1 j)^2=4/(D:ℝ) := by
    cases ha : a j <;> cases hb : b j <;> simp_all only [gridSigns,cubeSign,Bool.false_eq_true,if_false,if_true,one_mul]
    all_goals first | exact False.elim (hj rfl) | rw [← sub_div,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] <;> norm_num
  exact heq ▸ h

theorem vertex_ideal_dot {D : ℕ} [NeZero D] (a b : VertexIndex D) (hne : a≠b) :
    dot (gridSigns a 1) (gridSigns b 1) ≤ 1-2/(D:ℝ) := by
  have h := vertex_sign_separation a b hne
  rw [squaredDistance_eq] at h
  simp only [normSq,gridSigns_norm_sq,one_pow,div_eq_mul_inv] at h
  simp only [div_eq_mul_inv]; linarith

theorem vertexSite_injective {D m s : ℕ} [NeZero D] (τ : ℝ) (hτ : 0<τ) :
    Function.Injective (@vertexSite D m s τ) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have h := toCoordinates_injective he
  have hsign : gridSigns a 1= gridSigns b 1 := funext fun v => congrFun h (.inl (.inl v))
  have hd : (0:ℝ)< D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hab : a= b := by
    by_contra hn
    have hh := vertex_sign_separation a b hn
    rw [hsign] at hh
    simp [squaredDistance] at hh
    linarith [(div_pos (by norm_num : (0:ℝ)<4) hd)]
  exact Prod.ext hab (regularCircle_injective m τ hτ (funext fun v => congrFun h (.inl (.inr v))))

theorem vertex_input_card {D s m : ℕ} [NeZero D] (τ : ℝ) (hτ : 0<τ) :
    (vertexInput D s m τ).card=2^D*m := (WeightedPointSet.indexedSites_card _ (vertexSite_injective τ hτ)).trans (by simp [VertexIndex])

theorem vertexSite_norm {D m : ℕ} [NeZero D] (s : ℕ) (τ : ℝ) (v : VertexIndex D × Fin m) :
    normSq (vertexSite s τ v)=1+τ^2 := by
  rw [vertexSite,normSq_toCoordinates,normSq,vertex_dot,gridSigns_norm_sq,show dot (regularCircle τ v.2) (regularCircle τ v.2)=_ from regularCircle_norm_sq τ v.2]
  simp [dot]

theorem vertexIdeal_norm {D : ℕ} [NeZero D] (s : ℕ) (a : VertexIndex D) : normSq (vertexIdeal s a)=1 := by
  simp [vertexIdeal,normSq_toCoordinates,normSq,vertex_dot,gridSigns_norm_sq,grid_dot_zero]

theorem vertexSite_circle {D m : ℕ} [NeZero D] (s : ℕ) (τ : ℝ) (hτ : 0≤τ) (v : VertexIndex D × Fin m) :
    euclideanDistance (vertexSite s τ v) (vertexIdeal s v.1)=τ := by
  unfold euclideanDistance
  rw [squaredDistance_eq,vertexSite_norm,vertexIdeal_norm,vertexSite,vertexIdeal,dot_toCoordinates,vertex_dot,gridSigns_norm_sq]
  simp only [one_pow,grid_dot_zero,add_zero]
  rw [show 1+τ^2+1-2*1=τ^2 by ring,sqrt_sq hτ]

theorem vertexSite_separation {D s m : ℕ} [NeZero D] (τ : ℝ) (a b : VertexIndex D) (hne : a≠b) (i j : Fin m) :
    4/(D:ℝ) ≤ squaredDistance (vertexSite s τ (a,i)) (vertexSite s τ (b,j)) := by
  rw [vertexSite,vertexSite,squaredDistance_toCoordinates]
  have h : squaredDistance (gridSigns a 1) (gridSigns b 1) ≤
      squaredDistance (vertexBlocks (gridSigns a 1) (regularCircle τ i) (0:Fin s→ℝ))
        (vertexBlocks (gridSigns b 1) (regularCircle τ j) 0) := by
    simp only [squaredDistance,vertexBlocks,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
      sub_self,zero_pow (by decide : 2≠0),sum_const_zero,add_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  exact (vertex_sign_separation a b hne).trans h

def vertexGeometry {D : ℕ} [NeZero D] (s m : ℕ) (τ η : ℝ) (hη : 0<η) (hsep : (2*η)^2<4/(D:ℝ)) :
    GroupGeometry (Fintype.card (VertexAxis D s)) (VertexIndex D) Unit Unit where
  input := vertexInput D s m τ
  group a _ _ := vertexGroup s m τ a
  subset_input a _ _ p h := by
    obtain ⟨j,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp h
    exact (WeightedPointSet.mem_indexedSites _ _).mpr ⟨(a,j),rfl⟩
  covers_input p h := by
    obtain ⟨⟨a,j⟩,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp h
    exact ⟨a,(),(),(WeightedPointSet.mem_indexedSites _ _).mpr ⟨j,rfl⟩⟩
  radius := η
  radius_pos := hη
  disjoint_neighborhoods := by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ hne
    have hab : a≠b := by rintro rfl; exact hne rfl
    apply Set.disjoint_left.mpr
    rintro y ⟨p,hp,hyp⟩ ⟨u,hu,hyu⟩
    obtain ⟨i,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp hp
    obtain ⟨j,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp hu
    let p := vertexSite s τ (a,i)
    let u := vertexSite s τ (b,j)
    have htri := euclideanDistance_triangle p y u
    rw [euclideanDistance_comm p y] at htri
    have hd : euclideanDistance p u≤2*η := by linarith only [htri,hyp,hyu]
    have hh := pow_le_pow_left₀ (euclideanDistance_nonneg p u) hd 2
    rw [euclideanDistance,sq_sqrt (squaredDistance_nonneg _ _)] at hh
    exact hsep.not_ge ((vertexSite_separation (s:=s) τ a b hab i j).trans hh)

theorem vertex_reserve {D m s : ℕ} (τ : ℝ) (Q : WeightedPointSet (VertexSpace D s)) (hs : Q.supportSize< s) :
    ∃ e : VertexSpace D s, normSq e=1 ∧
      (∀ c : VertexAxis D s → ℝ, (∀ i, c (.inr i)=0) → dot (toCoordinates c) e=0) ∧
      (∀ x ∈ vertexInput D s m τ, dot x e=0) ∧ (∀ y ∈ Q.support, dot y e=0) := by
  let v (y : Q.support) (i : Fin s) := fromCoordinates (V:=VertexAxis D s) y (.inr i)
  obtain ⟨e,he,horth⟩ := exists_unit_orthogonal v (by simpa only [Fintype.card_coe,WeightedPointSet.supportSize] using hs)
  let u := vertexBlocks (0:Fin D→ℝ) 0 e
  have hpair (x : VertexAxis D s → ℝ) : dot u x= dot e (fun i => x (.inr i)) := by
    simp [u,dot,vertexBlocks,Fintype.sum_sum_type]
  have hall (c : VertexAxis D s→ℝ) (hc : ∀ i, c (.inr i)=0) : dot (toCoordinates c) (toCoordinates u)=0 := by
    rw [dot_toCoordinates,dot_comm,hpair]
    simp [dot,hc]
  refine ⟨toCoordinates u,?_,hall,?_,?_⟩
  · rw [normSq_toCoordinates,normSq,hpair]; exact he
  · intro x hx
    obtain ⟨v,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp hx
    exact hall _ (fun _ => rfl)
  · intro y hy
    rw [dot_comm,dot_toCoordinates_left,hpair]
    exact horth ⟨y,hy⟩
end CapacitatedCoresets
end
end

section

noncomputable section

namespace CapacitatedCoresets

theorem logScale_ge_one (k : ℕ) (hk : 1 ≤ k) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) : 1 ≤ logScale k ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : (1 : ℝ) ≤ (k : ℝ) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hh := Real.log_nonneg hratio
  dsimp only [logScale]
  linarith

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real
/-- The mean-value estimate at a large radius, scaled to radius one. -/
theorem vertex_power_close (z R x η : ℝ) (hz : 1≤ z) (hR : 1≤ R) (hx : 0≤ x)
    (hη : 0≤η) (hη₁ : η≤1) (hclose : |x-R|≤η) :
    |x^z-R^z| ≤ (z*3^(z-1))*η*R^(z-1) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hclose' : |x/R-sqrt (1:ℝ)|≤η/R := by
    rw [sqrt_one,show x/R-1=(x-R)/R by field_simp,abs_div,abs_of_pos hR₀]
    exact div_le_div_of_nonneg_right hclose hR₀.le
  have h := measurement_baseline_stability (α:=z/2) (by linarith : 1≤2*(z/2)) (by norm_num : (0:ℝ)≤1)
    (by norm_num) (div_nonneg hx hR₀.le) ((div_le_one₀ hR₀).2 (hη₁.trans hR)) hclose'
  rw [show 2*(z/2)= z by ring,one_rpow,Real.div_rpow hx hR₀.le,
    show x^z/R^z-1=(x^z-R^z)/R^z by field_simp [(rpow_pos_of_pos hR₀ z).ne'],abs_div,abs_of_pos (rpow_pos_of_pos hR₀ z)] at h
  have hh := (div_le_iff₀ (rpow_pos_of_pos hR₀ z)).mp h
  rw [Real.rpow_sub_one hR₀.ne']
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem vertex_power_increment (z R x h : ℝ) (hz : 1≤ z) (hR : 0< R) (hh : 0≤ h) (hx : R+h≤ x) :
    R^z+z*R^(z-1)*h ≤ x^z := by
  have ht := one_add_mul_self_le_rpow_one_add (s:=h/R) (by linarith [div_nonneg hh hR.le]) hz
  have hu := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hR.le z)
  rw [← Real.mul_rpow (by linarith [div_nonneg hh hR.le]) hR.le,
    show (1+h/R)*R= R+h by field_simp] at hu
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hx (by linarith))
  rw [Real.rpow_sub_one hR.ne']
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

/-- Selection of the vertex-copy dimension in Section 10.7. The threshold
D0 is fixed, so failure at the first dimension is a fixed precision regime. -/
theorem vertex_dimension (z d₀ : ℕ) (hz : 1≤ z) (hd₀ : 1≤ d₀) (ε κ L : ℝ)
    (he : 0<ε) (hκ : 0<κ) (hκ₁ : κ≤1) (hL : 1≤ L) (heL : 1/ε≤ exp L)
    (hfirst : ε*((2:ℝ)^d₀)^(1/(z:ℝ))*(d₀:ℝ)^4 ≤ κ) :
    ∃ D : ℕ, d₀≤ D ∧ ε*((2:ℝ)^D)^(1/(z:ℝ))*(D:ℝ)^4 ≤ κ ∧
      (∀ i : ℕ, D < i → κ < ε*((2:ℝ)^i)^(1/(z:ℝ))*(i:ℝ)^4) ∧
      (D:ℝ)+1 ≤ ((z:ℝ)/log 2+1)*L ∧
      κ^z/(2*((z:ℝ)/log 2+1)^(4*z))*ε^(-(z:ℝ))/L^(4*z) ≤ (2:ℝ)^D := by
  have hz₀ : (0:ℝ)< z := by exact_mod_cast hz
  let A (i : ℕ) := (2:ℝ)^i
  let R (i : ℕ) := (A i)^(1/(z:ℝ))
  have hA (i : ℕ) : 1≤ A i := one_le_pow₀ (by norm_num)
  have hR (i : ℕ) : 1≤ R i := Real.one_le_rpow (hA i) (by positivity)
  have hp (i : ℕ) : R i ^ z = A i := by
    rw [← Real.rpow_natCast _ z,show R i=(A i)^(1/(z:ℝ)) from rfl,← Real.rpow_mul (by positivity [hA i]),
      one_div_mul_cancel hz₀.ne',Real.rpow_one]
  let P (i : ℕ) := κ<ε*R (i+1)*((i+1:ℕ):ℝ)^4
  have hex : ∃ i, P i := by
    obtain ⟨i,hi⟩ := exists_nat_gt (κ/ε)
    have hh := (div_lt_iff₀ he).mp hi
    have h₁ : (1:ℝ)≤(i+1:ℕ) := by exact_mod_cast Nat.succ_pos i
    have h₂ := le_self_pow₀ h₁ (by decide : 4≠0)
    have h₃ := le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans h₁) 4) (hR (i+1))
    refine ⟨i,?_⟩
    dsimp only [P]
    push_cast at h₂ h₃ ⊢
    nlinarith only [hh,mul_le_mul_of_nonneg_left (h₂.trans h₃) he.le,he]
  let D := Nat.find hex
  have hfail : P D := Nat.find_spec hex
  have hmono {a b : ℕ} (hab : a≤ b) : ε*R a*(a:ℝ)^4 ≤ ε*R b*(b:ℝ)^4 := by
    have hr := Real.rpow_le_rpow (zero_le_one.trans (hA a)) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hab) (by positivity : 0≤1/(z:ℝ))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr he.le) (pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hab) 4) (by positivity) (by positivity [hR b])
  have hstart : d₀≤ D := by
    by_contra! hsmall
    exact hfail.not_ge ((hmono (by omega : D+1≤ d₀)).trans hfirst)
  have hD : 1≤ D := hd₀.trans hstart
  have hD₁ : (1:ℝ)≤ D := by exact_mod_cast hD
  have hpass : ε*R D*(D:ℝ)^4 ≤ κ := by
    have h := Nat.find_min hex (show D-1< D by omega)
    apply le_of_not_gt
    exact fun h' => h (by simpa only [P,Nat.sub_add_cancel hD] using h')
  have hrε : R D ≤ 1/ε := by
    apply (le_div_iff₀ he).2
    have h := (le_mul_of_one_le_right (show 0≤ε*R D by positivity [hR D]) (one_le_pow₀ hD₁ (n:=4))).trans hpass
    linarith
  have hdexp := pow_le_pow_left₀ (zero_le_one.trans (hR D)) (hrε.trans heL) z
  rw [hp,← Real.exp_nat_mul] at hdexp
  have hDlog : (D:ℝ)*log 2 ≤ (z:ℝ)*L := Real.exp_le_exp.mp (by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]; exact hdexp)
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  let U := (z:ℝ)/log 2+1
  have hDim : (D:ℝ)+1 ≤ U*L := by
    have h := (le_div_iff₀ hl).2 hDlog
    dsimp [U]; rw [add_mul,one_mul,div_mul_eq_mul_div]; linarith
  refine ⟨D,hstart,hpass,fun i hi => hfail.trans_le (hmono (by omega)),hDim,?_⟩
  have hD' : ((D+1:ℕ):ℝ) ≤ U*L := by simpa using hDim
  have heq : (κ^z/ε^z) ≤ A (D+1)*((D+1:ℕ):ℝ)^(4*z) := by
    have h := pow_le_pow_left₀ hκ.le hfail.le z
    simp only [mul_pow,hp,← pow_mul] at h
    apply (div_le_iff₀ (pow_pos he z)).2
    linarith only [h]
  have hh := heq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hD' (4*z)) (zero_le_one.trans (hA _)))
  have hU : 0< U := by dsimp [U]; positivity
  change _ ≤ A D
  change κ^z/ε^z ≤ (2:ℝ)^(D+1)*(U*L)^(4*z) at hh
  rw [pow_succ,mul_pow] at hh
  rw [Real.rpow_neg he.le,Real.rpow_natCast]
  dsimp only [A]
  change κ^z/(2*U^(4*z))*(ε^z)⁻¹/L^(4*z) ≤ _
  field_simp at hh ⊢
  linarith only [hh]
end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset
def vertexEtaConstant (z : ℝ) := 1/(1000*(1+z*3^(z-1)))
def vertexSignal (z R d : ℝ) := R^(z-1)/(100*d)
def vertexPrice (z R r₂ L : ℝ) := r₂^(z/2)-R^z-L

theorem vertex_margins {d z R ε : ℝ} (hd : 1≤ d) (hz : 1≤ z) (hR : 1≤ R) (he : 0≤ε)
    (hprec : ε*R*d ≤ 1/100) :
    let η := vertexEtaConstant z/d
    let L := vertexSignal z R d
    0<η ∧ η≤1 ∧ η≤1/(4*d) ∧ (2*η)^2<4/d ∧ 0< L ∧
    (z*3^(z-1))*η ≤ L/10 ∧ (z*3^(z-1))*η*R^(z-1) ≤ L/10 ∧ ε*R^z≤ L := by
  intro η L
  let f := z*3^(z-1)
  let b := vertexEtaConstant z
  have hf : 0< f := by dsimp [f]; positivity
  have hd₀ := zero_lt_one.trans_le hd
  have hR₀ := zero_lt_one.trans_le hR
  have hb : 0< b := by dsimp [b,vertexEtaConstant]; positivity
  have hval : 1000*b*(1+f)=1 := by dsimp [b,vertexEtaConstant,f]; field_simp
  have hb₁ : b≤1/1000 := by nlinarith [mul_nonneg hb.le hf.le]
  have hfb : f*b ≤ 1/1000 := by nlinarith only [hval,hb]
  have hη : 0<η := div_pos hb hd₀
  have hη₁ : η ≤ b := div_le_self hb.le hd
  have hdη : η*d= b := div_mul_cancel₀ _ hd₀.ne'
  have hcut : η≤1/(4*d) := (le_div_iff₀ (by positivity)).2 (by nlinarith only [hdη,hb₁])
  have hsep : (2*η)^2<4/d := (lt_div_iff₀ hd₀).2 (by
    have hx := mul_le_mul_of_nonneg_left hb₁ hη.le
    nlinarith only [show η*(η*d)=η*b by rw [hdη],hx,hη₁,hb₁])
  have hpow := one_le_rpow hR (sub_nonneg.mpr hz)
  have hL : 0< L := by dsimp [L,vertexSignal]; positivity
  have hfη : f*η ≤ (1/1000)/d := by apply (le_div_iff₀ hd₀).2; nlinarith only [hfb,congrArg (f*·) hdη]
  have hbig := mul_le_mul_of_nonneg_right hfη (zero_le_one.trans hpow)
  have heq : (1/1000/d)*R^(z-1) = L/10 := by dsimp [L,vertexSignal]; ring
  have hp := hbig.trans_eq heq
  have hpr : ε*R^z ≤ L := by
    rw [show R^z= R^(z-1)*R by rw [← rpow_add_one hR₀.ne',sub_add_cancel]]
    apply (le_div_iff₀ (by positivity : 0<100*d)).2
    nlinarith only [mul_le_mul_of_nonneg_right hprec (zero_le_one.trans hpow)]
  exact ⟨hη,by linarith,hcut,hsep,hL,(le_mul_of_one_le_right (mul_nonneg hf.le hη.le) hpow).trans hp,hp,hpr⟩

theorem vertex_distance_read {d : ℕ} (y p b : Euclidean d) (D z ε R r₂ : ℝ)
    (hd : 1≤ D) (hz : 1≤ z) (he : 0<ε) (he₁ : ε<1/4) (hR : 1≤ R) (hr₂ : 0≤ r₂) (hr₂' : r₂≤2)
    (hprec : ε*R*D ≤ 1/100) (hp : euclideanDistance p 0= sqrt r₂)
    (hnear : euclideanDistance y p ≤ vertexEtaConstant z/D) :
    let L := vertexSignal z R D
    let β := vertexPrice z R r₂ L
    let base := euclideanDistance y 0^z
    let aux := euclideanDistance y b ^ z
    (euclideanDistance p b= R → measuringU base aux β L= L) ∧
    (R^2+2*R/D ≤ squaredDistance p b → measuringU base aux β L=0 ∧
      ∀ l : ℝ, l≤ L → (1-ε)*base < (1-ε)*aux+β-l) := by
  intro L β base aux
  let η := vertexEtaConstant z/D
  obtain ⟨hη,hη₁,hηD,_,hL,hbaseMargin,hauxMargin,hdiscount⟩ := vertex_margins hd hz (by linarith : 1≤ R) he.le hprec
  have hbase : |base-r₂^(z/2)| ≤ L/10 := by
    have hh := (abs_euclideanDistance_sub_le y p 0).trans hnear
    rw [hp] at hh
    have h := measurement_baseline_stability (α:=z/2) (by linarith) hr₂ (by linarith) (euclideanDistance_nonneg _ _) hη₁ hh
    rw [show 2*(z/2)= z by ring] at h
    exact h.trans hbaseMargin
  have hb₀ := (abs_le.mp hbase).1
  have hb₁ := (abs_le.mp hbase).2
  have haux := (abs_euclideanDistance_sub_le y p b).trans hnear
  have hd₀ := zero_lt_one.trans_le hd
  constructor
  · intro hh
    rw [hh] at haux
    have hu := (vertex_power_close z R _ η hz (by linarith) (euclideanDistance_nonneg y b) hη.le hη₁ haux).trans hauxMargin
    apply measuring_active_reference _ _ _ _ hL.le
    dsimp only [β,vertexPrice]
    linarith only [hb₀,(abs_le.mp hu).2, hL]
  · intro hh
    have hR₀ : 0< R := by linarith
    have hd' := (one_div_le_one_div_of_le zero_lt_one hd)
    have hsq : (R+1/(2*D))^2 ≤ R^2+2*R/D := by
      field_simp
      nlinarith only [mul_le_mul hR hd zero_le_one hR₀.le]
    have hdistance : R+1/(2*D) ≤ euclideanDistance p b :=
      (le_sqrt (by positivity) (squaredDistance_nonneg _ _)).2 (hsq.trans hh)
    have hy : R+1/(4*D) ≤ euclideanDistance y b := by
      have ha := (abs_le.mp haux).1
      have hfrac : 1/(2*D)=2*(1/(4*D)) := by ring
      rw [hfrac] at hdistance
      linarith
    have hgap : R^z+25*L≤ aux := by
      apply le_trans _ (vertex_power_increment z R _ (1/(4*D)) hz hR₀ (by positivity) hy)
      have hpos : 0 ≤ R^(z-1)/(4*D) := by positivity
      rw [show 25*L= R^(z-1)/(4*D) by dsimp only [L,vertexSignal]; ring,
        show z*R^(z-1)*(1/(4*D))= z*(R^(z-1)/(4*D)) by ring]
      linarith only [mul_le_mul_of_nonneg_right hz hpos]
    have hbase₀ : 0≤ base := Real.rpow_nonneg (euclideanDistance_nonneg _ _) _
    have hoff : base ≤ aux+β-L := by dsimp only [β,vertexPrice]; linarith only [hb₁,hgap,hL]
    refine ⟨?_,?_⟩
    · unfold measuringU measuringReference
      rw [min_eq_left hoff,min_eq_left (by linarith)]; ring
    · intro l hl
      have h₁ := mul_le_mul_of_nonneg_left hgap (show 0≤1-ε by linarith)
      have h₂ := mul_lt_mul_of_pos_right he₁ hL
      dsimp only [β,vertexPrice]
      nlinarith only [h₁,h₂,hdiscount,hb₁,hl,hL,mul_nonneg he.le hbase₀]
end CapacitatedCoresets
end
end

section

noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

universe u
variable {X : Type u} {k : ℕ}

theorem Assignment.column_lower_bound {P : WeightedPointSet X} {h : Fin k → ℝ}
    (a : Assignment P h) (c : X → Fin k → ℝ) (lower : Fin k → ℝ)
    (hlower : ∀ x : P.support, ∀ i, lower i ≤ c x i) :
    (∑ i, h i * lower i) ≤ a.cost c := by
  calc
    (∑ i, h i * lower i) = ∑ i, ∑ x : P.support, a.entry x i * lower i := by
      simp_rw [← a.col_sum, Finset.sum_mul]
    _ = ∑ x : P.support, ∑ i, a.entry x i * lower i := Finset.sum_comm
    _ ≤ a.cost c := by
      apply Finset.sum_le_sum
      intro x hx
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hlower x i) (a.nonneg x i)

theorem transportCost_column_lower_bound (P : WeightedPointSet X)
    (c : X → Fin k → ℝ) (h lower : Fin k → ℝ) (hh : FeasibleLoad P.mass h)
    (hlower : ∀ x : P.support, ∀ i, lower i ≤ c x i) :
    (∑ i, h i * lower i) ≤ transportCost P c h :=
  le_transportCost P hh c (fun a => a.column_lower_bound c lower hlower)

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real
/-- The loads induced by a deterministic assignment, now for arbitrary
locations and any power. Every entry in a column pays its stated lower cost. -/
theorem prescribed_column_test {I : Type*} [Fintype I] {d k : ℕ} [NeZero k]
    (p : I → Euclidean d) (hp : Function.Injective p) (Q : WeightedPointSet (Euclidean d))
    {z ε : ℝ} (he : 0≤ε)
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)) Q k z ε)
    (C : Fin k → Euclidean d) (j : I → Fin k) (lower : Fin k → ℝ)
    (hlower : ∀ y ∈ Q.support, ∀ i, lower i ≤ euclideanCost z C y i) :
    (∑ x, lower (j x)) ≤ (1+ε)*∑ x, euclideanCost z C (p x) (j x) := by
  classical
  let P := WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)
  let choose := Function.extend p j (fun _ => (0:Fin k))
  have hj x : choose (p x)= j x := hp.extend_apply _ _ x
  let h := inducedLoads P choose
  let a := deterministicAssignment P choose
  have hP : FeasibleLoad P.mass h := a.loads_feasible
  have hQ : FeasibleLoad Q.mass h := hc.1 ▸ hP
  have hcolumn : (∑ x, lower (j x)) = ∑ i, h i*lower i := by
    calc
      _ = P.sum (fun y => lower (choose y)) := by rw [WeightedPointSet.ofIndexed_sum p hp]; simp only [hj]
      _ = a.cost (fun _ i => lower i) := (deterministicAssignment_cost P choose _).symm
      _ = _ := by
        unfold Assignment.cost
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_mul,a.col_sum]
  have hlo : (∑ x, lower (j x)) ≤ capacitatedCost Q z C h :=
    hcolumn.trans_le (transportCost_column_lower_bound Q _ _ _ hQ (fun y i => hlower y y.property i))
  have hhi : capacitatedCost P z C h ≤ ∑ x, euclideanCost z C (p x) (j x) := by
    apply (transportCost_le_assignment P (euclideanCost_nonneg z C) a).trans_eq
    rw [deterministicAssignment_cost,WeightedPointSet.ofIndexed_sum p hp]
    simp only [hj]
  have hquery := (abs_le.mp (hc.2 k (Nat.pos_of_ne_zero (NeZero.ne k)) le_rfl C h hP)).2
  linarith only [hlo,hquery,mul_le_mul_of_nonneg_left hhi (by linarith : 0≤1+ε)]

/-- Fewer than k representatives leave one of k disjoint unit balls empty.
The separated centers and the balls are fixed before the coreset. -/
theorem empty_unit_ball {d k : ℕ} (C : Fin k → Euclidean d)
    (hsep : ∀ i j, i≠j → 2≤ euclideanDistance (C i) (C j))
    (Q : WeightedPointSet (Euclidean d)) (hs : Q.supportSize< k) :
    ∃ i, ∀ y ∈ Q.support, 1≤ euclideanDistance y (C i) := by
  classical
  by_contra! h
  choose y hy hd using h
  let f (i : Fin k) : Q.support := ⟨y i,hy i⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hn
    have hev : y i= y j := congrArg Subtype.val hij
    have htri := euclideanDistance_triangle (C i) (y i) (C j)
    rw [euclideanDistance_comm (C i) (y i),hev] at htri
    linarith only [hsep i j hn,hd i,hd j,htri,show euclideanDistance (y j) (C i)<1 by simpa [hev] using hd i]
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  exact hs.not_ge hcard

def elementaryCenter {k : ℕ} (i : Fin k) : Fin k ⊕ Fin 2 → ℝ := Sum.elim (spike i 4) 0
def elementarySite {k m : ℕ} (τ : ℝ) (v : Fin k × Fin m) : Fin k ⊕ Fin 2 → ℝ :=
  Sum.elim (spike v.1 4) (regularCircle τ v.2)

theorem elementary_site_injective {k m : ℕ} (τ : ℝ) (hτ : 0<τ) :
    Function.Injective (@elementarySite k m τ) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hij : i= j := by
    by_contra hn
    have h := congrFun he (.inl i)
    norm_num [elementarySite,spike,hn] at h
  refine Prod.ext hij (regularCircle_injective m τ hτ ?_)
  exact funext (fun l => congrFun he (.inr l))

theorem elementary_site_radius {k m : ℕ} (τ : ℝ) (hτ : 0≤τ) (v : Fin k × Fin m) :
    euclideanDistance (toCoordinates (elementarySite τ v)) (toCoordinates (elementaryCenter v.1)) = τ := by
  unfold euclideanDistance
  rw [squaredDistance_toCoordinates]
  have h : squaredDistance (elementarySite τ v) (elementaryCenter v.1)=τ^2 := by
    simp [squaredDistance,elementarySite,elementaryCenter,Fintype.sum_sum_type]
    simpa only [normSq,dot,pow_two,Fin.sum_univ_two] using regularCircle_norm_sq τ v.2
  rw [h,Real.sqrt_sq hτ]

theorem elementary_center_separation {k : ℕ} (i j : Fin k) (hn : i≠j) :
    2 ≤ euclideanDistance (toCoordinates (elementaryCenter i)) (toCoordinates (elementaryCenter j)) := by
  unfold euclideanDistance
  rw [squaredDistance_toCoordinates]
  have h := single_le_sum (f:=fun u => (elementaryCenter i u-elementaryCenter j u)^2)
    (fun u (_ : u ∈ univ) => sq_nonneg _) (mem_univ (.inl i))
  change _ ≤ squaredDistance (elementaryCenter i) (elementaryCenter j) at h
  simp only [elementaryCenter,Sum.elim_inl,spike,if_pos rfl,if_neg hn,sub_zero] at h
  change (if True then (4:ℝ) else 0)^2 ≤ squaredDistance (elementaryCenter i) (elementaryCenter j) at h
  norm_num at h
  exact (Real.le_sqrt (by norm_num) (squaredDistance_nonneg _ _)).2 (by linarith)

theorem elementary_capacitated_instance (k z : ℕ) (hk : 1≤ k) (hz : 1≤ z) (ε : ℝ) (he : 0<ε) (he₁ : ε<1) :
    CapacitatedHardInstance k z ε k := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hk₀ : (0:ℝ)< k := by exact_mod_cast hk
  have hz₀ : (0:ℝ)< z := by exact_mod_cast hz
  let m := ⌈1/ε⌉₊
  have hm : (1/ε)≤(m:ℝ) := Nat.le_ceil _
  have hm₀ : (0:ℝ)< m := (by positivity : (0:ℝ)<1/ε).trans_le hm
  let τ := (4*(k:ℝ))^(-(1/(z:ℝ)))
  have hτ : 0<τ := Real.rpow_pos_of_pos (by positivity) _
  have hpow : τ^(z:ℝ)=1/(4*k) := by
    dsimp only [τ]
    rw [← Real.rpow_mul (by positivity),show -(1/(z:ℝ))*(z:ℝ)=-1 by field_simp,Real.rpow_neg_one,one_div]
  let p (v : Fin k × Fin m) := toCoordinates (elementarySite τ v)
  let C (i : Fin k) := toCoordinates (elementaryCenter i)
  have hp : Function.Injective p := toCoordinates_injective.comp (elementary_site_injective τ hτ)
  let P := WeightedPointSet.indexedSites p
  have hn : P.card= k*m := (WeightedPointSet.indexedSites_card p hp).trans (by simp)
  have hl : (k:ℝ)/ε ≤ P.card := by
    rw [hn,Nat.cast_mul]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hm hk₀.le
  refine ⟨_,P,hl,?_⟩
  intro Q hcore
  by_contra! hsmall
  have hs : Q.supportSize< k := by exact_mod_cast hsmall
  obtain ⟨i,hempty⟩ := empty_unit_ball C elementary_center_separation Q hs
  let low (j : Fin k) : ℝ := if j= i then 1 else 0
  have hlow y (hy : y ∈ Q.support) (j : Fin k) : low j ≤ euclideanCost z C y j := by
    by_cases hh : j= i
    · subst j
      exact (if_pos rfl : low i=1).le.trans (Real.one_le_rpow (hempty y hy) hz₀.le)
    · simpa [low,hh] using euclideanCost_nonneg (z:ℝ) C y j
  have h := prescribed_column_test p hp Q he.le hcore C Prod.fst low hlow
  have hcost (v : Fin k × Fin m) : euclideanCost z C (p v) v.1 = 1/(4*k) := by
    change euclideanDistance (toCoordinates _) (toCoordinates _)^(z:ℝ)=_
    rw [elementary_site_radius τ hτ.le v,hpow]
  simp only [hcost,Finset.sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at h
  have hmass : (∑ v : Fin k × Fin m, low v.1)=(m:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [low,mul_ite]
  rw [hmass] at h
  have hcan : (k:ℝ)*m*(1/(4*k))=(m:ℝ)/4 := by field_simp
  rw [hcan] at h
  nlinarith only [h,mul_lt_mul_of_pos_right he₁ hm₀,hm₀]
end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real
variable {D m s : ℕ} [NeZero D]
def vertexChoice {D : ℕ} : Option (Fin D) → Type
  | none => Unit
  | some _ => Bool
instance (l : Option (Fin D)) : Fintype (vertexChoice l) := by cases l <;> dsimp [vertexChoice] <;> infer_instance
instance (l : Option (Fin D)) : Nonempty (vertexChoice l) := by cases l <;> dsimp [vertexChoice] <;> infer_instance

def vertexLocalT (D : ℕ) := 100*sqrt D
def vertexLocalWeight (l : Option (Fin D)) : ℝ := l.elim (99/100) (fun _ => 1/(100*(D:ℝ)))
def vertexLocalHeight (l : Option (Fin D)) : ℝ := l.elim 1 (fun _ => 0)
def vertexLocalRadius (l : Option (Fin D)) : ℝ := l.elim (sqrt 2) (fun _ => sqrt ((vertexLocalT D)^2-199))
def vertexLocalPart : (l : Option (Fin D)) → vertexChoice l → Euclidean D
  | none, _ => 0
  | some i, b => spike i (vertexLocalT D*cubeSign b)
def vertexLocalCenter (s : ℕ) (l : Option (Fin D)) (j : vertexChoice l) : VertexSpace D s :=
  toCoordinates (vertexBlocks (vertexLocalPart l j) 0 0)
def vertexLocalBary (s : ℕ) (v : ∀ l : Option (Fin D), vertexChoice l) : VertexSpace D s :=
  vertexIdeal s (fun i => v (some i))

theorem vertex_local_scale (D : ℕ) [NeZero D] :
    (vertexLocalT D)^2=10000*(D:ℝ) ∧ vertexLocalT D/sqrt D=100 ∧ vertexLocalT D/(100*D)=1/sqrt D := by
  have hd : (0:ℝ)< D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hs := sqrt_pos.mpr hd
  have h := sq_sqrt hd.le
  dsimp only [vertexLocalT]
  refine ⟨by rw [mul_pow,h]; ring,by field_simp,?_⟩
  field_simp
  nlinarith only [h]

theorem vertex_local_weight (D : ℕ) [NeZero D] :
    (∀ l : Option (Fin D), 0≤ vertexLocalWeight l) ∧
    (∑ l : Option (Fin D), vertexLocalWeight l)=1 ∧
    (∀ l : Option (Fin D), 1≤ vertexLocalRadius l) ∧
    (∑ l : Option (Fin D), vertexLocalWeight l*(vertexLocalRadius l)^2) ≤ 102*(D:ℝ) := by
  have hd : (1:ℝ)≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hT := (vertex_local_scale D).1
  have hp : 1 ≤ (vertexLocalT D)^2-199 := by linarith
  have hsum : (∑ l : Option (Fin D), vertexLocalWeight l)=1 := by
    simp only [Fintype.sum_option,vertexLocalWeight,Option.elim_none,Option.elim_some,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp <;> ring
  refine ⟨fun l => ?_,hsum,fun l => ?_,?_⟩
  · cases l <;> dsimp [vertexLocalWeight] <;> positivity
  · cases l <;> dsimp only [vertexLocalRadius,Option.elim_none,Option.elim_some]
    · exact (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    · exact (le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  · simp only [Fintype.sum_option,vertexLocalWeight,vertexLocalRadius,Option.elim_none,Option.elim_some,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,sq_sqrt (by norm_num : (0:ℝ)≤2),sq_sqrt (by linarith : 0≤(vertexLocalT D)^2-199),hT]
    field_simp
    nlinarith [sq_sqrt (show 0≤(D:ℝ)*10000-199 by linarith),sq_nonneg ((D:ℝ)-1)]

theorem vertex_local_bary (s : ℕ) (v : ∀ l : Option (Fin D), vertexChoice l) (i : Fin (Fintype.card (VertexAxis D s))) :
    ∑ l, vertexLocalWeight l * vertexLocalCenter s l (v l) i = vertexLocalBary s v i := by
  let j := (Fintype.equivFin (VertexAxis D s)).symm i
  change (∑ l, vertexLocalWeight l*vertexBlocks (vertexLocalPart l (v l)) (0:Fin 2→ℝ) (0:Fin s→ℝ) j) =
    vertexBlocks (gridSigns (fun h => v (some h)) 1) 0 (0:Fin s→ℝ) j
  rw [Fintype.sum_option]
  rcases j with (h|h)|h
  · simp [vertexLocalPart,vertexLocalWeight,vertexBlocks,spike,gridSigns,mul_ite]
    have hh := (vertex_local_scale D).2.2
    field_simp at hh ⊢
    linear_combination cubeSign (v (some h))*hh
  · simp [vertexBlocks]
  · simp [vertexBlocks]

theorem vertex_projected_distance (a : VertexIndex D) (f : Euclidean D) :
    squaredDistance (vertexIdeal s a) (toCoordinates (vertexBlocks f 0 (0:Fin s→ℝ))) =
      squaredDistance (gridSigns a 1) f := by
  rw [vertexIdeal,squaredDistance_toCoordinates]
  simp [squaredDistance,vertexBlocks,Fintype.sum_sum_type]

theorem vertex_local_radius (s : ℕ) (v : ∀ l : Option (Fin D), vertexChoice l) (l : Option (Fin D)) :
    liftedRadius (vertexLocalBary s v) (vertexLocalCenter s l (v l)) (vertexLocalHeight l)= vertexLocalRadius l := by
  let a : VertexIndex D := fun i => v (some i)
  change sqrt (squaredDistance (vertexIdeal s a) (toCoordinates (vertexBlocks (vertexLocalPart l (v l)) 0 (0:Fin s→ℝ)))+(vertexLocalHeight l)^2)=_
  rw [vertex_projected_distance (s:=s) a,squaredDistance_eq]
  cases l with
  | none =>
    norm_num [vertexLocalHeight,vertexLocalRadius,vertexLocalPart,normSq,gridSigns_norm_sq,grid_dot_zero]
  | some i =>
    change sqrt (normSq (gridSigns a 1)+normSq (spike i (vertexLocalT D*cubeSign (a i)))-
      2*dot (gridSigns a 1) (spike i (vertexLocalT D*cubeSign (a i)))+0^2)= sqrt ((vertexLocalT D)^2-199)
    apply congrArg sqrt
    have hsign := cubeSign_sq (a i)
    have hdot : dot (gridSigns a 1) (spike i (vertexLocalT D*cubeSign (a i)))=100 := by
      rw [dot_spike_right]
      calc
        _ = (cubeSign (a i))^2*(vertexLocalT D/sqrt D) := by dsimp [gridSigns]; ring
        _ = _ := by rw [hsign,one_mul,(vertex_local_scale D).2.1]
    rw [hdot,normSq,normSq,gridSigns_norm_sq,spike_norm_sq,mul_pow,hsign]
    ring

theorem vertexSite_projected_square (τ : ℝ) (v : VertexIndex D × Fin m) (f : Euclidean D) :
    squaredDistance (vertexSite s τ v) (toCoordinates (vertexBlocks f 0 (0:Fin s→ℝ))) =
      squaredDistance (vertexIdeal s v.1) (toCoordinates (vertexBlocks f 0 (0:Fin s→ℝ)))+τ^2 := by
  rw [squaredDistance_eq,squaredDistance_eq,vertexSite_norm,vertexIdeal_norm]
  simp only [vertexSite,vertexIdeal,dot_toCoordinates,vertex_dot,grid_dot_zero,add_zero]
  ring

/-- Section 10.7's singleton of height one and D pairs yield the far-mass
bound for the fixed vertex circles. No query uses more than two centers. -/
theorem vertex_localization {k : ℕ} (hk : 2≤ k) (hm : 0< m) (τ η ε z : ℝ)
    (hτ : 0≤τ) (hτη : τ≤η/4) (hτε : τ^2≤ε) (hη : 0<η) (hη₁ : η≤1) (he : 0<ε) (he₁ : ε<1) (hz : 1≤ z)
    (Q : WeightedPointSet (VertexSpace D s)) (hs : Q.supportSize< s)
    (hcore : IsCapacitatedCoreset (WeightedPointSet.ofFinset (vertexInput D s m τ)) Q k z ε) :
    let S := vertexInput D s m τ
    (Q.restrict (farFromInput S η)).mass ≤ (200*(2^z+104))*ε*S.card*D/η^2 := by
  classical
  intro S
  let P := WeightedPointSet.ofFinset S
  let c := @vertexLocalCenter D s
  let p := @vertexLocalBary D s
  let w := @vertexLocalWeight D
  let ρ := @vertexLocalRadius D
  let height := @vertexLocalHeight D
  let g l y := (familyRadius c height l y)^z
  let δ y := finiteMin (fun a => euclideanDistance y (p a))
  obtain ⟨hw,hsum,hr,hbudget⟩ := vertex_local_weight D
  obtain ⟨e,hunit,horth,hP,hQ⟩ := vertex_reserve (m:=m) τ Q hs
  have hcompare l : |Q.sum (g l)-P.sum (g l)| ≤ ε*P.sum (g l) := by
    have hcard : Fintype.card (vertexChoice l)≤ k := by cases l <;> simp [vertexChoice] <;> omega
    exact familyRadius_comparison z ε (by linarith) he he₁ hcore hcard (c l) (height l) e hunit
      (fun j => horth _ (fun _ => rfl)) (by simpa only [P,WeightedPointSet.ofFinset_support] using hP) hQ
  have hcircle l y (hy : y∈P.support) :
      ∃ R : ℝ, 0≤ R ∧ R^2≤(ρ l)^2+τ^2 ∧ g l y ≤ R^z := by
    obtain ⟨⟨a,j⟩,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp ((WeightedPointSet.ofFinset_support S) ▸ hy)
    let v : ∀ l : Option (Fin D), vertexChoice l := fun l => match l with | none => () | some i => a i
    let y := vertexSite s τ (a,j)
    let R := liftedRadius y (c l (v l)) (height l)
    refine ⟨R,sqrt_nonneg _,?_,?_⟩
    · have hh := liftedRadius_sq (p v) (c l (v l)) (height l)
      rw [vertex_local_radius s v l] at hh
      dsimp only [R]
      rw [liftedRadius_sq]
      rw [show squaredDistance y (c l (v l)) = squaredDistance (p v) (c l (v l))+τ^2 from vertexSite_projected_square τ (a,j) _]
      linarith
    · apply Real.rpow_le_rpow (le_finiteMin _ _ fun _ => sqrt_nonneg _) (finiteMin_le _ (v l)) (by linarith)
  have hfar y (hy : y∈farFromInput S η) : 3*η/4 ≤ δ y := by
    apply le_finiteMin
    intro v
    let a (i : Fin D) := v (some i)
    let j : Fin m := ⟨0,hm⟩
    let x := vertexSite s τ (a,j)
    have hx : x∈S := (WeightedPointSet.mem_indexedSites _ _).mpr ⟨(a,j),rfl⟩
    have hh := euclideanDistance_triangle y (p v) x
    rw [euclideanDistance_comm (p v) x,show euclideanDistance x (p v)=τ from vertexSite_circle s τ hτ (a,j)] at hh
    linarith only [hy x hx,hh,hτη]
  have hg y : z/48*min (δ y^2) (δ y) ≤ queryPotential (fun l => w l*ρ l^(2-z)) g (fun l => ρ l^z) y := by
    exact localizationPotential_growth none c height w ρ p z hz hw (by norm_num [w,vertexLocalWeight]) hsum
      (fun l => zero_lt_one.trans_le (hr l)) (by change sqrt 2 ≤ 3; exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) rfl
      (vertex_local_bary s) (vertex_local_radius s) y
  have h := localization_mass_from_growth P Q (farFromInput S η) δ w ρ g z ε η τ hz he he₁.le hη hη₁
    hτε hcore.1 hsum hw hr hcompare hcircle (fun _ => le_finiteMin _ _ fun _ => sqrt_nonneg _)
    (fun y _ => hfar y) (fun y _ => hg y)
  rw [show P.mass=(S.card:ℝ) from WeightedPointSet.ofFinset_mass S] at h
  apply h.trans
  have hd : (1:ℝ)≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hcost : 2*(2^z-1)+∑ l, w l*ρ l^2 ≤ (2*(2:ℝ)^z+102)*D := by
    nlinarith only [hbudget,mul_le_mul_of_nonneg_left hd (show 0≤2*(2:ℝ)^z by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost
    (show 0≤ε*(S.card:ℝ) by positivity)) (sq_nonneg η)
  have hx : 0≤ε*S.card*(2^z+104)*(D:ℝ)*η^2 := by positivity
  have hz' := mul_le_mul_of_nonneg_right hz hx
  change _ ≤ 200*(2^z+104)*ε*S.card*D*(z/48*(3*η/4)^2)
  nlinarith only [hmul,hz',show 0≤ε*(S.card:ℝ)*(D:ℝ)*η^2 by positivity,
    show 0≤ε*(S.card:ℝ)*(D:ℝ)*η^2*(2:ℝ)^z by positivity]
end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real
variable {D m s : ℕ} [NeZero D]
def vertexAux (e : VertexSpace D s) (a : VertexIndex D) (R r₂ : ℝ) :=
  prescribedCenter e ((R/2) • vertexIdeal s a) (R^2-r₂+R)

theorem vertex_aux_square (e : VertexSpace D s) (a a' : VertexIndex D) (j : Fin m)
    (R τ : ℝ) (hR : 1≤ R) (hτ : τ^2≤1/4) (he : normSq e=1)
    (ha : dot (vertexIdeal s a) e=0) (hp : dot (vertexSite s τ (a',j)) e=0) :
    squaredDistance (vertexSite s τ (a',j)) (vertexAux e a R (1+τ^2)) =
      R^2+R*(1-dot (gridSigns a' 1) (gridSigns a 1)) := by
  have hnorm : normSq ((R/2) • vertexIdeal s a) ≤ R^2-(1+τ^2)+R := by
    rw [normSq_smul,vertexIdeal_norm]
    nlinarith only [hR,hτ,sq_nonneg (R-1)]
  rw [vertexAux,prescribedCenter_square _ _ _ _ he (by rw [dot_smul_left,ha,mul_zero]) hp hnorm,
    measurementSquare,vertexSite_norm,dot_smul_right,vertexSite,vertexIdeal,dot_toCoordinates,vertex_dot,
    grid_dot_zero,grid_dot_zero,add_zero,add_zero]
  ring

theorem vertex_input_origin (v : VertexIndex D × Fin m) (τ : ℝ) :
    euclideanDistance (vertexSite s τ v) 0= sqrt (1+τ^2) := by
  rw [euclideanDistance,squaredDistance_eq,vertexSite_norm,grid_dot_zero]
  simp [normSq,dot]

def vertexRead {d : ℕ} (b : Euclidean d) (z β L : ℝ) (y : Euclidean d) :=
  measuringU (euclideanDistance y 0 ^ z) (euclideanDistance y b ^ z) β L

theorem vertex_read_at (e : VertexSpace D s) (a a' : VertexIndex D) (j : Fin m)
    (R τ z ε : ℝ) (hR : 1≤ R) (hz : 1≤ z) (he : 0<ε) (he₁ : ε<1/4) (hτ : τ^2≤1/4)
    (hprec : ε*R*D ≤ 1/100) (hu : normSq e=1) (ha : dot (vertexIdeal s a) e=0)
    (hp : dot (vertexSite s τ (a',j)) e=0) (y : VertexSpace D s)
    (hy : euclideanDistance y (vertexSite s τ (a',j)) ≤ vertexEtaConstant z/D) :
    let r₂ := 1+τ^2
    let b := vertexAux e a R r₂
    let L := vertexSignal z R D
    let β := vertexPrice z R r₂ L
    vertexRead b z β L y=(if a'= a then L else 0) ∧
      (a'= a → euclideanDistance (vertexSite s τ (a',j)) b= R) ∧
      (a'≠a → ∀ l : ℝ, l≤ L → (1-ε)*euclideanDistance y 0^z < (1-ε)*euclideanDistance y b^z+β-l) := by
  intro r₂ b L β
  have hd : (1:ℝ)≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h := vertex_distance_read y (vertexSite s τ (a',j)) b D z ε R r₂ hd hz he he₁ hR
    (by dsimp [r₂]; positivity) (by dsimp [r₂]; linarith) hprec (vertex_input_origin _ _) hy
  have hs := vertex_aux_square e a a' j R τ hR hτ hu ha hp
  by_cases hh : a'= a
  · subst a'
    rw [gridSigns_norm_sq,one_pow,sub_self,mul_zero,add_zero] at hs
    have hdist : euclideanDistance (vertexSite s τ (a,j)) b= R := by
      rw [euclideanDistance,show squaredDistance (vertexSite s τ (a,j)) b= R^2 from hs,sqrt_sq (by linarith)]
    exact ⟨(h.1 hdist).trans (if_pos rfl).symm,fun _ => hdist,fun hn => False.elim (hn rfl)⟩
  · have hdot := vertex_ideal_dot a' a hh
    have hoff : R^2+2*R/D ≤ squaredDistance (vertexSite s τ (a',j)) b := by
      rw [show squaredDistance (vertexSite s τ (a',j)) b = _ from hs]
      have hh' := mul_le_mul_of_nonneg_left hdot (by linarith : 0≤ R)
      simp only [div_eq_mul_inv] at hh' ⊢
      linarith only [hh']
    have inactive := h.2 hoff
    exact ⟨inactive.1.trans (if_neg hh).symm,fun heq => False.elim (hh heq),fun _ => inactive.2⟩

/-- The two prices in the bounded vertex test. Only the matched input
group can pay the large unpriced auxiliary cost, including after discounting. -/
theorem vertex_test_comparison {k : ℕ} (hk : 2≤ k) (a : VertexIndex D) (τ R z ε : ℝ)
    (hR : 1≤ R) (hz : 1≤ z) (he : 0<ε) (he₁ : ε<1/4) (hτ : 0<τ) (hτ₁ : τ^2≤1/4)
    (hprec : ε*R*D ≤ 1/100) (hA : R^z=(2:ℝ)^D)
    (Q : WeightedPointSet (VertexSpace D s))
    (hc : IsCapacitatedCoreset (WeightedPointSet.ofFinset (vertexInput D s m τ)) Q k z ε)
    (e : VertexSpace D s) (hu : normSq e=1) (ha : dot (vertexIdeal s a) e=0)
    (hp : ∀ x∈vertexInput D s m τ, dot x e=0) :
    let r₂ := 1+τ^2
    let L := vertexSignal z R D
    let β := vertexPrice z R r₂ L
    let b := vertexAux e a R r₂
    let P := WeightedPointSet.ofFinset (vertexInput D s m τ)
    |Q.sum (vertexRead b z β L)-(m:ℝ)*L| ≤ 2*ε*P.mass*(r₂^(z/2)+1) := by
  classical
  intro r₂ L β b P
  let p := @vertexSite D m s τ
  let lab := Function.extend p Prod.fst (fun _ => a)
  have hj (v : VertexIndex D × Fin m) : lab (p v)= v.1 := (vertexSite_injective τ hτ).extend_apply _ _ v
  have hp' v : dot (p v) e=0 := hp _ ((WeightedPointSet.mem_indexedSites _ _).mpr ⟨v,rfl⟩)
  have hd : (1:ℝ)≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hnum := vertex_margins hd hz (by linarith : 1≤ R) he.le hprec
  have hL : 0< L := hnum.2.2.2.2.1
  have hread (v : VertexIndex D × Fin m) := vertex_read_at e a v.1 v.2 R τ z ε hR hz he he₁ hτ₁ hprec hu ha
    (hp' v) (p v) (by rw [show vertexSite s τ (v.1,v.2)= p v from rfl,euclideanDistance_self]; exact hnum.1.le)
  let cost (y : VertexSpace D s) (i : Bool) := if i then euclideanDistance y b^z else euclideanDistance y 0^z
  let C (i : Bool) := if i then b else 0
  let price (l : ℝ) (i : Bool) := if i then β-l else 0
  let f (l : ℝ) (y : VertexSpace D s) := measuringReference (euclideanDistance y 0^z) (euclideanDistance y b^z) β l
  let budget (y : VertexSpace D s) := r₂^(z/2)+(if lab y= a then R^z else 0)
  have hbase v : euclideanDistance (p v) 0^z = r₂^(z/2) := by
    rw [show euclideanDistance (p v) 0= sqrt r₂ from vertex_input_origin _ _,sqrt_eq_rpow,
      ← Real.rpow_mul (by dsimp [r₂]; positivity),show 1/2*z= z/2 by ring]
  have hmin l y : finiteMin (fun i => cost y i+price l i)= f l y := by
    rw [measureMinBool]
    simp [cost,price,f,measuringReference,min_comm,sub_eq_add_neg,add_assoc]
  have hbudget l (hl : l≤ L) : |Q.sum (f l)-P.sum (f l)| ≤ ε*P.sum budget := by
    have h := measured_family_comparison he (by linarith) hc (by simpa using hk : Fintype.card Bool≤ k)
      C (price l) cost budget (fun y _ i => by cases i <;> rfl) (by
        intro y hy i hchoose
        obtain ⟨v,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp ((WeightedPointSet.ofFinset_support _) ▸ hy)
        rw [show budget (p v)= r₂^(z/2)+(if v.1= a then R^z else 0) by simp only [budget,hj]]
        cases i with
        | false =>
          change euclideanDistance (p v) 0^z ≤ _
          rw [hbase]
          split_ifs <;> linarith [Real.rpow_nonneg (by linarith : 0≤ R) z]
        | true =>
          change euclideanDistance (p v) b^z ≤ _
          by_cases hv : v.1= a
          · rw [if_pos hv,(hread v).2.1 hv]
            have hpos : 0≤ r₂^(z/2) := by dsimp [r₂]; positivity
            linarith
          · have hh := (hread v).2.2 hv l hl
            have hchosen := hchoose.trans_le (finiteMin_le _ false)
            change (1-ε)*euclideanDistance (p v) b^z+(β-l) ≤ (1-ε)*euclideanDistance (p v) 0^z+0 at hchosen
            exact False.elim (by linarith))
    simpa only [hmin] using h
  have hm (x : ℝ) : (∑ v : VertexIndex D × Fin m, if v.1= a then x else 0)=(m:ℝ)*x := by
    rw [Fintype.sum_prod_type]
    have h (b : VertexIndex D) : (∑ _j : Fin m, if b= a then x else 0) = if b= a then (m:ℝ)*x else 0 := by
      by_cases hb : b= a <;> simp [hb]
    simp_rw [h]
    simp
  have hn : P.mass=(2:ℝ)^D*m := (WeightedPointSet.ofFinset_mass _).trans (by exact_mod_cast vertex_input_card (D:=D) (s:=s) (m:=m) τ hτ)
  have hb : P.sum budget= P.mass*(r₂^(z/2)+1) := by
    change (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)).sum budget=_
    rw [WeightedPointSet.ofIndexed_sum p (vertexSite_injective τ hτ)]
    simp only [budget,hj,sum_add_distrib,hm,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hn,hA]; ring
  have hval : P.sum (vertexRead b z β L)=(m:ℝ)*L := by
    change (WeightedPointSet.ofFinset (WeightedPointSet.indexedSites p)).sum (vertexRead b z β L)=_
    rw [WeightedPointSet.ofIndexed_sum p (vertexSite_injective τ hτ)]
    exact (sum_congr rfl (fun v _ => (hread v).1)).trans (hm L)
  have hh := paired_absolute_budget P Q (f 0) (f L) _ _ (hbudget 0 hL.le) (hbudget L le_rfl)
  change |Q.sum (vertexRead b z β L)-P.sum (vertexRead b z β L)| ≤ _ at hh
  rw [hval,hb] at hh
  linarith only [hh]
end CapacitatedCoresets
namespace CapacitatedCoresets
open Real Finset
/-- Each empty vertex spends its full signal, less the per-test error, on far
mass. Summing the reference tests bounds this expenditure across all vertices. -/
theorem vertex_count_tests {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] {d : ℕ}
    (G : GroupGeometry d A Unit Unit) (Q : WeightedPointSet (Euclidean d))
    (U : A → Euclidean d → ℝ) (m L E : ℝ) (hm : 0< m) (hL : 0< L)
    (hU : ∀ a y, 0≤ U a y)
    (hread : ∀ a a' i j x, x∈(G.nearMeasure Q a' i j).support → U a x= if a'= a then L else 0)
    (htest : ∀ a, |Q.sum (U a)-m*L|≤ E)
    (hmass : Q.mass=(Fintype.card A:ℝ)*m)
    (hsmall : L*(G.farMeasure Q).mass+2*(Fintype.card A:ℝ)*E ≤ L*Q.mass/2) :
    (Fintype.card A:ℝ)/2 ≤ Q.supportSize := by
  classical
  let V a := (G.farMeasure Q).sum (U a)
  let c a := (G.nearMeasure Q a () ()).supportSize
  have hV a : 0≤ V a := WeightedPointSet.sum_nonneg _ (fun y _ => hU a y)
  have ht a := htest a
  have hdecomp a : Q.sum (U a)= V a+L*G.nearMass Q a := G.single_copy_test Q a L (U a) (hread a)
  have hE : 0≤ E := (abs_nonneg _).trans (htest (Classical.arbitrary A))
  have hA : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hmean : Q.mass*L/Fintype.card A= m*L := by rw [hmass]; field_simp
  have hsum := far_contributions_total (G.nearMass Q) V Q.mass (G.farMeasure Q).mass L E
    (G.mass_partition Q) (fun a => by rw [hmean]; linarith only [(abs_le.mp (htest a)).2,hdecomp a])
  have hcharge a : m*L ≤ (c a:ℝ)*(m*L)+V a+E := by
    by_cases hc : c a=0
    · have hs : (G.nearMeasure Q a () ()).support=∅ := Finset.card_eq_zero.mp hc
      have hν : G.nearMass Q a=0 := by simp [GroupGeometry.nearMass,WeightedPointSet.mass_eq_sum,hs]
      rw [hc,Nat.cast_zero,zero_mul,zero_add]
      linarith only [(abs_le.mp (htest a)).1,hdecomp a,hν,show L*G.nearMass Q a=0 by rw [hν,mul_zero]]
    · have hc' : (1:ℝ)≤ c a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
      linarith only [mul_le_mul_of_nonneg_right hc' (mul_pos hm hL).le,hV a,hE]
  have hh := sum_le_sum (fun a (_ : a∈(univ : Finset A)) => hcharge a)
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← sum_mul] at hh
  have hcard : ∑ a, (c a:ℝ) ≤ Q.supportSize := by
    simpa [c,Fintype.sum_prod_type] using (G.allocation Q).total_count_le
  rw [hmass] at hsmall
  apply le_of_mul_le_mul_right (a:=m*L) _ (mul_pos hm hL)
  nlinarith only [hh,hsum,hsmall,mul_le_mul_of_nonneg_right hcard (mul_pos hm hL).le]
end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset

theorem CapacitatedHardInstance.mono {k : ℕ} {z ε b B : ℝ}
    (h : CapacitatedHardInstance k z ε B) (hb : b≤ B) : CapacitatedHardInstance k z ε b := by
  obtain ⟨d,P,hP,hQ⟩ := h
  exact ⟨d,P,hP,fun Q hc => hb.trans (hQ Q hc)⟩

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real

def section10CircleRadius (η ε : ℝ) := min (η/8) (Real.sqrt ε/2)

end CapacitatedCoresets
end
end

section

noncomputable section
namespace CapacitatedCoresets
open Real

theorem grid_log_exp {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (he : 0<ε) : 1/ε ≤ exp (logScale k ε) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)/ε := by positivity
  calc
    _ ≤ (k:ℝ)/ε := div_le_div_of_nonneg_right hk' he.le
    _ = exp (log ((k:ℝ)/ε)) := (exp_log hp).symm
    _ ≤ _ := exp_le_exp.mpr (by dsimp [logScale]; linarith)

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
namespace CapacitatedCoresets
open Real

end CapacitatedCoresets
end
end

section

noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Real Finset

/-- Scaling the two contributions paid by an empty vertex. -/
theorem vertex_small_budget {d R A z ε n η₀ L far b κ : ℝ} (hd : 1≤ d) (hR : 1≤ R) (hz : 1≤ z)
    (he : 0≤ε) (hn : 0≤ n) (hη : 0<η₀) (hL : 0< L) (hA : R^z= A)
    (hsignal : L= R^(z-1)/(100*d)) (hb : 0≤ b) (hb₁ : b≤2^(z/2)+1)
    (hfar : far≤(200*(2^z+104))*ε*n*d/(η₀/d)^2)
    (hprec : ε*R*d^4≤κ)
    (hκ : κ*(200*(2^z+104)/η₀^2+400*(2^(z/2)+1))≤1/2) :
    L*far+2*A*(2*ε*n*b) ≤ L*n/2 := by
  let F := 200*(2^z+104)/η₀^2
  let B : ℝ := 2^(z/2)+1
  have hd₀ : 0< d := by linarith
  have hR₀ : 0< R := by linarith
  have hF : 0≤ F := by dsimp [F]; positivity
  have hB : 0≤ B := by dsimp [B]; positivity
  have hd₃ : d^3≤ d^4 := pow_le_pow_right₀ hd (by decide)
  have hd₄ : d≤ d^4 := by simpa using pow_le_pow_right₀ hd (show 1≤4 by decide)
  have hp₁ : ε*d^3≤κ := calc
    ε*d^3 ≤ ε*d^4 := by gcongr
    _ ≤ ε*R*d^4 := by gcongr; exact le_mul_of_one_le_right he hR
    _ ≤ κ := hprec
  have hp₂ : ε*R*d≤κ := (mul_le_mul_of_nonneg_left hd₄ (mul_nonneg he hR₀.le)).trans hprec
  have hf : far≤ F*(ε*d^3)*n := hfar.trans_eq (by dsimp [F]; field_simp <;> ring)
  have hratio : A= L*(100*d)*R := by
    rw [← hA,hsignal,div_mul_cancel₀ _ (by positivity),Real.rpow_sub_one hR₀.ne']
    field_simp
  have ht : 2*A*(2*ε*n*b)≤ L*n*(400*B*κ) := calc
    2*A*(2*ε*n*b)= L*n*(400*b*(ε*R*d)) := by rw [hratio]; ring
    _ ≤ _ := by gcongr
  have hf' : L*far≤ L*n*(F*κ) := calc
    L*far ≤ L*(F*(ε*d^3)*n) := by gcongr
    _ ≤ L*(F*κ*n) := by gcongr
    _ = _ := by ring
  have htotal : F*κ+400*B*κ≤1/2 := by dsimp [F,B]; linarith only [hκ]
  linarith only [ht,hf',mul_le_mul_of_nonneg_left htotal (mul_nonneg hL.le hn)]

/-- A fixed admissible dimension yields at least half of the cube vertices as
representatives. The extra coordinate space is fixed before Q is chosen. -/
theorem vertex_at_dimension (z k D : ℕ) (hz : 1≤ z) (hk : 2≤ k) (hD : 1≤ D)
    (ε κ : ℝ) (he : 0<ε) (he₁ : ε<1/4) (hκ₁ : κ≤1/100)
    (hprec : ε*((2:ℝ)^D)^(1/(z:ℝ))*(D:ℝ)^4≤κ)
    (hκ : κ*(200*(2^(z:ℝ)+104)/(vertexEtaConstant z)^2+400*(2^((z:ℝ)/2)+1))≤1/2) :
    CapacitatedHardInstance k z ε ((2:ℝ)^D/2) := by
  classical
  letI : NeZero D := ⟨by omega⟩
  let A := (2:ℝ)^D
  let R := A^(1/(z:ℝ))
  have hz' : (1:ℝ)≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ)< z := by linarith
  have hd : (1:ℝ)≤ D := by exact_mod_cast (show 1≤ D by omega)
  have hA : 1≤ A := one_le_pow₀ (by norm_num)
  have hAcard : (Fintype.card (VertexIndex D):ℝ)= A := by simp [VertexIndex,A]
  have hR : 1≤ R := Real.one_le_rpow hA (by positivity)
  have hp : R^(z:ℝ)= A := by dsimp [R]; rw [← Real.rpow_mul (by linarith : 0≤ A),one_div_mul_cancel hz₀.ne',Real.rpow_one]
  have hprec₁ : ε*R*D ≤ 1/100 := (mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_right₀ hd (show 1≤4 by decide) : (D:ℝ)≤(D:ℝ)^4) (by positivity : 0≤ε*R)).trans (hprec.trans hκ₁)
  let η := vertexEtaConstant z/D
  let τ := section10CircleRadius η ε
  let r₂ := 1+τ^2
  let L := vertexSignal z R D
  let β := vertexPrice z R r₂ L
  have hnum := vertex_margins hd hz' (by linarith : 1≤ R) he.le hprec₁
  have hη : 0<η := hnum.1
  have hL : 0< L := hnum.2.2.2.2.1
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  have hτη : τ≤η/4 := (min_le_left _ _).trans (by linarith)
  have hτε : τ^2≤ε := by
    have h := pow_le_pow_left₀ hτ.le (min_le_right (η/8) (sqrt ε/2)) 2
    nlinarith only [h,sq_sqrt he.le,he]
  have hτ₁ : τ^2≤1/4 := hτε.trans he₁.le
  let m := ⌈(k:ℝ)/ε⌉₊
  have hm₁ : (k:ℝ)/ε ≤ m := Nat.le_ceil _
  have hm : 0< m := Nat.ceil_pos.mpr (by positivity)
  let s := 2^D*m+1
  let S := vertexInput D s m τ
  let G := vertexGeometry (D:=D) s m τ η hη hnum.2.2.2.1
  have hmass : (S.card:ℝ)= A*m := by dsimp only [A,S]; exact_mod_cast vertex_input_card (D:=D) (s:=s) (m:=m) τ hτ
  refine ⟨_,S,hm₁.trans (hmass ▸ le_mul_of_one_le_left (Nat.cast_nonneg _) hA),?_⟩
  intro Q hc
  by_cases hsize : Q.supportSize< s
  · obtain ⟨e,hu,hi,hin,_⟩ := vertex_reserve (D:=D) (m:=m) τ Q hsize
    have ha a : dot (vertexIdeal s a) e=0 := hi _ (fun _ => rfl)
    let b (a : VertexIndex D) := vertexAux e a R r₂
    let U a := vertexRead (b a) z β L
    let B := r₂^((z:ℝ)/2)+1
    have hB : 0≤ B := by dsimp [B,r₂]; positivity
    have hB₁ : B≤2^((z:ℝ)/2)+1 := add_le_add (Real.rpow_le_rpow (by dsimp only [r₂]; positivity : 0≤ r₂)
      (by dsimp only [r₂]; linarith : r₂≤2) (by positivity : 0≤(z:ℝ)/2)) (le_refl 1)
    have hU a y : 0≤ U a y := (measuringU_bounds _ _ _ _ hL.le).1
    have hnear a a' i j x (hx : x∈(G.nearMeasure Q a' i j).support) :
        U a x= if a'= a then L else 0 := by
      obtain ⟨p,hp',hx'⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨l,rfl⟩ := (WeightedPointSet.mem_indexedSites _ _).mp hp'
      exact (vertex_read_at e a a' l R τ z ε hR hz' he he₁ hτ₁ hprec₁ hu (ha a)
        (hin _ (G.subset_input _ _ _ hp')) x hx').1
    have ht a := vertex_test_comparison hk a τ R z ε hR hz' he he₁ hτ hτ₁ hprec₁ hp Q hc e hu (ha a) hin
    have hn : Q.mass=(S.card:ℝ) := hc.1.trans (WeightedPointSet.ofFinset_mass _)
    have hfar := vertex_localization hk hm τ η ε z hτ.le hτη hτε hη hnum.2.1 he (by linarith) hz' Q hsize hc
    have hη₀ : 0< vertexEtaConstant z := by dsimp [vertexEtaConstant]; positivity
    have hsmall := vertex_small_budget hd (by linarith : 1≤ R) hz' he.le (Nat.cast_nonneg S.card) hη₀ hL hp
      (show L= R^((z:ℝ)-1)/(100*(D:ℝ)) from rfl) hB hB₁ hfar hprec hκ
    change A/2 ≤ _
    rw [← hAcard]
    apply vertex_count_tests G Q U m L (2*ε*S.card*B) (by exact_mod_cast hm) hL hU hnear
    · intro a
      simpa only [WeightedPointSet.ofFinset_mass] using ht a
    · rw [hn,hmass,hAcard]
    · rw [hAcard,hn]
      exact hsmall
  · have hh : 2^D*m ≤ Q.supportSize := by dsimp [s] at hsize; omega
    have hh' : A*m ≤ (Q.supportSize:ℝ) := by dsimp only [A]; exact_mod_cast hh
    have hm' : (1:ℝ)≤ m := by exact_mod_cast hm
    linarith only [le_mul_of_one_le_right (show 0≤ A by positivity) hm',hh',hA]

/-- Uniform in k, the two-center vertex construction of Section 10.7 gives
the required small-k rate with a fixed logarithmic exponent. -/
theorem vertex_small_instance (z : ℕ) (hz : 1≤ z) :
    ∃ c : ℝ, 0< c ∧ ∀ k : ℕ, 2≤ k → ∀ ε : ℝ, 0<ε → ε<1/4 →
      CapacitatedHardInstance k z ε (c*ε^(-(z:ℝ))/logScale k ε^(4*z)) := by
  let F := 200*(2^(z:ℝ)+104)/(vertexEtaConstant z)^2+400*(2^((z:ℝ)/2)+1)
  let κ := min (1/100:ℝ) (1/(2*F))
  let B := (2:ℝ)^(1/(z:ℝ))
  let K := κ^z/(2*((z:ℝ)/log 2+1)^(4*z))
  have hz' : (1:ℝ)≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ)< z := by linarith
  have hF : 0< F := by dsimp [F,vertexEtaConstant]; positivity
  have hκ : 0<κ := lt_min (by norm_num) (by positivity)
  have hκ₁ : κ≤1/100 := min_le_left _ _
  have hκF : κ*F≤1/2 := by
    have h := (le_div_iff₀ (show 0<2*F by positivity)).mp (min_le_right (1/100:ℝ) (1/(2*F)))
    linarith only [h]
  have hB : 0< B := by dsimp [B]; positivity
  have hK : 0< K := by dsimp [K]; positivity [log_pos (by norm_num : (1:ℝ)<2)]
  let c := min (K/2) ((κ/B)^z)
  have hc : 0< c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,?_⟩
  intro k hk ε he he₁
  let Λ := logScale k ε
  have hΛ : 1≤Λ := logScale_ge_one k (by omega) ε he (by linarith)
  have hden : 1≤Λ^(4*z) := one_le_pow₀ hΛ
  by_cases hfirst : ε*B≤κ
  · obtain ⟨D,hD,hprec,_,_,hA⟩ := vertex_dimension z 1 hz (by decide) ε κ Λ he hκ (by linarith) hΛ
      (grid_log_exp (by omega) he) (by simpa [B] using hfirst)
    apply (vertex_at_dimension z k D hz hk hD ε κ he he₁ hκ₁ hprec hκF).mono
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left (K/2) ((κ/B)^z))
      (Real.rpow_nonneg he.le (-(z:ℝ)))) (by positivity : 0≤Λ^(4*z))
    change K*ε^(-(z:ℝ))/Λ^(4*z) ≤ (2:ℝ)^D at hA
    change c*ε^(-(z:ℝ))/Λ^(4*z) ≤ (2:ℝ)^D/2
    change c*ε^(-(z:ℝ))/Λ^(4*z) ≤ K/2*ε^(-(z:ℝ))/Λ^(4*z) at h
    calc
      _ ≤ K/2*ε^(-(z:ℝ))/Λ^(4*z) := h
      _ = (K*ε^(-(z:ℝ))/Λ^(4*z))/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hA (by norm_num)
  · apply (elementary_capacitated_instance k z (by omega) hz ε he (by linarith)).mono
    have hb : κ/B ≤ ε := (div_le_iff₀ hB).2 (le_of_not_ge hfirst)
    have hcp : c≤ε^z := (min_le_right _ _).trans (pow_le_pow_left₀ (div_pos hκ hB).le hb _)
    have hbase : c*ε^(-(z:ℝ))≤1 := by
      rw [Real.rpow_neg he.le,Real.rpow_natCast,← div_eq_mul_inv]
      exact (div_le_one₀ (pow_pos he _)).2 hcp
    exact (div_le_self (mul_nonneg hc.le (Real.rpow_nonneg he.le _)) hden).trans (hbase.trans (by exact_mod_cast (show 1≤ k by omega)))

end CapacitatedCoresets
end
end

noncomputable section
open PriceCapacities.LowerBound
open scoped BigOperators NNReal
namespace CoresetTransfer

private theorem zeroColumn {X : Type} (P : WeightedSet X) {n : ℕ} {h : Fin n → ℝ}
    {a : X → Fin (n + 1) → ℝ} (ha : IsLoadAssignment P (Fin.cons 0 h) a)
    {x : X} (hx : x ∈ P.support) : a x 0 = 0 := by
  have H := ha.2.2 0
  have B := Finset.single_le_sum (f := fun y => a y 0) (fun y _ => ha.1 y 0) hx
  exact le_antisymm (B.trans_eq H) (ha.1 x 0)

private theorem zeroLoadCost {X : Type} [PseudoMetricSpace X] {m : ℕ} (P : WeightedSet X)
    (z : ℝ) (p : X) (C : Fin m → X) (h : Fin m → ℝ) :
    capCost z P (Fin.cons p C) (Fin.cons 0 h) = capCost z P C h := by
  classical
  unfold capCost
  congr 1
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun x i => a x i.succ, ⟨fun x i => ha.1 x i.succ, ?_, fun i => ha.2.2 i.succ⟩, ?_⟩
    · intro x hx
      simpa only [Fin.sum_univ_succ, zeroColumn P ha hx, zero_add] using ha.2.1 x hx
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Fin.sum_univ_succ, zeroColumn P ha hx, zero_mul, zero_add, Fin.cons_succ]
  · rintro ⟨a,ha,rfl⟩
    refine ⟨fun x => Fin.cons 0 (a x), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x i
      exact Fin.cases (by simp) (ha.1 x) i
    · intro x hx
      simpa [Fin.sum_univ_succ] using ha.2.1 x hx
    · intro i
      exact Fin.cases (by simp) (ha.2.2) i
    · apply Finset.sum_congr rfl
      intro x hx
      simp [Fin.sum_univ_succ]

private theorem fewerCenters {X : Type} [PseudoMetricSpace X] {P Q : WeightedSet X} {z ε : ℝ}
    {k m : ℕ} (hm : m ≤ k) (hc : IsCapacitatedCoreset k z ε P Q) :
    IsCapacitatedCoreset m z ε P Q := by
  induction hm with
  | refl => exact hc
  | @step k h ih =>
    apply ih
    refine ⟨hc.1, ?_⟩
    intro C h hh
    by_cases hpos : 0 < k
    · let a := C ⟨0,hpos⟩
      have hh' : IsFeasibleLoad (totalWeight P) (Fin.cons 0 h) :=
        ⟨fun i => Fin.cases (by simp) hh.1 i, by simpa [Fin.sum_univ_succ] using hh.2⟩
      simpa only [zeroLoadCost] using hc.2 (Fin.cons a C) (Fin.cons 0 h) hh'
    · have hk : k = 0 := by omega
      subst k
      have hv (W : WeightedSet X) : capCost z W C h = 0 := by
        unfold capCost
        have hsub : {c : ℝ | ∃ a, IsLoadAssignment W h a ∧ c = assignmentCost z W C a} ⊆ {0} := by
          rintro c ⟨a,_,rfl⟩
          simp [assignmentCost]
        rcases Set.subset_singleton_iff_eq.mp hsub with H|H <;> rw [H] <;> simp
      simp [hv]

open CapacitatedCoresets (Euclidean WeightedPointSet l2Equiv)

-- Real weights on coordinate functions corresponding to a platform weighted set.
private def weights {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) :
    WeightedPointSet (Euclidean d) := by
  classical
  let e := l2Equiv d
  refine ⟨Finsupp.onFinset (S.support.map e.symm.toEmbedding) (fun x => (S (e x) : ℝ)) ?_, fun _ => NNReal.coe_nonneg _⟩
  intro x hx
  simpa [Finset.mem_map_equiv, Finsupp.mem_support_iff] using hx

private theorem weightAt {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) (x : Euclidean d) :
    (weights S).weight x = (S (l2Equiv d x) : ℝ) := rfl

private theorem carrier {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) :
    (weights S).support = S.support.map (l2Equiv d).symm.toEmbedding := by
  classical
  ext x
  simp [WeightedPointSet.support, Finsupp.mem_support_iff, weightAt]

private theorem sumCarrier {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) (f : Euclidean d → ℝ) :
    ∑ x : (weights S).support, f x = ∑ y ∈ S.support, f ((l2Equiv d).symm y) := by
  rw [Finset.sum_coe_sort,carrier,Finset.sum_map]
  rfl

private theorem mass {d : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) :
    (weights S).mass = totalWeight S := by
  simp [WeightedPointSet.mass_eq_sum, carrier, weightAt, totalWeight, wsum]

private theorem mappedInput {d : ℕ} (P : Finset (Euclidean d)) :
    weights (unweighted (P.map (l2Equiv d).toEmbedding)) = WeightedPointSet.ofFinset P := by
  classical
  have extW {X : Type} (A B : WeightedPointSet X) (h : A.weight = B.weight) : A = B := by
    cases A; cases B; congr
  apply extW
  ext x
  by_cases hx : x ∈ P <;> simp [hx, weightAt, WeightedPointSet.ofFinset_weight, unweighted, Finsupp.finset_sum_apply,
    Finsupp.single_apply]

private theorem sameCost {d m : ℕ} (S : WeightedSet (EuclideanSpace ℝ (Fin d))) (z : ℝ)
    (C : Fin m → Euclidean d) (h : Fin m → ℝ) :
    CapacitatedCoresets.capacitatedCost (weights S) z C h =
      capCost z S (fun i => l2Equiv d (C i)) h := by
  classical
  let e := l2Equiv d
  have hmem (y : EuclideanSpace ℝ (Fin d)) :
      e.symm y ∈ (weights S).support ↔ y ∈ S.support := by simp [carrier,e]
  have hsum (f : (weights S).support → ℝ) :
      ∑ x, f x = ∑ y ∈ S.support, if hy : y ∈ S.support then f ⟨e.symm y,(hmem y).mpr hy⟩ else 0 := by
    let F (x : Euclidean d) := if hx : x ∈ (weights S).support then f ⟨x,hx⟩ else 0
    calc
      _ = ∑ x : (weights S).support, F x := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [F, dif_pos x.property]
      _ = _ := by
        rw [sumCarrier]
        apply Finset.sum_congr rfl
        intro y hy
        have hx : (l2Equiv d).symm y ∈ (weights S).support := (hmem y).mpr hy
        simp only [F, dif_pos hy, dif_pos hx]
        rfl
  unfold CapacitatedCoresets.capacitatedCost CapacitatedCoresets.transportCost capCost
  congr 1
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    let b (y : EuclideanSpace ℝ (Fin d)) (i : Fin m) :=
      if hy : y ∈ S.support then a.entry ⟨e.symm y,(hmem y).mpr hy⟩ i else 0
    refine ⟨b, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro y i
      dsimp [b]; split <;> first | apply a.nonneg | exact le_rfl
    · intro y hy
      simpa only [b,dif_pos hy,weightAt,e,Equiv.apply_symm_apply] using a.row_sum ⟨e.symm y,(hmem y).mpr hy⟩
    · intro i
      exact (hsum (fun x => a.entry x i)).symm.trans (a.col_sum i)
    · unfold CapacitatedCoresets.Assignment.cost assignmentCost
      dsimp only
      rw [hsum (fun x => ∑ i, a.entry x i * CapacitatedCoresets.euclideanCost z C x i)]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [b,dif_pos hy,CapacitatedCoresets.euclideanCost,CapacitatedCoresets.euclideanDistance_eq_dist,e,Equiv.apply_symm_apply]
  · rintro ⟨b,hb,rfl⟩
    let a : CapacitatedCoresets.Assignment (weights S) h := {
      entry := fun x => b (e x)
      nonneg := fun x i => hb.1 _ _
      row_sum := fun x => hb.2.1 _ ((hmem (e x)).mp (by simpa using x.property))
      col_sum := fun i => by
        rw [sumCarrier S (fun x => b (e x) i)]; simpa only [e,Equiv.apply_symm_apply] using hb.2.2 i }
    refine ⟨a, ?_⟩
    unfold CapacitatedCoresets.Assignment.cost assignmentCost
    dsimp only [a]
    rw [sumCarrier S (fun x => ∑ i, b (e x) i * CapacitatedCoresets.euclideanCost z C x i)]
    simp [CapacitatedCoresets.euclideanCost,CapacitatedCoresets.euclideanDistance_eq_dist,e]

theorem hardInstance {k : ℕ} {z ε B : ℝ} (H : CapacitatedCoresets.CapacitatedHardInstance k z ε B) :
    ∃ (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))),
      (k : ℝ)/ε ≤ P.card ∧ ∀ Q : WeightedSet (EuclideanSpace ℝ (Fin d)),
        IsCapacitatedCoreset k z ε (unweighted P) Q → B ≤ (size Q : ℝ) := by
  classical
  obtain ⟨d,P,hsize,hard⟩ := H
  refine ⟨d,P.map (l2Equiv d).toEmbedding,by simpa using hsize,?_⟩
  intro Q hc
  have Hcore : CapacitatedCoresets.IsCapacitatedCoreset (WeightedPointSet.ofFinset P) (weights Q) k z ε := by
    rw [← mappedInput]
    refine ⟨by simpa only [mass] using hc.1, ?_⟩
    intro m hm hmk C h hh
    have hsmall := fewerCenters hmk hc
    simpa only [sameCost] using hsmall.2 (fun i => l2Equiv d (C i)) h (by simpa only [mass] using (show IsFeasibleLoad _ h from hh))
  simpa [WeightedPointSet.supportSize,carrier,size] using hard _ Hcore
end CoresetTransfer

end
end SmallKVertexProof

open SmallKVertexProof
open PriceCapacities.LowerBound

theorem solution (z : ℕ) (hz : 2 < z) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ,
      ∀ k : ℕ, (k = 2 ∨ k = 3) → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
        ∃ (dim : ℕ) (P : Finset (EuclideanSpace ℝ (Fin dim))),
          (k : ℝ) / ε ≤ (P.card : ℝ) ∧
          ∀ Q : WeightedSet (EuclideanSpace ℝ (Fin dim)),
            IsCapacitatedCoreset k (z : ℝ) ε (unweighted P) Q →
              c * (ε ^ z)⁻¹ / Real.log (Real.exp 1 * k / ε) ^ L ≤ (size Q : ℝ) := by
  obtain ⟨c,hc,H⟩ := CapacitatedCoresets.vertex_small_instance z (by omega)
  refine ⟨c,hc,4*z,?_⟩
  intro k hk ε he he'
  have H' := H k (by omega) ε he he'
  simpa only [CapacitatedCoresets.logScale_eq_paper k (by omega) ε he, Real.rpow_neg he.le,
    Real.rpow_natCast] using CoresetTransfer.hardInstance H'
