-- Prove2me | solution 1 for ExactKMeans.ProductReduction.key_gen_estimate
-- status  : ACCEPTED   (prove)
-- author  : @milia
-- created : 2026-11-29T10:36:16.146882+00:00
-- url     : https://prove2.me/submissions/3eccf057-8a7c-4c55-b876-0ed855cada33

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement
import Theorems.hex_82.hex_56.Thm_ExactKMeans_ProductReduction_alpha_spec
import Theorems.hex_9f.hex_eb.Thm_ExactKMeans_ProductReduction_coordinate_frame_orthonormal
import Theorems.hex_8b.hex_e8.Thm_ExactKMeans_ProductReduction_local_frame_orthonormal
import Theorems.hex_08.hex_e4.Thm_ExactKMeans_ProductReduction_key_core_estimate

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Coordinates of a point in the standard frame -/
section coords
variable (x : E p.d)

noncomputable def ξ (j : Fin p.b) : ℝ := inner ℝ x (e p j)
noncomputable def η (j : Fin p.b) : ℝ := inner ℝ x (ep p j)
noncomputable def ζ : ℝ := inner ℝ x (axis p)
noncomputable def Xc : ℝ := inner ℝ x (ebar p)
noncomputable def Yc : ℝ := inner ℝ x (epbar p)
noncomputable def ξt (j : Fin p.b) : ℝ := ξ p x j - Xc p x / Real.sqrt p.b
noncomputable def ηt (j : Fin p.b) : ℝ := η p x j - Yc p x / Real.sqrt p.b

lemma sqrtb_pos : 0 < Real.sqrt p.b := Real.sqrt_pos.mpr (by exact_mod_cast p.b_pos)

lemma Xc_eq : Xc p x = (∑ j, ξ p x j) / Real.sqrt p.b := by
  unfold Xc ξ ebar
  rw [inner_smul_right, inner_sum]; ring

lemma Yc_eq : Yc p x = (∑ j, η p x j) / Real.sqrt p.b := by
  unfold Yc η epbar
  rw [inner_smul_right, inner_sum]; ring

lemma sum_ξt : ∑ j, ξt p x j = 0 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  unfold ξt
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Xc_eq]
  field_simp
  rw [hb]; ring

lemma sum_ηt : ∑ j, ηt p x j = 0 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  unfold ηt
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Yc_eq]
  field_simp
  rw [hb]; ring

end coords

/-! ### Inner products of the standard frame -/

lemma inner_unit (j k : ℕ) (hj : j < p.d) (hk : k < p.d) :
    inner ℝ (unit p.d j) (unit p.d k) = if j = k then 1 else 0 := by
  unfold unit
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct]
  have hj' : ∀ x : Fin p.d, ((x : ℕ) = j) ↔ x = ⟨j, hj⟩ := fun x => by simp [Fin.ext_iff]
  simp [hj', Finset.sum_ite_eq']

lemma inner_unit_right (x : E p.d) (m : ℕ) (hm : m < p.d) : inner ℝ x (unit p.d m) = x ⟨m, hm⟩ := by
  unfold unit
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hj' : ∀ k : Fin p.d, ((k : ℕ) = m) ↔ k = ⟨m, hm⟩ := fun k => by simp [Fin.ext_iff]
  simp [dotProduct, hj', Finset.sum_ite_eq']

lemma ξ_eq (x : E p.d) (j : Fin p.b) : ξ p x j = x ⟨2 * j.val, by have := j.isLt; unfold Parameters.d; omega⟩ :=
  inner_unit_right p x _ _
lemma η_eq (x : E p.d) (j : Fin p.b) : η p x j = x ⟨2 * j.val + 1, by have := j.isLt; unfold Parameters.d; omega⟩ :=
  inner_unit_right p x _ _
lemma ζ_eq (x : E p.d) : ζ p x = x ⟨2 * p.b, by unfold Parameters.d; omega⟩ :=
  inner_unit_right p x _ _

/-- Every point is the sum of its coordinate components. -/
lemma expand (x : E p.d) :
    x = ∑ j, (ξ p x j • e p j + η p x j • ep p j) + ζ p x • axis p := by
  ext k
  have hk : k.val < 2 * p.b + 1 := k.isLt
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    ξ_eq, η_eq, ζ_eq]
  simp only [e, ep, axis, unit, PiLp.toLp_apply, mul_ite, mul_one, mul_zero]
  rcases Nat.even_or_odd' k.val with ⟨j, hj | hj⟩
  · by_cases hjb : j < p.b
    · rw [Finset.sum_eq_single ⟨j, hjb⟩]
      · rw [if_pos hj, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
        exact congrArg x.ofLp (Fin.ext hj)
      · intro j' _ hj'
        have : j'.val ≠ j := fun h => hj' (Fin.ext h)
        rw [if_neg (by omega), if_neg (by omega)]; simp
      · simp
    · have hkb : k.val = 2 * p.b := by omega
      rw [Finset.sum_eq_zero]
      · rw [if_pos hkb, zero_add]
        exact congrArg x.ofLp (Fin.ext hkb)
      · intro j' _
        have := j'.isLt
        rw [if_neg (by omega), if_neg (by omega)]; simp
  · have hjb : j < p.b := by omega
    rw [Finset.sum_eq_single ⟨j, hjb⟩]
    · rw [if_neg (by omega), if_pos hj, if_neg (by omega), zero_add, add_zero]
      exact congrArg x.ofLp (Fin.ext hj)
    · intro j' _ hj'
      have : j'.val ≠ j := fun h => hj' (Fin.ext h)
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · simp

/-! ### Norm and frame inner products in coordinates -/

lemma frame_facts : (∀ j, inner ℝ (e p j) (axis p) = 0) ∧ (∀ j, inner ℝ (ep p j) (axis p) = 0) ∧
    inner ℝ (axis p) (axis p) = 1 := by
  obtain ⟨-, -, -, h4, h5, -⟩ := coordinate_frame_orthonormal p
  exact ⟨fun j => (h4 j).1, fun j => (h4 j).2, h5⟩

lemma norm_sq_coords (x : E p.d) :
    ‖x‖ ^ 2 = ∑ j, (ξ p x j ^ 2 + η p x j ^ 2) + ζ p x ^ 2 := by
  obtain ⟨-, -, -, -, -, hP⟩ := coordinate_frame_orthonormal p
  obtain ⟨hea, hpa, haa⟩ := frame_facts p
  set u := ∑ j, (ξ p x j • e p j + η p x j • ep p j)
  have hua : inner ℝ u (axis p) = 0 := by
    simp only [u, sum_inner, inner_add_left, real_inner_smul_left, hea, hpa, mul_zero, add_zero,
      sum_const_zero]
  have haa' : ‖axis p‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, haa]
  conv_lhs => rw [expand p x]
  rw [norm_add_sq_real, real_inner_smul_right, hua, norm_smul, mul_pow, haa', Real.norm_eq_abs,
    sq_abs, hP]
  ring

lemma norm_sq_dev (x : E p.d) :
    ‖x‖ ^ 2 = ∑ j, (ξt p x j ^ 2 + ηt p x j ^ 2) + Xc p x ^ 2 + Yc p x ^ 2 + ζ p x ^ 2 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  rw [norm_sq_coords]
  have h1 : ∑ j, ξ p x j ^ 2 = ∑ j, ξt p x j ^ 2 + Xc p x ^ 2 := by
    have : ∀ j, ξ p x j = ξt p x j + Xc p x / Real.sqrt p.b := fun j => by unfold ξt; ring
    simp_rw [this, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_ξt, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linear_combination (-(Xc p x ^ 2)) * hb
  have h2 : ∑ j, η p x j ^ 2 = ∑ j, ηt p x j ^ 2 + Yc p x ^ 2 := by
    have : ∀ j, η p x j = ηt p x j + Yc p x / Real.sqrt p.b := fun j => by unfold ηt; ring
    simp_rw [this, add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_ηt, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linear_combination (-(Yc p x ^ 2)) * hb
  rw [sum_add_distrib, h1, h2, sum_add_distrib]; ring

section frames
variable (x : E p.d) (i : Fin p.a) (j : Fin p.b)

lemma inner_ebar_axis : inner ℝ (ebar p) (axis p) = 0 ∧ inner ℝ (epbar p) (axis p) = 0 := by
  obtain ⟨hea, hpa, -⟩ := frame_facts p
  constructor <;> simp [ebar, epbar, inner_smul_left, sum_inner, hea, hpa]

lemma x_localE : inner ℝ x (localE p i j) =
    Real.cos (p.theta i) * ξt p x j + Real.sin (p.theta i) * ηt p x j +
      (Real.cos (p.theta i) * Xc p x - Real.sin (p.theta i) * Yc p x) / Real.sqrt p.b := by
  unfold localE localBar ξt ηt
  simp only [inner_add_right, inner_sub_right, inner_smul_right]
  unfold ξ η Xc Yc
  ring

lemma x_localEP : inner ℝ x (localEP p i j) =
    -Real.sin (p.theta i) * ξt p x j + Real.cos (p.theta i) * ηt p x j +
      (Real.sin p.beta * (Real.sin (p.theta i) * Xc p x + Real.cos (p.theta i) * Yc p x) +
        Real.cos p.beta * ζ p x) / Real.sqrt p.b := by
  unfold localEP localBarP ξt ηt
  simp only [inner_add_right, inner_sub_right, inner_smul_right]
  unfold ξ η Xc Yc ζ
  ring

lemma x_localBar : inner ℝ x (localBar p i) =
    Real.cos (p.theta i) * Xc p x - Real.sin (p.theta i) * Yc p x := by
  unfold localBar; simp only [inner_sub_right, inner_smul_right]; unfold Xc Yc; ring

lemma x_localBarP : inner ℝ x (localBarP p i) =
    Real.sin p.beta * (Real.sin (p.theta i) * Xc p x + Real.cos (p.theta i) * Yc p x) +
      Real.cos p.beta * ζ p x := by
  unfold localBarP; simp only [inner_add_right, inner_smul_right]; unfold Xc Yc ζ; ring

/-- Shifting along the axis changes only the axial coordinate. -/
lemma shift_coords (c : ℝ) :
    (∀ j, ξ p (x - c • axis p) j = ξ p x j) ∧ (∀ j, η p (x - c • axis p) j = η p x j) ∧
    Xc p (x - c • axis p) = Xc p x ∧ Yc p (x - c • axis p) = Yc p x ∧
    ζ p (x - c • axis p) = ζ p x - c := by
  obtain ⟨hea, hpa, haa⟩ := frame_facts p
  obtain ⟨hba, hpba⟩ := inner_ebar_axis p
  have hae : ∀ j, inner ℝ (axis p) (e p j) = 0 := fun j => by rw [real_inner_comm, hea]
  have hap : ∀ j, inner ℝ (axis p) (ep p j) = 0 := fun j => by rw [real_inner_comm, hpa]
  have hab : inner ℝ (axis p) (ebar p) = 0 := by rw [real_inner_comm, hba]
  have hapb : inner ℝ (axis p) (epbar p) = 0 := by rw [real_inner_comm, hpba]
  refine ⟨fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · simp [ξ, inner_sub_left, real_inner_smul_left, hae]
  · simp [η, inner_sub_left, real_inner_smul_left, hap]
  · simp [Xc, inner_sub_left, real_inner_smul_left, hab]
  · simp [Yc, inner_sub_left, real_inner_smul_left, hapb]
  · simp only [ζ, inner_sub_left, real_inner_smul_left, haa, mul_one]

end frames

end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Frame quantities of a point -/
section quant
variable (x : E p.d) (i : Fin p.a)

noncomputable def Vt (j : Fin p.b) : ℝ :=
  -Real.sin (p.theta i) * ξt p x j + Real.cos (p.theta i) * ηt p x j
noncomputable def Ut (j : Fin p.b) : ℝ :=
  Real.cos (p.theta i) * ξt p x j + Real.sin (p.theta i) * ηt p x j
noncomputable def mq : ℝ := Real.cos (p.theta i) * Xc p x - Real.sin (p.theta i) * Yc p x
noncomputable def Qq : ℝ :=
  Real.sin p.beta * (Real.sin (p.theta i) * Xc p x + Real.cos (p.theta i) * Yc p x) +
    Real.cos p.beta * ζ p x

lemma inner_LE (j : Fin p.b) : inner ℝ x (localE p i j) = Ut p x i j + mq p x i / Real.sqrt p.b := by
  rw [x_localE]; unfold Ut mq; ring
lemma inner_LP (j : Fin p.b) : inner ℝ x (localEP p i j) = Vt p x i j + Qq p x i / Real.sqrt p.b := by
  rw [x_localEP]; unfold Vt Qq; ring

lemma sum_Ut : ∑ j, Ut p x i j = 0 := by
  unfold Ut; rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ξt, sum_ηt]; ring
lemma sum_Vt : ∑ j, Vt p x i j = 0 := by
  unfold Vt; rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ξt, sum_ηt]; ring

lemma shift_quant (c : ℝ) :
    (∀ j, Vt p (x - c • axis p) i j = Vt p x i j) ∧ (∀ j, Ut p (x - c • axis p) i j = Ut p x i j) ∧
    mq p (x - c • axis p) i = mq p x i ∧
    Qq p (x - c • axis p) i = Qq p x i - Real.cos p.beta * c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shift_coords p x c
  have e1 : ∀ j, ξt p (x - c • axis p) j = ξt p x j := fun j => by unfold ξt; rw [h1, h3]
  have e2 : ∀ j, ηt p (x - c • axis p) j = ηt p x j := fun j => by unfold ηt; rw [h2, h4]
  refine ⟨fun j => by unfold Vt; rw [e1, e2], fun j => by unfold Ut; rw [e1, e2],
    by unfold mq; rw [h3, h4], by unfold Qq; rw [h3, h4, h5]; ring⟩

end quant

/-! ### Rotated frames -/

lemma rot_rot (i : Fin p.a) (j k : Fin p.b) (x y : ℝ) :
    inner ℝ (rot p.alpha x (localE p i j) (localEP p i j))
      (rot p.alpha y (localE p i k) (localEP p i k)) =
      if j = k then Real.cos (2 * x * p.alpha - 2 * y * p.alpha) else 0 := by
  obtain ⟨hE, hP, hEP, -, -⟩ := local_frame_orthonormal p i
  have hPE : ∀ j k, inner ℝ (localEP p i j) (localE p i k) = 0 := fun j k => by
    rw [real_inner_comm]; exact hEP k j
  simp only [rot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hE, hP, hEP, hPE]
  split_ifs
  · rw [Real.cos_sub]; ring
  · ring

lemma norm_rot_sum (i : Fin p.a) (y : Fin p.b → ℝ) :
    ‖∑ j, rot p.alpha (y j) (localE p i j) (localEP p i j)‖ ^ 2 = p.b := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, rot_rot]
  simp

lemma stateValue_zero (j : Fin p.b) : stateValue p (zeroState p j) = 0 := by
  obtain ⟨k, hk⟩ := p.t_odd
  unfold stateValue zeroState
  simp only
  have : p.t / 2 = k := by omega
  rw [this, hk]; push_cast; ring

/-- Pairing with a rotated frame sum where only one plane carries a nonzero state. -/
lemma inner_rot_sum (w : E p.d) (i : Fin p.a) (j0 : Fin p.b) (S : Fin p.b → Fin p.t)
    (hS : ∀ j, j ≠ j0 → stateValue p (S j) = 0) :
    inner ℝ w (∑ j, rot p.alpha (stateValue p (S j)) (localE p i j) (localEP p i j)) =
      Real.sqrt p.b * mq p w i +
        (Real.cos (2 * stateValue p (S j0) * p.alpha) - 1) * inner ℝ w (localE p i j0) +
        Real.sin (2 * stateValue p (S j0) * p.alpha) * inner ℝ w (localEP p i j0) := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  rw [inner_sum]
  have hterm : ∀ j, inner ℝ w (rot p.alpha (stateValue p (S j)) (localE p i j) (localEP p i j)) =
      inner ℝ w (localE p i j) + (if j = j0 then
        (Real.cos (2 * stateValue p (S j0) * p.alpha) - 1) * inner ℝ w (localE p i j0) +
        Real.sin (2 * stateValue p (S j0) * p.alpha) * inner ℝ w (localEP p i j0) else 0) := by
    intro j
    unfold rot
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    split_ifs with hj
    · subst hj; ring
    · rw [hS j hj]; simp
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
  simp_rw [inner_LE]
  rw [sum_add_distrib, sum_Ut, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [hb]; ring

/-! ### The distinct-selector reduction -/
section distinct
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma i_ne : v.1.1.1.1 ≠ v.1.2.1.1 := ne_of_lt hlt

lemma origin_shift : origin p v.1.2.1.1 = origin p v.1.1.1.1 +
    (4 * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val)) • axis p := by
  unfold origin; rw [← add_smul]; congr 1; ring

lemma ts1 (j : Fin p.b) : targetStates p v v.1.1.1.1 j =
    if j = v.1.1.1.2 then v.1.1.2 else zeroState p j := by
  unfold targetStates
  have hne : (v.1.1.1.1, j) ≠ v.1.2.1 := fun e => i_ne p v hlt (by have := congrArg Prod.fst e; simpa using this)
  rw [if_neg hne]
  by_cases hj : j = v.1.1.1.2
  · rw [if_pos (by rw [hj]), if_pos hj]
  · rw [if_neg (fun e => hj (by rw [← e])), if_neg hj]

lemma ts2 (j : Fin p.b) : targetStates p v v.1.2.1.1 j =
    if j = v.1.2.1.2 then v.1.2.2 else zeroState p j := by
  unfold targetStates
  have hne : (v.1.2.1.1, j) ≠ v.1.1.1 := fun e => i_ne p v hlt (by have := congrArg Prod.fst e; simpa using this.symm)
  rw [if_neg hne]
  by_cases hj : j = v.1.2.1.2
  · rw [if_pos (by rw [hj]), if_pos hj]
  · rw [if_neg (fun e => hj (by rw [← e])), if_neg hj]

end distinct
end KMeansL17

open scoped BigOperators Classical
open ExactKMeans.ProductReduction

namespace KMeansL17Core
section core
variable {sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ : ℝ}

structure Hyp (sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ : ℝ) : Prop where
  hsb : 1 ≤ sb
  hΔ : 1 ≤ Δ
  hT : 0 ≤ T
  hcβ0 : 0 ≤ cβ
  hcβ1 : cβ ≤ 1
  hr0 : 0 ≤ r
  hr : r * sb ≤ 101 / 100
  hε0 : 0 ≤ ε
  hεκ : ε ≤ κ
  hκ : κ ≤ 1 / 10 ^ 4
  hs₁ : |s₁| ≤ ε
  hs₂ : |s₂| ≤ ε
  hc₁ : 1 - ε ^ 2 / 2 ≤ c₁
  hc₂ : 1 - ε ^ 2 / 2 ≤ c₂
  hc₁' : c₁ ≤ 1
  hc₂' : c₂ ≤ 1
  hG : 0 ≤ G
  hHs : 0 ≤ Hs
  hk1 : ε * G ≤ κ
  hk2 : r * Hs * (ε * G) ≤ κ
  hk3 : r * Hs * ε ^ 2 ≤ κ
  hU₁ : |U₁| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T)
  hU₂ : |U₂| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T)
  hM : |M| ≤ 2 * Hs * |q₁ - q₂ - cβ * T|
  E1 : c₁ * sb * q₁ - s₁ * U₁ = δ₁
  E2 : c₂ * sb * q₂ - s₂ * U₂ = δ₂ - sb * cβ * T
  E4 : 4 * Δ * ω = -r * (M + ((c₁ - 1) * U₁ + s₁ * sb * q₁ + (c₂ - 1) * U₂ + s₂ * sb * q₂) / sb)

variable (h : Hyp sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂)
include h

theorem all : |q₁| + |q₂| + |ω| ≤ 3 * T + (4 + 2 * (r * Hs)) * (|δ₁| + |δ₂|) ∧
    |ω| ≤ r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) +
      3 * κ * (2 * (|q₁| + |q₂| + |ω|) + T) ∧
    |q₁| ≤ 2 * (|δ₁| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₂| ≤ T * (1 + ε ^ 2) + 2 * (|δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₁ - q₂ - cβ * T| ≤
      (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb + T * ε ^ 2 :=
  key_core_estimate sb ε κ r Δ T cβ c₁ c₂ s₁ s₂ q₁ q₂ ω U₁ U₂ M G Hs δ₁ δ₂ h.hsb h.hΔ h.hT h.hcβ0
    h.hcβ1 h.hr0 h.hr h.hε0 h.hεκ h.hκ h.hs₁ h.hs₂ h.hc₁ h.hc₂ h.hc₁' h.hc₂' h.hG h.hHs h.hk1 h.hk2
    h.hk3 h.hU₁ h.hU₂ h.hM h.E1 h.E2 h.E4

theorem C1 : |q₁| + |q₂| + |ω| ≤ 3 * T + (4 + 2 * (r * Hs)) * (|δ₁| + |δ₂|) := (all h).1
theorem C2 : |ω| ≤ r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) +
    3 * κ * (2 * (|q₁| + |q₂| + |ω|) + T) := (all h).2.1
theorem C3 : |q₁| ≤ 2 * (|δ₁| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) := (all h).2.2.1
theorem C4 : |q₂| ≤ T * (1 + ε ^ 2) + 2 * (|δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) :=
  (all h).2.2.2.1
theorem C5 : |q₁ - q₂ - cβ * T| ≤
    (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb + T * ε ^ 2 :=
  (all h).2.2.2.2

end core
end KMeansL17Core


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

lemma a_pos' : (0 : ℝ) < p.a := by exact_mod_cast p.a_pos
lemma b_ge' : (1 : ℝ) ≤ p.b := by exact_mod_cast p.b_pos
lemma t_ge' : (3 : ℝ) ≤ p.t := by exact_mod_cast p.t_ge
lemma N_eq : (p.N : ℝ) = p.a * p.b * p.t := by unfold Parameters.N; push_cast; ring

/-! ### Selector angles -/

lemma sθ (i : Fin p.a) : Real.sin (p.theta i) = ((i.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := by
  have ha := a_pos' p
  have hi : (i.val : ℝ) + 1 ≤ p.a := by exact_mod_cast i.isLt
  have ha1 : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  unfold Parameters.theta
  apply Real.sin_arcsin
  · have : 0 ≤ ((i.val : ℝ) + 1) / (p.a : ℝ) ^ 2 := by positivity
    linarith
  · rw [div_le_one (by positivity)]; nlinarith only [hi, ha1]

lemma sθ_nonneg (i : Fin p.a) : 0 ≤ Real.sin (p.theta i) := by
  rw [sθ]; have := a_pos' p; positivity

lemma sθ_le (i : Fin p.a) : Real.sin (p.theta i) ≤ 1 / p.a := by
  have ha := a_pos' p
  have hi : (i.val : ℝ) + 1 ≤ p.a := by exact_mod_cast i.isLt
  rw [sθ, div_le_div_iff₀ (by positivity) ha]; nlinarith only [hi, ha]

lemma cθ_eq (i : Fin p.a) : Real.cos (p.theta i) = Real.sqrt (1 - Real.sin (p.theta i) ^ 2) := by
  unfold Parameters.theta; rw [Real.cos_arcsin, ← Parameters.theta, sθ]

lemma cθ_nonneg (i : Fin p.a) : 0 ≤ Real.cos (p.theta i) := by rw [cθ_eq]; exact Real.sqrt_nonneg _

lemma cθ_anti (i k : Fin p.a) (h : i.val ≤ k.val) : Real.cos (p.theta k) ≤ Real.cos (p.theta i) := by
  rw [cθ_eq, cθ_eq]
  apply Real.sqrt_le_sqrt
  have h1 : Real.sin (p.theta i) ≤ Real.sin (p.theta k) := by
    rw [sθ, sθ]; have := a_pos' p
    have : (i.val : ℝ) ≤ k.val := by exact_mod_cast h
    gcongr
  have := pow_le_pow_left₀ (sθ_nonneg p i) h1 2
  linarith

section pair
variable (i k : Fin p.a)

lemma two_le_a (hik : i.val < k.val) : (2 : ℝ) ≤ p.a := by
  have : 2 ≤ p.a := by have := k.isLt; omega
  exact_mod_cast this

/-- `sin(θ_k − θ_i) ≥ (k − i)/a²`. -/
lemma spsi_ge (hik : i.val < k.val) : ((k.val : ℝ) - i.val) / (p.a : ℝ) ^ 2 ≤
    Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i) := by
  set s₁ := Real.sin (p.theta i); set s₂ := Real.sin (p.theta k)
  set c₁ := Real.cos (p.theta i); set c₂ := Real.cos (p.theta k)
  have hs : s₂ - s₁ = ((k.val : ℝ) - i.val) / (p.a : ℝ) ^ 2 := by
    simp only [s₁, s₂, sθ]; ring
  rw [← hs]
  have h1 : s₁ ^ 2 + c₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h2 : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hc : c₂ ≤ c₁ := cθ_anti p i k hik.le
  have hs0 : (0:ℝ) ≤ ((k.val : ℝ) - i.val) / (p.a : ℝ) ^ 2 := by
    have : (i.val : ℝ) ≤ k.val := by exact_mod_cast hik.le
    have := a_pos' p
    apply div_nonneg
    · linarith
    · positivity
  have hs12 : s₁ ≤ s₂ := by linarith
  have hs1 : 0 ≤ s₁ := sθ_nonneg p i
  have hc2 : 0 ≤ c₂ := cθ_nonneg p k
  have hc1' : c₁ ≤ 1 := Real.cos_le_one _
  have hc2' : c₂ ≤ 1 := Real.cos_le_one _
  -- s₁(1−c₂) ≥ s₂(1−c₁), proved after multiplying by (1+c₁)(1+c₂)
  have key : s₂ * (1 - c₁) ≤ s₁ * (1 - c₂) := by
    have e1 : (1 - c₁) * (1 + c₁) = s₁ ^ 2 := by linarith
    have e2 : (1 - c₂) * (1 + c₂) = s₂ ^ 2 := by linarith
    have hc1 : 0 ≤ c₁ := cθ_nonneg p i
    have hpos : 0 < (1 + c₁) * (1 + c₂) := mul_pos (by linarith) (by linarith)
    have : s₂ * (1 - c₁) * ((1 + c₁) * (1 + c₂)) ≤ s₁ * (1 - c₂) * ((1 + c₁) * (1 + c₂)) := by
      have l : s₂ * (1 - c₁) * ((1 + c₁) * (1 + c₂)) = s₂ * s₁ ^ 2 * (1 + c₂) := by
        rw [← e1]; ring
      have r : s₁ * (1 - c₂) * ((1 + c₁) * (1 + c₂)) = s₁ * s₂ ^ 2 * (1 + c₁) := by
        rw [← e2]; ring
      rw [l, r]
      have : 0 ≤ s₁ * s₂ := mul_nonneg hs1 (by linarith)
      have h12 : s₁ * (1 + c₂) ≤ s₂ * (1 + c₁) :=
        mul_le_mul hs12 (by linarith) (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left h12 this
      linarith
    exact le_of_mul_le_mul_right this hpos
  linarith [key]

lemma spsi_le (hik : i.val < k.val) : Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i) ≤ 1 / 2 := by
  have h1 := sθ_le p k
  have ha := two_le_a p i k hik
  have : 1 / (p.a : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have := sθ_nonneg p k; have := sθ_nonneg p i; have := cθ_nonneg p k
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one (p.theta i)) (sθ_nonneg p k)
  have := mul_nonneg (cθ_nonneg p k) (sθ_nonneg p i)
  linarith

lemma cpsi_nonneg : 0 ≤ Real.cos (p.theta k) * Real.cos (p.theta i) + Real.sin (p.theta k) * Real.sin (p.theta i) := by
  have := sθ_nonneg p k; have := sθ_nonneg p i; have := cθ_nonneg p k; have := cθ_nonneg p i
  positivity

lemma psi_pyth : (Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i)) ^ 2 +
    (Real.cos (p.theta k) * Real.cos (p.theta i) + Real.sin (p.theta k) * Real.sin (p.theta i)) ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq (p.theta i)
  have h2 := Real.sin_sq_add_cos_sq (p.theta k)
  linear_combination (Real.sin (p.theta k) ^ 2 + Real.cos (p.theta k) ^ 2) * h1 + h2

lemma cpsi_le_one : Real.cos (p.theta k) * Real.cos (p.theta i) + Real.sin (p.theta k) * Real.sin (p.theta i) ≤ 1 := by
  have := psi_pyth p i k
  nlinarith only [this, sq_nonneg (Real.sin (p.theta k) * Real.cos (p.theta i) - Real.cos (p.theta k) * Real.sin (p.theta i))]

end pair

/-! ### β -/

lemma sβ : Real.sin p.beta = 1 / (4 * (p.a : ℝ) ^ 2 * Real.sqrt p.b) := by
  have ha : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have hb : 1 ≤ Real.sqrt p.b := by rw [Real.one_le_sqrt]; exact b_ge' p
  unfold Parameters.beta
  apply Real.sin_arcsin
  · have : 0 ≤ 1 / (4 * (p.a : ℝ) ^ 2 * Real.sqrt p.b) := by positivity
    linarith
  · rw [div_le_one (by positivity)]; nlinarith only [ha, hb]

lemma sβ_pos : 0 < Real.sin p.beta := by
  rw [sβ]; have := a_pos' p; have : 0 < Real.sqrt p.b := Real.sqrt_pos.mpr (by linarith [b_ge' p])
  positivity

lemma cβ_nonneg : 0 ≤ Real.cos p.beta := by
  unfold Parameters.beta; rw [Real.cos_arcsin]; exact Real.sqrt_nonneg _

/-! ### α, r and the rotation angles -/

lemma N_pos : (6 : ℝ) ≤ p.N := by
  have : 6 ≤ p.N := by
    unfold Parameters.N
    have := p.q_ge; have := p.t_ge
    nlinarith only [p.q_ge, p.t_ge]
  exact_mod_cast this

lemma t_le_N : (p.t : ℝ) ≤ p.N := by
  rw [N_eq]; have := b_ge' p; have := t_ge' p
  have : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have h1 : (1 : ℝ) ≤ p.a * p.b := by nlinarith only [this, b_ge' p]
  nlinarith only [h1, t_ge' p]

lemma lam_ge : (p.N : ℝ) ^ 12 / 2 ≤ p.lam := by
  have hN := N_pos p
  have ht := t_le_N p
  have hle : p.t ≤ p.N ^ 12 := by
    have : (p.t : ℝ) ≤ (p.N : ℝ) ^ 12 := ht.trans (le_self_pow₀ (by linarith) (by norm_num))
    exact_mod_cast this
  have : (p.lam : ℝ) = (p.N : ℝ) ^ 12 - p.t + 1 := by
    unfold Parameters.lam; rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  rw [this]
  have : (p.N : ℝ) ≤ (p.N : ℝ) ^ 12 / 2 := by
    have : (p.N : ℝ) ^ 2 ≤ (p.N : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith only [this, hN]
  linarith

lemma lam_le : (p.lam : ℝ) ≤ (p.N : ℝ) ^ 12 := by
  have hN := N_pos p
  have hle : p.t ≤ p.N ^ 12 := by
    have : (p.t : ℝ) ≤ (p.N : ℝ) ^ 12 := (t_le_N p).trans (le_self_pow₀ (by linarith) (by norm_num))
    exact_mod_cast this
  have : (p.lam : ℝ) = (p.N : ℝ) ^ 12 - p.t + 1 := by
    unfold Parameters.lam; rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
  rw [this]; linarith [t_ge' p]

lemma alpha_le : p.alpha ≤ 2 / (p.N : ℝ) ^ 12 := by
  obtain ⟨h0, -, h2, -⟩ := alpha_spec p
  have hl := lam_ge p
  have hN := N_pos p
  have hl0 : 0 < (p.lam : ℝ) := lt_of_lt_of_le (by positivity) hl
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hl h0.le
  linarith

/-- ε = (t−1)α bounds every rotation angle used by the key system. -/
lemma phi_le (s : Fin p.t) : |2 * stateValue p s * p.alpha| ≤ ((p.t : ℝ) - 1) * p.alpha := by
  obtain ⟨h0, -⟩ := alpha_spec p
  unfold stateValue
  have hs : (s.val : ℝ) + 1 ≤ p.t := by exact_mod_cast s.isLt
  have hs0 : (0 : ℝ) ≤ s.val := Nat.cast_nonneg _
  rw [abs_mul, abs_of_pos h0, abs_mul, abs_two]
  apply mul_le_mul_of_nonneg_right _ h0.le
  have : |(s.val : ℝ) - ((p.t : ℝ) - 1) / 2| ≤ ((p.t : ℝ) - 1) / 2 := by
    rw [abs_le]; constructor <;> linarith
  linarith

lemma r_bound : p.r * Real.sqrt p.b ≤ 101 / 100 := by
  obtain ⟨h0, -, h2, hl, hsin, -⟩ := alpha_spec p
  have hN := N_pos p
  have hb : 0 < Real.sqrt p.b := Real.sqrt_pos.mpr (by linarith [b_ge' p])
  have hla := lam_le p
  have hal := alpha_le p
  have ht := t_le_N p
  -- cos((t−1)α) ≥ 1 − ((t−1)α)²/2 ≥ 100/101
  have hx : ((p.t : ℝ) - 1) * p.alpha ≤ 1 / 10 := by
    have : ((p.t : ℝ) - 1) * p.alpha ≤ p.N * (2 / (p.N : ℝ) ^ 12) := by
      apply mul_le_mul (by linarith) hal h0.le (by linarith)
    have h2' : (p.N : ℝ) * (2 / (p.N : ℝ) ^ 12) ≤ 1 / 10 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (p.N : ℝ) ^ 3 ≤ (p.N : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : (p.N : ℝ) ^ 3 = p.N * (p.N * p.N) := by ring
      have h36 : 36 ≤ (p.N : ℝ) * p.N := by nlinarith only [hN]
      have := mul_le_mul_of_nonneg_left h36 (by linarith : (0:ℝ) ≤ p.N)
      linarith
    linarith
  have hx0 : 0 ≤ ((p.t : ℝ) - 1) * p.alpha := mul_nonneg (by linarith [t_ge' p]) h0.le
  have hcos := @Real.one_sub_sq_div_two_le_cos (((p.t : ℝ) - 1) * p.alpha)
  have hc : (100 : ℝ) / 101 ≤ (p.lam : ℝ) * Real.sin p.alpha := by
    rw [hl]; nlinarith only [hcos, hx, hx0]
  have hN12 : 100 / 101 ≤ (p.N : ℝ) ^ 12 * Real.sin p.alpha := by
    have := mul_le_mul_of_nonneg_right hla hsin.le; linarith
  unfold Parameters.r
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  have := mul_le_mul_of_nonneg_left hN12 hb.le
  linarith

end KMeansL17


open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace KMeansL17
variable (p : Parameters)

/-! ### Pure algebra of two rotated frames -/
section alg
variable (s₁ c₁ s₂ c₂ ξ η : ℝ) (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1) (h₂ : s₂ ^ 2 + c₂ ^ 2 = 1)

lemma I1 (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1) : (s₂ * c₁ - c₂ * s₁) * (c₁ * ξ + s₁ * η) =
    (c₂ * c₁ + s₂ * s₁) * (-s₁ * ξ + c₁ * η) - (-s₂ * ξ + c₂ * η) := by
  linear_combination (s₂ * ξ - c₂ * η) * h₁

lemma I2 (h₂ : s₂ ^ 2 + c₂ ^ 2 = 1) : (s₂ * c₁ - c₂ * s₁) * (c₂ * ξ + s₂ * η) =
    (-s₁ * ξ + c₁ * η) - (c₂ * c₁ + s₂ * s₁) * (-s₂ * ξ + c₂ * η) := by
  linear_combination (c₁ * η - s₁ * ξ) * h₂

lemma I3 (h₁ : s₁ ^ 2 + c₁ ^ 2 = 1) : (c₁ * ξ + s₁ * η) ^ 2 + (-s₁ * ξ + c₁ * η) ^ 2 = ξ ^ 2 + η ^ 2 := by
  linear_combination (ξ ^ 2 + η ^ 2) * h₁

end alg

/-- A function constant off one index. -/
lemma sum_split (f : Fin p.b → ℝ) (j₀ : Fin p.b) (c : ℝ) (h : ∀ j, j ≠ j₀ → f j = c) :
    ∑ j, f j = f j₀ + ((p.b : ℝ) - 1) * c ∧ ∑ j, f j ^ 2 = f j₀ ^ 2 + ((p.b : ℝ) - 1) * c ^ 2 := by
  have hcard : ((univ.erase j₀).card : ℝ) = (p.b : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub p.b_pos]
    simp
  constructor
  · rw [← add_sum_erase _ _ (mem_univ j₀), sum_congr rfl (fun j hj => h j (ne_of_mem_erase hj)),
      sum_const, nsmul_eq_mul, hcard]
  · rw [← add_sum_erase _ _ (mem_univ j₀),
      sum_congr rfl (fun j hj => by rw [h j (ne_of_mem_erase hj)]), sum_const, nsmul_eq_mul, hcard]

/-! ### The general (affine) distinct-selector system -/
section distinct
variable (v : Candidate p)

noncomputable def W1 : E p.d := ∑ j, rot p.alpha (stateValue p (targetStates p v v.1.1.1.1 j))
  (localE p v.1.1.1.1 j) (localEP p v.1.1.1.1 j)
noncomputable def W2 : E p.d := ∑ j, rot p.alpha (stateValue p (targetStates p v v.1.2.1.1 j))
  (localE p v.1.2.1.1 j) (localEP p v.1.2.1.1 j)
noncomputable def Δv : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
noncomputable def φ1 : ℝ := 2 * stateValue p v.1.1.2 * p.alpha
noncomputable def φ2 : ℝ := 2 * stateValue p v.1.2.2 * p.alpha

def GenSys (y : E p.d) (δ₁ δ₂ T : ℝ) : Prop :=
  inner ℝ y (rotp p.alpha (stateValue p v.1.1.2) (localE p v.1.1.1.1 v.1.1.1.2)
    (localEP p v.1.1.1.1 v.1.1.1.2)) = δ₁ ∧
  inner ℝ (y - T • axis p) (rotp p.alpha (stateValue p v.1.2.2) (localE p v.1.2.1.1 v.1.2.1.2)
    (localEP p v.1.2.1.1 v.1.2.1.2)) = δ₂ - Real.sqrt p.b * Real.cos p.beta * T ∧
  (∀ j, j ≠ v.1.1.1.2 → inner ℝ y (localEP p v.1.1.1.1 j) = 0) ∧
  (∀ j, j ≠ v.1.2.1.2 → inner ℝ (y - T • axis p) (localEP p v.1.2.1.1 j) = 0) ∧
  4 * Δv p v * (ζ p y - T / 2) =
    -(p.r / Real.sqrt p.b) * (inner ℝ y (W1 p v) + inner ℝ (y - T • axis p) (W2 p v))

/-- Deviations in a frame where all off-designated `LP`-pairings vanish. -/
lemma Vt_formula (y : E p.d) (i : Fin p.a) (j₀ : Fin p.b)
    (h : ∀ j, j ≠ j₀ → inner ℝ y (localEP p i j) = 0) :
    (∀ j, j ≠ j₀ → Vt p y i j = -(Qq p y i / Real.sqrt p.b)) ∧
    Vt p y i j₀ = ((p.b : ℝ) - 1) * (Qq p y i / Real.sqrt p.b) ∧
    inner ℝ y (localEP p i j₀) = Real.sqrt p.b * Qq p y i ∧
    ∑ j, Vt p y i j ^ 2 = ((p.b : ℝ) - 1) * Qq p y i ^ 2 := by
  have hb : Real.sqrt p.b ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := (sqrtb_pos p).ne'
  have hoff : ∀ j, j ≠ j₀ → Vt p y i j = -(Qq p y i / Real.sqrt p.b) := fun j hj => by
    have := h j hj; rw [inner_LP] at this; linarith
  obtain ⟨hs1, hs2⟩ := sum_split p (Vt p y i) j₀ _ hoff
  have hj0 : Vt p y i j₀ = ((p.b : ℝ) - 1) * (Qq p y i / Real.sqrt p.b) := by
    have := sum_Vt p y i; linarith
  refine ⟨hoff, hj0, ?_, ?_⟩
  · rw [inner_LP, hj0]; field_simp; rw [hb]; ring
  · rw [hs2, hj0]; field_simp; rw [hb]; ring

end distinct
/-! ### Pure-real bounds for `U` and `M` -/

lemma P_bound {sβ cβ P q ω T : ℝ} (hsβ : 0 < sβ) (hcβ0 : 0 ≤ cβ) (hcβ1 : cβ ≤ 1) (hT : 0 ≤ T)
    (h : sβ * P = q - cβ * ω - cβ * (T / 2) ∨ sβ * P = q - cβ * ω + cβ * (T / 2)) :
    sβ * |P| ≤ |q| + |ω| + T / 2 := by
  have h1 : |cβ * ω| ≤ |ω| := by
    rw [abs_mul, abs_of_nonneg hcβ0]
    have := mul_le_mul_of_nonneg_right hcβ1 (abs_nonneg ω); linarith
  have h2 : cβ * (T / 2) ≤ T / 2 := by
    have := mul_le_mul_of_nonneg_right hcβ1 (by linarith : (0:ℝ) ≤ T / 2); linarith
  have h3 : 0 ≤ cβ * (T / 2) := by positivity
  rw [← abs_of_pos hsβ, ← abs_mul]
  rcases h with h | h <;> rw [h]
  · calc |q - cβ * ω - cβ * (T / 2)| ≤ |q - cβ * ω| + |cβ * (T / 2)| := abs_sub _ _
      _ ≤ |q| + |cβ * ω| + cβ * (T / 2) := by rw [abs_of_nonneg h3]; linarith [abs_sub q (cβ * ω)]
      _ ≤ _ := by linarith
  · calc |q - cβ * ω + cβ * (T / 2)| ≤ |q - cβ * ω| + |cβ * (T / 2)| := abs_add_le _ _
      _ ≤ |q| + |cβ * ω| + cβ * (T / 2) := by rw [abs_of_nonneg h3]; linarith [abs_sub q (cβ * ω)]
      _ ≤ _ := by linarith

lemma U_real {sψ sβ sb a2Δ Hs G q₁ q₂ ω T Ut m U V₁ V₂ P₁ P₂ : ℝ}
    (hsψ : 0 < sψ) (hsψa : 1 ≤ sψ * a2Δ) (hsβ : 0 < sβ) (hsb : 0 < sb) (hT : 0 ≤ T)
    (hHs : Hs = 1 / (sψ * sβ)) (hG : G = Hs / sb + sb * a2Δ)
    (hUt : |sψ * Ut| ≤ |V₁| + |V₂|) (hV₁ : |V₁| ≤ sb * |q₁|) (hV₂ : |V₂| ≤ sb * |q₂|)
    (hm : |sψ * m| ≤ |P₁| + |P₂|)
    (hP₁ : sβ * |P₁| ≤ |q₁| + |ω| + T / 2) (hP₂ : sβ * |P₂| ≤ |q₂| + |ω| + T / 2)
    (hU : U = Ut + m / sb) :
    |U| ≤ G * (2 * (|q₁| + |q₂| + |ω|) + T) := by
  set W := 2 * (|q₁| + |q₂| + |ω|) + T
  have ha0 : 0 < a2Δ := by
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_left hc hsψ.le; linarith
  -- |Ut| ≤ sb a2Δ (|q₁|+|q₂|)
  have hUt' : |Ut| ≤ sb * a2Δ * (|q₁| + |q₂|) := by
    have e : sψ * |Ut| ≤ sb * (|q₁| + |q₂|) := by
      have := abs_mul sψ Ut; rw [abs_of_pos hsψ] at this; linarith
    have : |Ut| ≤ sψ * a2Δ * |Ut| := by
      have := mul_le_mul_of_nonneg_right hsψa (abs_nonneg Ut); linarith
    have : sψ * a2Δ * |Ut| ≤ a2Δ * (sb * (|q₁| + |q₂|)) := by
      have := mul_le_mul_of_nonneg_left e ha0.le; linarith
    linarith
  -- |m| ≤ Hs W
  have hm' : |m| ≤ Hs * W := by
    have e1 : sψ * sβ * |m| ≤ sβ * (|P₁| + |P₂|) := by
      have : sψ * |m| ≤ |P₁| + |P₂| := by
        have := abs_mul sψ m; rw [abs_of_pos hsψ] at this; linarith
      have := mul_le_mul_of_nonneg_left this hsβ.le; linarith
    have e2 : sβ * (|P₁| + |P₂|) ≤ W := by
      have := abs_nonneg ω; have := abs_nonneg q₁; have := abs_nonneg q₂
      simp only [W]; rw [mul_add]; linarith
    rw [hHs, one_div, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hsψ hsβ)]
    linarith
  have hq : |q₁| + |q₂| ≤ W := by
    have := abs_nonneg ω; have := abs_nonneg q₁; have := abs_nonneg q₂; simp only [W]; linarith
  have hW0 : 0 ≤ W := by have := abs_nonneg q₁; have := abs_nonneg q₂; simp only [W]; positivity
  rw [hU, hG]
  calc |Ut + m / sb| ≤ |Ut| + |m| / sb := by
        have := abs_add_le Ut (m / sb); rw [abs_div, abs_of_pos hsb] at this; exact this
    _ ≤ sb * a2Δ * W + Hs * W / sb := by
        gcongr
        · exact hUt'.trans (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = (Hs / sb + sb * a2Δ) * W := by field_simp; ring

lemma M_real {sψ cψ sβ cβ Hs M P₁ P₂ q₁ q₂ T : ℝ} (hsψ : 0 < sψ) (hsβ : 0 < sβ)
    (hcψ0 : 0 ≤ cψ) (hcψ1 : cψ ≤ 1) (hHs : Hs = 1 / (sψ * sβ))
    (hM : sψ * M = (1 + cψ) * (P₂ - P₁)) (hP : sβ * (P₁ - P₂) = q₁ - q₂ - cβ * T) :
    |M| ≤ 2 * Hs * |q₁ - q₂ - cβ * T| := by
  rw [← hP, hHs]
  have hM' : M = (1 + cψ) * (P₂ - P₁) / sψ := by field_simp; linarith
  rw [hM', abs_div, abs_mul, abs_of_pos hsψ, abs_of_nonneg (by linarith : 0 ≤ 1 + cψ), abs_mul,
    abs_of_pos hsβ, abs_sub_comm]
  rw [div_le_iff₀ hsψ]
  have : 0 ≤ |P₁ - P₂| := abs_nonneg _
  field_simp
  have := mul_le_mul_of_nonneg_right hcψ1 this
  linarith

/-! ### Smallness of the rotation parameters -/

lemma poly_main {a b t : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 3 ≤ t) :
    40400 * (a ^ 10 * b ^ 3 * t ^ 2) ≤ (a * b * t) ^ 12 := by
  have h1 : (4 : ℝ) ≤ a ^ 2 := by nlinarith only [ha]
  have h2 : (1 : ℝ) ≤ b ^ 9 := one_le_pow₀ hb
  have h3 : (3 : ℝ) ^ 10 ≤ t ^ 10 := pow_le_pow_left₀ (by norm_num) ht 10
  have h4 : (40400 : ℝ) ≤ a ^ 2 * b ^ 9 * t ^ 10 := by
    have : (4 : ℝ) * 1 * 3 ^ 10 ≤ a ^ 2 * b ^ 9 * t ^ 10 := by
      apply mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num) (by positivity)
    norm_num at this; linarith
  have e : (a * b * t) ^ 12 = (a ^ 10 * b ^ 3 * t ^ 2) * (a ^ 2 * b ^ 9 * t ^ 10) := by ring
  rw [e]
  have : 0 ≤ a ^ 10 * b ^ 3 * t ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h4 this
  linarith

section smallsec
variable {a b t N : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 3 ≤ t) (hN : N = a * b * t)
include ha hb ht hN

lemma N6 : 6 ≤ N := by
  have hab : 2 ≤ a * b := by nlinarith only [ha, hb]
  have : 2 * 3 ≤ a * b * t := mul_le_mul hab ht (by norm_num) (by positivity)
  rw [hN]; linarith

lemma EK : 2 * t / N ^ 12 * (101 / 5 * a ^ 8 * b ^ 2) ≤ 1 / (1000 * a * N) := by
  have hN6 := N6 ha hb ht hN
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := poly_main ha hb ht
  rw [← hN] at this
  have e : 2 * t * (101 / 5 * a ^ 8 * b ^ 2) * (1000 * a * N) = 40400 * (a ^ 10 * b ^ 3 * t ^ 2) := by
    rw [hN]; ring
  rw [e]; linarith

lemma le_EK {c : ℝ} (hc : c ≤ 101 / 5 * a ^ 8 * b ^ 2) : 2 * t / N ^ 12 * c ≤ 1 / (1000 * a * N) := by
  have hN6 := N6 ha hb ht hN
  have : 0 ≤ 2 * t / N ^ 12 := by have : 0 < t := by linarith
                                  positivity
  exact (mul_le_mul_of_nonneg_left hc this).trans (EK ha hb ht hN)

lemma K_ge : 1 ≤ 101 / 5 * a ^ 8 * b ^ 2 ∧ 5 * a ^ 4 * b ≤ 101 / 5 * a ^ 8 * b ^ 2 ∧
    101 / 25 * a ^ 4 * (5 * a ^ 4 * b) ≤ 101 / 5 * a ^ 8 * b ^ 2 ∧
    101 / 25 * a ^ 4 ≤ 101 / 5 * a ^ 8 * b ^ 2 ∧
    4 * a ^ 4 * b * (5 * a ^ 4 * b) ≤ 101 / 5 * a ^ 8 * b ^ 2 ∧
    4 * a ^ 4 * b ≤ 101 / 5 * a ^ 8 * b ^ 2 ∧ a ^ 4 * (5 * a ^ 4 * b) ≤ 101 / 5 * a ^ 8 * b ^ 2 := by
  have ha4 : 16 ≤ a ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ha 4; norm_num at this; linarith
  have ha8 : a ^ 8 = a ^ 4 * a ^ 4 := by ring
  have hb2 : b ≤ b ^ 2 := by nlinarith only [hb]
  have hb1 : 1 ≤ b ^ 2 := by nlinarith only [hb]
  have h44 : a ^ 4 ≤ a ^ 8 := by rw [ha8]; nlinarith only [ha4]
  have hab : a ^ 8 * b ≤ a ^ 8 * b ^ 2 := mul_le_mul_of_nonneg_left hb2 (by positivity)
  have ha8b : a ^ 8 ≤ a ^ 8 * b ^ 2 := le_mul_of_one_le_right (by positivity) hb1
  have h256 : 256 ≤ a ^ 8 := by rw [ha8]; nlinarith only [ha4]
  have hK1 : 256 ≤ a ^ 8 * b ^ 2 := le_trans h256 ha8b
  have hb0 : 0 ≤ b := by linarith
  have hab4 : a ^ 4 * b ≤ a ^ 8 * b := mul_le_mul_of_nonneg_right h44 hb0
  have hab4' : a ^ 4 ≤ a ^ 8 * b ^ 2 := h44.trans ha8b
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · have e : 101 / 25 * a ^ 4 * (5 * a ^ 4 * b) = 101 / 5 * (a ^ 8 * b) := by ring
    rw [e]; linarith
  · linarith
  · have e : 4 * a ^ 4 * b * (5 * a ^ 4 * b) = 20 * (a ^ 8 * b ^ 2) := by ring
    rw [e]; linarith
  · linarith
  · have e : a ^ 4 * (5 * a ^ 4 * b) = 5 * (a ^ 8 * b) := by ring
    rw [e]; linarith

end smallsec

lemma smalls_real {a b t N sb ε r Hs G : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 3 ≤ t)
    (hN : N = a * b * t) (hsb1 : 1 ≤ sb) (hsbb : sb ≤ b) (hε0 : 0 ≤ ε) (hε : ε ≤ 2 * t / N ^ 12)
    (hr0 : 0 ≤ r) (hr : r * sb ≤ 101 / 100) (hHs0 : 0 ≤ Hs) (hHs : Hs ≤ 4 * a ^ 4 * sb)
    (hG0 : 0 ≤ G) (hG : G ≤ 5 * a ^ 4 * sb) :
    ε ≤ 1 / (1000 * a * N) ∧ 1 / (1000 * a * N) ≤ 1 / 10 ^ 4 ∧ ε * G ≤ 1 / (1000 * a * N) ∧
    r * Hs * (ε * G) ≤ 1 / (1000 * a * N) ∧ r * Hs * ε ^ 2 ≤ 1 / (1000 * a * N) ∧
    Hs * (ε * G) ≤ 1 / (1000 * a * N) ∧ Hs * ε ^ 2 ≤ 1 / (1000 * a * N) ∧
    a ^ 4 * (ε * G) ≤ 1 / (1000 * a * N) := by
  have hN6 := N6 ha hb ht hN
  set E0 := 2 * t / N ^ 12 with hE0
  have hE00 : 0 ≤ E0 := by have : 0 < t := by linarith
                           positivity
  obtain ⟨K1, K2, K3, K4, K5, K6, K7⟩ := K_ge ha hb ht hN
  have L := fun c (hc : c ≤ 101 / 5 * a ^ 8 * b ^ 2) => le_EK ha hb ht hN hc
  have ha4 : 0 ≤ a ^ 4 := by positivity
  have hsb0 : 0 ≤ sb := by linarith
  have hrHs : r * Hs ≤ 101 / 25 * a ^ 4 := by
    have h1 : r * Hs ≤ r * (4 * a ^ 4 * sb) := mul_le_mul_of_nonneg_left hHs hr0
    have h2 : r * (4 * a ^ 4 * sb) = 4 * a ^ 4 * (r * sb) := by ring
    have h3 : 4 * a ^ 4 * (r * sb) ≤ 4 * a ^ 4 * (101 / 100) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    linarith
  have hrHs0 : 0 ≤ r * Hs := mul_nonneg hr0 hHs0
  have hGb : G ≤ 5 * a ^ 4 * b := hG.trans (mul_le_mul_of_nonneg_left hsbb (by positivity))
  have hHsb : Hs ≤ 4 * a ^ 4 * b := hHs.trans (mul_le_mul_of_nonneg_left hsbb (by positivity))
  have hεG : ε * G ≤ E0 * (5 * a ^ 4 * b) := mul_le_mul hε hGb hG0 hE00
  have hεG0 : 0 ≤ ε * G := mul_nonneg hε0 hG0
  have hε1 : ε ≤ 1 := by
    have := L 1 K1
    have : 1 / (1000 * a * N) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [ha, hN6]
    linarith
  have hε2 : ε ^ 2 ≤ E0 := by
    have := mul_le_mul hε1 hε hε0 zero_le_one
    nlinarith only [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := L 1 K1; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [ha, hN6]
  · have := L _ K2; linarith
  · have h1 : r * Hs * (ε * G) ≤ 101 / 25 * a ^ 4 * (E0 * (5 * a ^ 4 * b)) :=
      mul_le_mul hrHs hεG hεG0 (by positivity)
    have := L _ K3
    have e : 101 / 25 * a ^ 4 * (E0 * (5 * a ^ 4 * b)) = E0 * (101 / 25 * a ^ 4 * (5 * a ^ 4 * b)) := by ring
    linarith
  · have h2 : r * Hs * ε ^ 2 ≤ 101 / 25 * a ^ 4 * E0 := mul_le_mul hrHs hε2 (sq_nonneg _) (by positivity)
    have := L _ K4
    have e : 101 / 25 * a ^ 4 * E0 = E0 * (101 / 25 * a ^ 4) := by ring
    linarith
  · have h1 : Hs * (ε * G) ≤ 4 * a ^ 4 * b * (E0 * (5 * a ^ 4 * b)) :=
      mul_le_mul hHsb hεG hεG0 (by positivity)
    have := L _ K5
    have e : 4 * a ^ 4 * b * (E0 * (5 * a ^ 4 * b)) = E0 * (4 * a ^ 4 * b * (5 * a ^ 4 * b)) := by ring
    linarith
  · have h2 : Hs * ε ^ 2 ≤ 4 * a ^ 4 * b * E0 := mul_le_mul hHsb hε2 (sq_nonneg _) (by positivity)
    have := L _ K6
    have e : 4 * a ^ 4 * b * E0 = E0 * (4 * a ^ 4 * b) := by ring
    linarith
  · have h1 : a ^ 4 * (ε * G) ≤ a ^ 4 * (E0 * (5 * a ^ 4 * b)) := mul_le_mul_of_nonneg_left hεG ha4
    have := L _ K7
    have e : a ^ 4 * (E0 * (5 * a ^ 4 * b)) = E0 * (a ^ 4 * (5 * a ^ 4 * b)) := by ring
    linarith


section gen
variable (v : Candidate p)

noncomputable def sψv : ℝ := Real.sin (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) -
  Real.cos (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)
noncomputable def cψv : ℝ := Real.cos (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) +
  Real.sin (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)
noncomputable def Hsv : ℝ := 1 / (sψv p v * Real.sin p.beta)
noncomputable def Gv : ℝ := Hsv p v / Real.sqrt p.b + Real.sqrt p.b * ((p.a : ℝ) ^ 2 / Δv p v)

lemma inner_rotp (x u w : E p.d) (s : ℝ) :
    inner ℝ x (rotp p.alpha s u w) = Real.cos (2 * s * p.alpha) * inner ℝ x w -
      Real.sin (2 * s * p.alpha) * inner ℝ x u := by
  unfold rotp; rw [inner_add_right, inner_smul_right, inner_smul_right]; ring

lemma Vt_abs (y : E p.d) (i : Fin p.a) (j₀ : Fin p.b)
    (h : ∀ j, j ≠ j₀ → inner ℝ y (localEP p i j) = 0) (j : Fin p.b) :
    |Vt p y i j| ≤ (Real.sqrt (p.b : ℝ)) * |Qq p y i| := by
  obtain ⟨hoff, hj0, -, -⟩ := Vt_formula p y i j₀ h
  have hb : (Real.sqrt (p.b : ℝ)) ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsb := sqrtb_pos p
  have hb1 := b_ge' p
  by_cases hj : j = j₀
  · rw [hj, hj0, abs_mul, abs_div, abs_of_pos hsb, abs_of_nonneg (by linarith)]
    rw [mul_div_assoc', div_le_iff₀ hsb]
    have := mul_le_mul_of_nonneg_right (show ((p.b : ℝ) - 1) ≤ (Real.sqrt (p.b : ℝ)) * (Real.sqrt (p.b : ℝ)) by nlinarith only [hb])
      (abs_nonneg (Qq p y i))
    linarith
  · rw [hoff j hj, abs_neg, abs_div, abs_of_pos hsb, div_le_iff₀ hsb]
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (Real.sqrt (p.b : ℝ)) * (Real.sqrt (p.b : ℝ)) by nlinarith only [hb, hb1])
      (abs_nonneg (Qq p y i))
    linarith

variable (hlt : v.1.1.1.1 < v.1.2.1.1)
include hlt

lemma Δ_ge : 1 ≤ Δv p v := by
  unfold Δv
  have : (v.1.1.1.1.val : ℝ) + 1 ≤ v.1.2.1.1.val := by exact_mod_cast hlt
  linarith

lemma sψ_pos : 0 < sψv p v := by
  have h := spsi_ge p v.1.1.1.1 v.1.2.1.1 hlt
  have : 0 < ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) / (p.a : ℝ) ^ 2 := by
    have := Δ_ge p v hlt; unfold Δv at this; have := a_pos' p; positivity
  unfold sψv; linarith

lemma sψ_a : 1 ≤ sψv p v * ((p.a : ℝ) ^ 2 / Δv p v) := by
  have h := spsi_ge p v.1.1.1.1 v.1.2.1.1 hlt
  have hΔ := Δ_ge p v hlt
  have ha := a_pos' p
  have e : ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) / (p.a : ℝ) ^ 2 * ((p.a : ℝ) ^ 2 / Δv p v) = 1 := by
    unfold Δv at hΔ ⊢; field_simp
  rw [← e]; apply mul_le_mul_of_nonneg_right h; positivity

lemma Hs_le : Hsv p v ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) / Δv p v := by
  have hs := sψ_pos p v hlt
  have hsa := sψ_a p v hlt
  have hΔ := Δ_ge p v hlt
  have ha := a_pos' p
  have hsb := sqrtb_pos p
  unfold Hsv; rw [sβ, div_le_div_iff₀ (by positivity) (by linarith)]
  have e : 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) * (sψv p v * (1 / (4 * (p.a : ℝ) ^ 2 * (Real.sqrt (p.b : ℝ))))) =
      sψv p v * ((p.a : ℝ) ^ 2 / Δv p v) * Δv p v := by field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right hsa (by linarith : (0:ℝ) ≤ Δv p v)
  linarith

lemma Hs_pos : 0 < Hsv p v := by
  unfold Hsv; have := sψ_pos p v hlt; have := sβ_pos p; positivity

lemma G_le : Gv p v ≤ 5 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := by
  have hΔ := Δ_ge p v hlt
  have ha : (1 : ℝ) ≤ p.a := by exact_mod_cast p.a_pos
  have hsb1 : 1 ≤ (Real.sqrt (p.b : ℝ)) := by rw [Real.one_le_sqrt]; exact b_ge' p
  have hH := Hs_le p v hlt
  unfold Gv
  have h1 : Hsv p v / (Real.sqrt (p.b : ℝ)) ≤ 4 * (p.a : ℝ) ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) / Δv p v ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := div_le_self (by positivity) hΔ
    linarith
  have h2 : (Real.sqrt (p.b : ℝ)) * ((p.a : ℝ) ^ 2 / Δv p v) ≤ (Real.sqrt (p.b : ℝ)) * (p.a : ℝ) ^ 4 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : (p.a : ℝ) ^ 2 / Δv p v ≤ (p.a : ℝ) ^ 2 := div_le_self (by positivity) hΔ
    have : (p.a : ℝ) ^ 2 ≤ (p.a : ℝ) ^ 4 := pow_le_pow_right₀ ha (by norm_num)
    linarith
  have : 4 * (p.a : ℝ) ^ 4 ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := le_mul_of_one_le_right (by positivity) hsb1
  have : (Real.sqrt (p.b : ℝ)) * (p.a : ℝ) ^ 4 = (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) := by ring
  linarith

lemma G_pos : 0 ≤ Gv p v := by
  unfold Gv; have := Hs_pos p v hlt; have := Δ_ge p v hlt; have := sqrtb_pos p; positivity

end gen
section gen2
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) (y : E p.d) (δ₁ δ₂ T : ℝ)
  (hg : GenSys p v y δ₁ δ₂ T)

include hg in
lemma gs_E1 : Real.cos (φ1 p v) * (Real.sqrt (p.b : ℝ)) * Qq p y v.1.1.1.1 - Real.sin (φ1 p v) * inner ℝ y (localE p v.1.1.1.1 v.1.1.1.2) = δ₁ := by
  obtain ⟨g1, -, g3, -, -⟩ := hg
  obtain ⟨-, -, hLP, -⟩ := Vt_formula p y v.1.1.1.1 v.1.1.1.2 g3
  rw [inner_rotp, hLP] at g1
  unfold φ1; linarith

include hg in
lemma gs_E2 : Real.cos (φ2 p v) * (Real.sqrt (p.b : ℝ)) * Qq p (y - T • axis p) v.1.2.1.1 -
    Real.sin (φ2 p v) * inner ℝ (y - T • axis p) (localE p v.1.2.1.1 v.1.2.1.2) = δ₂ - (Real.sqrt (p.b : ℝ)) * Real.cos p.beta * T := by
  obtain ⟨-, g2, -, g4, -⟩ := hg
  obtain ⟨-, -, hLP, -⟩ := Vt_formula p (y - T • axis p) v.1.2.1.1 v.1.2.1.2 g4
  rw [inner_rotp, hLP] at g2
  unfold φ2; linarith

include hg hlt in
lemma gs_E4 : 4 * Δv p v * (ζ p y - T / 2) = -p.r * ((mq p y v.1.1.1.1 + mq p y v.1.2.1.1) +
    ((Real.cos (φ1 p v) - 1) * inner ℝ y (localE p v.1.1.1.1 v.1.1.1.2) + Real.sin (φ1 p v) * (Real.sqrt (p.b : ℝ)) * Qq p y v.1.1.1.1 +
     (Real.cos (φ2 p v) - 1) * inner ℝ (y - T • axis p) (localE p v.1.2.1.1 v.1.2.1.2) +
     Real.sin (φ2 p v) * (Real.sqrt (p.b : ℝ)) * Qq p (y - T • axis p) v.1.2.1.1) / (Real.sqrt (p.b : ℝ))) := by
  obtain ⟨-, -, g3, g4, g5⟩ := hg
  obtain ⟨-, -, hLP1, -⟩ := Vt_formula p y v.1.1.1.1 v.1.1.1.2 g3
  obtain ⟨-, -, hLP2, -⟩ := Vt_formula p (y - T • axis p) v.1.2.1.1 v.1.2.1.2 g4
  have hS1 : ∀ j, j ≠ v.1.1.1.2 → stateValue p (targetStates p v v.1.1.1.1 j) = 0 := fun j hj => by
    rw [ts1 p v hlt, if_neg hj, stateValue_zero]
  have hS2 : ∀ j, j ≠ v.1.2.1.2 → stateValue p (targetStates p v v.1.2.1.1 j) = 0 := fun j hj => by
    rw [ts2 p v hlt, if_neg hj, stateValue_zero]
  have e1 := inner_rot_sum p y v.1.1.1.1 v.1.1.1.2 (targetStates p v v.1.1.1.1) hS1
  have e2 := inner_rot_sum p (y - T • axis p) v.1.2.1.1 v.1.2.1.2 (targetStates p v v.1.2.1.1) hS2
  rw [ts1 p v hlt, if_pos rfl, hLP1] at e1
  rw [ts2 p v hlt, if_pos rfl, hLP2, (shift_quant p y v.1.2.1.1 T).2.2.1] at e2
  unfold W1 at g5; unfold W2 at g5
  rw [e1, e2] at g5
  rw [g5]; unfold φ1 φ2
  have := (sqrtb_pos p).ne'
  field_simp
  ring

end gen2
section gen3
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) (y : E p.d) (δ₁ δ₂ T : ℝ)
  (hT : 0 ≤ T) (hg : GenSys p v y δ₁ δ₂ T)

/-- `P`-coordinates of the mean part. -/
noncomputable def Pc (i : Fin p.a) : ℝ :=
  Real.sin (p.theta i) * Xc p y + Real.cos (p.theta i) * Yc p y

lemma m1_id : sψv p v * mq p y v.1.1.1.1 = Pc p y v.1.2.1.1 - cψv p v * Pc p y v.1.1.1.1 := by
  have h₁ := Real.sin_sq_add_cos_sq (p.theta v.1.1.1.1)
  unfold sψv cψv mq Pc
  linear_combination (Real.sin (p.theta v.1.2.1.1) * Xc p y + Real.cos (p.theta v.1.2.1.1) * Yc p y) * h₁

lemma m2_id : sψv p v * mq p y v.1.2.1.1 = cψv p v * Pc p y v.1.2.1.1 - Pc p y v.1.1.1.1 := by
  have h₂ := Real.sin_sq_add_cos_sq (p.theta v.1.2.1.1)
  unfold sψv cψv mq Pc
  linear_combination (-(Real.sin (p.theta v.1.1.1.1) * Xc p y + Real.cos (p.theta v.1.1.1.1) * Yc p y)) * h₂

lemma Ut1_id (j : Fin p.b) : sψv p v * Ut p y v.1.1.1.1 j = cψv p v * Vt p y v.1.1.1.1 j - Vt p y v.1.2.1.1 j := by
  unfold sψv cψv Ut Vt
  exact I1 _ _ _ _ _ _ (Real.sin_sq_add_cos_sq _)

lemma Ut2_id (j : Fin p.b) : sψv p v * Ut p y v.1.2.1.1 j = Vt p y v.1.1.1.1 j - cψv p v * Vt p y v.1.2.1.1 j := by
  unfold sψv cψv Ut Vt
  exact I2 _ _ _ _ _ _ (Real.sin_sq_add_cos_sq _)

lemma Q1_id : Real.sin p.beta * Pc p y v.1.1.1.1 =
    Qq p y v.1.1.1.1 - Real.cos p.beta * (ζ p y - T / 2) - Real.cos p.beta * (T / 2) := by
  unfold Qq Pc; ring

lemma Q2_id : Real.sin p.beta * Pc p y v.1.2.1.1 =
    Qq p (y - T • axis p) v.1.2.1.1 - Real.cos p.beta * (ζ p y - T / 2) + Real.cos p.beta * (T / 2) := by
  rw [(shift_quant p y v.1.2.1.1 T).2.2.2]; unfold Qq Pc; ring

lemma abs_comb {c A B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : |c * A - B| ≤ |A| + |B| ∧ |A - c * B| ≤ |A| + |B| := by
  have h1 : |c * A| ≤ |A| := by rw [abs_mul, abs_of_nonneg hc0]; nlinarith [abs_nonneg A]
  have h2 : |c * B| ≤ |B| := by rw [abs_mul, abs_of_nonneg hc0]; nlinarith [abs_nonneg B]
  exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩

include hlt hT hg

lemma gs_U1 : |inner ℝ y (localE p v.1.1.1.1 v.1.1.1.2)| ≤ Gv p v *
    (2 * (|Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2|) + T) := by
  obtain ⟨-, -, g3, g4, -⟩ := hg
  have hc0 : 0 ≤ cψv p v := cpsi_nonneg p v.1.1.1.1 v.1.2.1.1
  have hc1 : cψv p v ≤ 1 := cpsi_le_one p v.1.1.1.1 v.1.2.1.1
  refine U_real (sψ_pos p v hlt) (sψ_a p v hlt) (sβ_pos p) (sqrtb_pos p) hT rfl rfl
    (V₁ := Vt p y v.1.1.1.1 v.1.1.1.2) (V₂ := Vt p y v.1.2.1.1 v.1.1.1.2) (P₁ := Pc p y v.1.1.1.1) (P₂ := Pc p y v.1.2.1.1)
    (Ut := Ut p y v.1.1.1.1 v.1.1.1.2) (m := mq p y v.1.1.1.1) ?_ (Vt_abs p y v.1.1.1.1 v.1.1.1.2 g3 v.1.1.1.2) ?_ ?_ ?_ ?_ (inner_LE p y v.1.1.1.1 v.1.1.1.2)
  · rw [Ut1_id]; exact (abs_comb hc0 hc1).1
  · rw [← (shift_quant p y v.1.2.1.1 T).1 v.1.1.1.2]; exact Vt_abs p _ v.1.2.1.1 v.1.2.1.2 g4 v.1.1.1.2
  · rw [m1_id]; have := (abs_comb (A := Pc p y v.1.2.1.1) (B := Pc p y v.1.1.1.1) hc0 hc1).2; linarith
  · exact P_bound (sβ_pos p) (cβ_nonneg p) (Real.cos_le_one _) hT (Or.inl (Q1_id p v y T))
  · exact P_bound (sβ_pos p) (cβ_nonneg p) (Real.cos_le_one _) hT (Or.inr (Q2_id p v y T))

lemma gs_U2 : |inner ℝ (y - T • axis p) (localE p v.1.2.1.1 v.1.2.1.2)| ≤ Gv p v *
    (2 * (|Qq p y v.1.1.1.1| + |Qq p (y - T • axis p) v.1.2.1.1| + |ζ p y - T / 2|) + T) := by
  obtain ⟨-, -, g3, g4, -⟩ := hg
  have hc0 : 0 ≤ cψv p v := cpsi_nonneg p v.1.1.1.1 v.1.2.1.1
  have hc1 : cψv p v ≤ 1 := cpsi_le_one p v.1.1.1.1 v.1.2.1.1
  obtain ⟨hV, hU, hm, -⟩ := shift_quant p y v.1.2.1.1 T
  refine U_real (sψ_pos p v hlt) (sψ_a p v hlt) (sβ_pos p) (sqrtb_pos p) hT rfl rfl
    (V₁ := Vt p y v.1.1.1.1 v.1.2.1.2) (V₂ := Vt p y v.1.2.1.1 v.1.2.1.2) (P₁ := Pc p y v.1.1.1.1) (P₂ := Pc p y v.1.2.1.1)
    (Ut := Ut p y v.1.2.1.1 v.1.2.1.2) (m := mq p y v.1.2.1.1) ?_ (Vt_abs p y v.1.1.1.1 v.1.1.1.2 g3 v.1.2.1.2) ?_ ?_ ?_ ?_ ?_
  · rw [Ut2_id]; exact (abs_comb hc0 hc1).2
  · rw [← hV v.1.2.1.2]; exact Vt_abs p _ v.1.2.1.1 v.1.2.1.2 g4 v.1.2.1.2
  · rw [m2_id]; have := (abs_comb (A := Pc p y v.1.2.1.1) (B := Pc p y v.1.1.1.1) hc0 hc1).1; linarith
  · exact P_bound (sβ_pos p) (cβ_nonneg p) (Real.cos_le_one _) hT (Or.inl (Q1_id p v y T))
  · exact P_bound (sβ_pos p) (cβ_nonneg p) (Real.cos_le_one _) hT (Or.inr (Q2_id p v y T))
  · rw [inner_LE, hU, hm]

lemma gs_M : |mq p y v.1.1.1.1 + mq p y v.1.2.1.1| ≤ 2 * Hsv p v *
    |Qq p y v.1.1.1.1 - Qq p (y - T • axis p) v.1.2.1.1 - Real.cos p.beta * T| := by
  refine M_real (sψ_pos p v hlt) (sβ_pos p) (cψ := cψv p v) (cpsi_nonneg p v.1.1.1.1 v.1.2.1.1) (cpsi_le_one p v.1.1.1.1 v.1.2.1.1) rfl
    (P₁ := Pc p y v.1.1.1.1) (P₂ := Pc p y v.1.2.1.1) ?_ ?_
  · rw [mul_add, m1_id, m2_id]; ring
  · rw [mul_sub, Q1_id p v y T, Q2_id p v y T]; ring

end gen3
section assemble
variable (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1)

noncomputable def εv : ℝ := ((p.t : ℝ) - 1) * p.alpha
noncomputable def κv : ℝ := 1 / (1000 * (p.a : ℝ) * p.N)

lemma eps_le : εv p ≤ 2 * (p.t : ℝ) / (p.N : ℝ) ^ 12 := by
  obtain ⟨h0, -⟩ := alpha_spec p
  have := alpha_le p
  have ht := t_ge' p
  unfold εv
  calc ((p.t : ℝ) - 1) * p.alpha ≤ (p.t : ℝ) * (2 / (p.N : ℝ) ^ 12) :=
        mul_le_mul (by linarith) this h0.le (by linarith)
    _ = _ := by ring

lemma eps_nonneg : 0 ≤ εv p := by
  obtain ⟨h0, -⟩ := alpha_spec p; unfold εv; have := t_ge' p
  exact mul_nonneg (by linarith) h0.le

lemma phi_facts (φ : ℝ) (s : Fin p.t) (hφ : φ = 2 * stateValue p s * p.alpha) :
    |Real.sin φ| ≤ εv p ∧ 1 - εv p ^ 2 / 2 ≤ Real.cos φ ∧ Real.cos φ ≤ 1 := by
  have h := phi_le p s
  rw [← hφ] at h
  refine ⟨Real.abs_sin_le_abs.trans h, ?_, Real.cos_le_one _⟩
  have h2 : φ ^ 2 ≤ εv p ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have := @Real.one_sub_sq_div_two_le_cos φ
  linarith

include hlt in
lemma smalls :
    εv p ≤ κv p ∧ κv p ≤ 1 / 10 ^ 4 ∧ εv p * Gv p v ≤ κv p ∧
    p.r * Hsv p v * (εv p * Gv p v) ≤ κv p ∧ p.r * Hsv p v * εv p ^ 2 ≤ κv p ∧
    Hsv p v * (εv p * Gv p v) ≤ κv p ∧ Hsv p v * εv p ^ 2 ≤ κv p ∧
    (p.a : ℝ) ^ 4 * (εv p * Gv p v) ≤ κv p := by
  have hsb1 : 1 ≤ (Real.sqrt (p.b : ℝ)) := by rw [Real.one_le_sqrt]; exact b_ge' p
  have hsbb : (Real.sqrt (p.b : ℝ)) ≤ (p.b : ℝ) := by
    have hb : (Real.sqrt (p.b : ℝ)) ^ 2 = p.b := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith only [hb, hsb1]
  obtain ⟨-, -, -, -, -, hr0⟩ := alpha_spec p
  have hHs : Hsv p v ≤ 4 * (p.a : ℝ) ^ 4 * (Real.sqrt (p.b : ℝ)) :=
    (Hs_le p v hlt).trans (div_le_self (by have := a_pos' p; have := sqrtb_pos p; positivity) (Δ_ge p v hlt))
  exact smalls_real (two_le_a p v.1.1.1.1 v.1.2.1.1 hlt) (b_ge' p) (t_ge' p) (N_eq p) hsb1 hsbb (eps_nonneg p)
    (eps_le p) hr0.le (r_bound p) (Hs_pos p v hlt).le hHs (G_pos p v hlt) (G_le p v hlt)

include hlt in
theorem gen_hyp (y : E p.d) (δ₁ δ₂ T : ℝ) (hT : 0 ≤ T) (hg : GenSys p v y δ₁ δ₂ T) :
    KMeansL17Core.Hyp (Real.sqrt (p.b : ℝ)) (εv p) (κv p) p.r (Δv p v) T (Real.cos p.beta)
      (Real.cos (φ1 p v)) (Real.cos (φ2 p v)) (Real.sin (φ1 p v)) (Real.sin (φ2 p v))
      (Qq p y v.1.1.1.1) (Qq p (y - T • axis p) v.1.2.1.1) (ζ p y - T / 2)
      (inner ℝ y (localE p v.1.1.1.1 v.1.1.1.2)) (inner ℝ (y - T • axis p) (localE p v.1.2.1.1 v.1.2.1.2))
      (mq p y v.1.1.1.1 + mq p y v.1.2.1.1) (Gv p v) (Hsv p v) δ₁ δ₂ := by
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := smalls p v hlt
  obtain ⟨-, -, -, -, -, hr0⟩ := alpha_spec p
  obtain ⟨hs1, hc1, hc1'⟩ := phi_facts p (φ1 p v) v.1.1.2 rfl
  obtain ⟨hs2, hc2, hc2'⟩ := phi_facts p (φ2 p v) v.1.2.2 rfl
  exact {
    hsb := by rw [Real.one_le_sqrt]; exact b_ge' p
    hΔ := Δ_ge p v hlt
    hT := hT
    hcβ0 := cβ_nonneg p
    hcβ1 := Real.cos_le_one _
    hr0 := hr0.le
    hr := r_bound p
    hε0 := eps_nonneg p
    hεκ := k1
    hκ := k2
    hs₁ := hs1
    hs₂ := hs2
    hc₁ := hc1
    hc₂ := hc2
    hc₁' := hc1'
    hc₂' := hc2'
    hG := G_pos p v hlt
    hHs := (Hs_pos p v hlt).le
    hk1 := k3
    hk2 := k4
    hk3 := k5
    hU₁ := gs_U1 p v hlt y δ₁ δ₂ T hT hg
    hU₂ := gs_U2 p v hlt y δ₁ δ₂ T hT hg
    hM := gs_M p v hlt y δ₁ δ₂ T hT hg
    E1 := gs_E1 p v y δ₁ δ₂ T hg
    E2 := gs_E2 p v y δ₁ δ₂ T hg
    E4 := gs_E4 p v hlt y δ₁ δ₂ T hg }

end assemble
end KMeansL17


namespace KMeansL17
lemma Qq_eq (p : Parameters) (x : E p.d) (i : Fin p.a) : Qq p x i = inner ℝ x (localBarP p i) := by
  rw [x_localBarP]; rfl
end KMeansL17


theorem solution (p : Parameters) (v : Candidate p) (y : E p.d) (δ₁ δ₂ T : ℝ)
    (hlt : v.1.1.1.1 < v.1.2.1.1) (hT : 0 ≤ T)
    (g1 : inner ℝ y (rotp p.alpha (stateValue p v.1.1.2) (localE p v.1.1.1.1 v.1.1.1.2)
      (localEP p v.1.1.1.1 v.1.1.1.2)) = δ₁)
    (g2 : inner ℝ (y - T • axis p) (rotp p.alpha (stateValue p v.1.2.2) (localE p v.1.2.1.1 v.1.2.1.2)
      (localEP p v.1.2.1.1 v.1.2.1.2)) = δ₂ - Real.sqrt p.b * Real.cos p.beta * T)
    (g3 : ∀ j, j ≠ v.1.1.1.2 → inner ℝ y (localEP p v.1.1.1.1 j) = 0)
    (g4 : ∀ j, j ≠ v.1.2.1.2 → inner ℝ (y - T • axis p) (localEP p v.1.2.1.1 j) = 0)
    (g5 : 4 * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val) * (inner ℝ y (axis p) - T / 2) =
      -(p.r / Real.sqrt p.b) *
        (inner ℝ y (∑ j, rot p.alpha (stateValue p (targetStates p v v.1.1.1.1 j))
            (localE p v.1.1.1.1 j) (localEP p v.1.1.1.1 j)) +
         inner ℝ (y - T • axis p) (∑ j, rot p.alpha (stateValue p (targetStates p v v.1.2.1.1 j))
            (localE p v.1.2.1.1 j) (localEP p v.1.2.1.1 j)))) :
    let Δ : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
    let sb : ℝ := Real.sqrt p.b
    let Hs : ℝ := 1 / ((Real.sin (p.theta v.1.2.1.1) * Real.cos (p.theta v.1.1.1.1) -
      Real.cos (p.theta v.1.2.1.1) * Real.sin (p.theta v.1.1.1.1)) * Real.sin p.beta)
    let G : ℝ := Hs / sb + sb * ((p.a : ℝ) ^ 2 / Δ)
    let ε : ℝ := ((p.t : ℝ) - 1) * p.alpha
    let κ : ℝ := 1 / (1000 * (p.a : ℝ) * p.N)
    let q₁ : ℝ := inner ℝ y (localBarP p v.1.1.1.1)
    let q₂ : ℝ := inner ℝ (y - T • axis p) (localBarP p v.1.2.1.1)
    let ω : ℝ := inner ℝ y (axis p) - T / 2
    (|q₁| + |q₂| + |ω| ≤ 3 * T + (4 + 2 * (p.r * Hs)) * (|δ₁| + |δ₂|) ∧
    |ω| ≤ p.r * Hs * (1 + ε ^ 2) * (|δ₁| + |δ₂|) / (2 * Δ * sb) +
      3 * κ * (2 * (|q₁| + |q₂| + |ω|) + T) ∧
    |q₁| ≤ 2 * (|δ₁| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₂| ≤ T * (1 + ε ^ 2) + 2 * (|δ₂| + κ * (2 * (|q₁| + |q₂| + |ω|) + T)) ∧
    |q₁ - q₂ - Real.cos p.beta * T| ≤
      (1 + ε ^ 2) * (|δ₁| + |δ₂| + 2 * (ε * G * (2 * (|q₁| + |q₂| + |ω|) + T))) / sb + T * ε ^ 2) ∧
    (ε ≤ κ ∧ κ ≤ 1 / 10 ^ 4 ∧ ε * G ≤ κ ∧ p.r * Hs * (ε * G) ≤ κ ∧ p.r * Hs * ε ^ 2 ≤ κ ∧
      Hs * (ε * G) ≤ κ ∧ Hs * ε ^ 2 ≤ κ ∧ (p.a : ℝ) ^ 4 * (ε * G) ≤ κ) := by
  intro Δ sb Hs G ε κ q₁ q₂ ω
  have hg : KMeansL17.GenSys p v y δ₁ δ₂ T := ⟨g1, g2, g3, g4, g5⟩
  have H := KMeansL17.gen_hyp p v hlt y δ₁ δ₂ T hT hg
  have e1 : KMeansL17.Qq p y v.1.1.1.1 = q₁ := KMeansL17.Qq_eq p y _
  have e2 : KMeansL17.Qq p (y - T • axis p) v.1.2.1.1 = q₂ := KMeansL17.Qq_eq p _ _
  have c1 := KMeansL17Core.C1 H
  have c2 := KMeansL17Core.C2 H
  have c3 := KMeansL17Core.C3 H
  have c4 := KMeansL17Core.C4 H
  have c5 := KMeansL17Core.C5 H
  rw [e1, e2] at c1 c2 c3 c4 c5
  exact ⟨⟨c1, c2, c3, c4, c5⟩, KMeansL17.smalls p v hlt⟩
