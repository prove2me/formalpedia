-- Prove2me | solution 1 for PolynomialPSM.cds_communication_328791035
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:39:44.823532+00:00
-- url     : https://prove2.me/submissions/00ec1731-9d27-4dae-9e71-66a18b1fb884

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

/- Adapted from Kevin Bogner’s four-phase proof of 3.288
https://prove2.me/theorems/662ede07-bc6b-5b10-ba8b-d4e8d9fb9474
Changes include new phase lengths, field mixtures, continuation rate, packing
and inverse margins, integral block counts, and resulting cost bounds. -/

/-!
# Perfect classical conditional disclosure at exponent 3.28791035

The theorem solution uses the campaign definitions for Boolean secrets,
balanced inputs and total communication. The four-phase pulse protocol
proves an arbitrary-row theorem first. The exact compiler also bounds the
size of the shared fair tape. The final conversion only changes the bit
representation and the form of the resource bound.

This AI-assisted formalization builds on the earlier shared-tree,
sampling and exact-correction arguments of Dmitry Grinko, and the CDS
formalization of Kevin Bogner and Philip Verduyn Lunel.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2048

/- Disclosure.Means -/
section Part

/-!
# Uniform means on finite sets

We use densities relative to uniform measures. The resampling identity
lets us average the randomness for one group of slots before comparing
two output laws.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped BigOperators Classical

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem avg_ext {f g : I → ℝ} (h : ∀ i, f i = g i) :
    (𝔼 i, f i) = 𝔼 i, g i :=
  expect_congr rfl fun i _ => h i

theorem avg_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    (𝔼 i, f i) ≤ 𝔼 i, g i :=
  expect_le_expect fun i _ => h i

theorem avg_bound [Nonempty I] {c : ℝ} {f : I → ℝ} (h : ∀ i, f i ≤ c) :
    (𝔼 i, f i) ≤ c := by
  simpa only [Fintype.expect_const] using avg_le (g := fun _ => c) h

theorem abs_avg (f : I → ℝ) : |𝔼 i, f i| ≤ 𝔼 i, |f i| := by
  rw [abs_le]
  exact ⟨neg_le.mp (by rw [← expect_neg_distrib]; exact avg_le fun _ => neg_le_abs _),
    avg_le fun _ => le_abs_self _⟩

theorem avg_product (f : I × J → ℝ) :
    (𝔼 a, f a) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset I) (univ : Finset J) f

theorem avg_pi {X : I → Type} [∀ i, Fintype (X i)] [DecidableEq I]
    (f : (i : I) → X i → ℝ) :
    (𝔼 x : (i : I) → X i, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum]

theorem avg_coords [DecidableEq I] (f : I → A → ℝ) :
    (𝔼 x : I → A, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a :=
  avg_pi (X := fun _ => A) f

theorem resample {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    [DecidableEq I] (j : I) (f : ((i : I) → X i) → ℝ) :
    (𝔼 x : (i : I) → X i, 𝔼 a, f (Function.update x j a)) = 𝔼 x, f x := by
  let e : (((i : I) → X i) × X j) ≃ (((i : I) → X i) × X j) := {
    toFun := fun p => (Function.update p.1 j p.2, p.1 j)
    invFun := fun p => (Function.update p.1 j p.2, p.1 j)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  simpa only [avg_product, Fintype.expect_const] using
    Fintype.expect_equiv e (fun p => f (Function.update p.1 j p.2))
      (fun p => f p.1) (fun _ => rfl)

theorem resample_const [DecidableEq I] [Nonempty A] (j : I) (f : (I → A) → ℝ) :
    (𝔼 x : I → A, 𝔼 a, f (Function.update x j a)) = 𝔼 x, f x :=
  resample (X := fun _ => A) j f

theorem avg_shift [AddGroup A] (a : A) (f : A → ℝ) :
    (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem avg_shift_left [AddGroup A] (a : A) (f : A → ℝ) :
    (𝔼 x, f (a + x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ => rfl

/-- A pointwise form of the second moment bound, also valid at a zero
of the reference density. -/
theorem point_chi {u v t : ℝ} (hv : 0 ≤ v) (hz : v = 0 → u = 0) :
    2*t*|u-v| ≤ u^2 / v - 2*u + (1+t^2)*v := by
  rcases hv.eq_or_lt with h|h
  · simp [← h, hz h.symm]
  rw [← sub_le_iff_le_add, le_sub_iff_add_le, le_div_iff₀ h]
  nlinarith [sq_abs (u-v), sq_nonneg (|u-v| - t*v)]

theorem chi_bound [Nonempty I] {u v : I → ℝ} {t : ℝ}
    (ht : 0 < t) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, v i = 0 → u i = 0)
    (hu1 : (𝔼 i, u i) = 1) (hv1 : (𝔼 i, v i) = 1)
    (h : (𝔼 i, (u i)^2 / v i) ≤ 1 + t^2) :
    (𝔼 i, |u i - v i|) ≤ t := by
  have hh := avg_le (fun i => point_chi (t := t) (hv i) (hz i))
  rw [← mul_expect, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    ← mul_expect, hu1, hv1] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) ht)
  nlinarith

theorem power_small {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ)
    (h : (m:ℝ) * u ≤ t / 2) : (1 + u)^m ≤ 1 + t := by
  have hh : (1 + u)^m ≤ Real.exp (m * u) := by
    rw [add_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) m
  have hmu : 0 ≤ (m : ℝ) * u := by positivity
  have hx : (m : ℝ) * u < 1 := by linarith
  refine hh.trans ((Real.exp_bound_div_one_sub_of_interval hmu hx).trans ?_)
  rw [div_le_iff₀ (by linarith : 0 < 1 - (m:ℝ)*u)]
  nlinarith [mul_le_mul_of_nonneg_right h ht]

end Disclosure

end

end Part

/- Disclosure.Batch -/
section Part

/-!
# Replacing independent samples by a few seeds

Slots in the same batch share a uniform seed. We bound all batches at once.
The second moment compares two independent seed vectors. Each batch incurs
a factor greater than one only if the two seeds for that batch coincide.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I G U R : Type} [Fintype I] [Fintype G] [Fintype U] [Fintype R]
  [DecidableEq G] [DecidableEq U] [DecidableEq I] [Nonempty U] [Nonempty R]

/-- The expected cost of a seed coincidence. -/
theorem one_bucket (b : ℕ) {l C : ℝ} (hl : 0 ≤ l) (hc : b*l ≤ C) (u : U) :
    (𝔼 v, (if u = v then 1+l else 1)^b) ≤ 1 + Real.exp C / Fintype.card U := by
  calc
    _ ≤ 𝔼 v : U, ((1 : ℝ) + (if u = v then Real.exp C else 0)) := by
      apply avg_le
      intro v
      split
      · have hb : (1+l)^b ≤ Real.exp C := by
          refine le_trans ?_ (Real.exp_le_exp.mpr hc)
          rw [Real.exp_nat_mul, add_comm]
          exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
        linarith
      · simp
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const]
      simp only [Fintype.expect_eq_sum_div_card, sum_ite_eq, mem_univ, ite_true]

omit [DecidableEq I] in
theorem coincidences (bucket : I → G) {l C e : ℝ} (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => bucket i = g).card : ℝ) * l ≤ C)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : (Fintype.card G : ℝ) * (Real.exp C / Fintype.card U) ≤ e/2)
    (u : G → U) :
    (𝔼 v : G → U, ∏ i : I, if u (bucket i) = v (bucket i) then 1+l else 1) ≤ 1 + e := by
  let b (g : G) := (univ.filter fun i : I => bucket i = g).card
  have regroup (v : G → U) :
      (∏ i : I, if u (bucket i) = v (bucket i) then 1+l else 1) =
        ∏ g : G, (if u g = v g then 1+l else 1)^b g := by
    rw [← prod_fiberwise univ bucket]
    refine prod_congr rfl fun g _ => ?_
    unfold b
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp_rw [regroup]
  rw [avg_coords (fun g v => (if u g = v then 1+l else 1)^b g)]
  refine le_trans ?_ (power_small (by positivity) he he' _ hs)
  rw [← card_univ (α := G), ← prod_const]
  refine prod_le_prod ?_ (fun g _ => one_bucket (b g) hl (hc g) (u g))
  intro g _
  apply expect_nonneg
  intro v _
  split <;> positivity

def compressed (bucket : I → G) (f : R → U → ℝ) (x : I → R) : ℝ :=
  𝔼 u : G → U, ∏ i, f (x i) (u (bucket i))

omit [Nonempty U] [Nonempty R] [DecidableEq U] in
theorem second_moment (bucket : I → G) (f : R → U → ℝ) (b : R → ℝ) :
    (𝔼 x : I → R, compressed bucket f x ^ 2 / ∏ i, b (x i)) =
    𝔼 u : G → U, 𝔼 v : G → U, ∏ i, 𝔼 x : R,
      f x (u (bucket i)) * f x (v (bucket i)) / b x := by
  simp only [compressed, pow_two, Fintype.expect_mul_expect, expect_div,
    ← prod_mul_distrib, ← prod_div_distrib]
  rw [expect_comm]
  apply avg_ext
  intro u
  rw [expect_comm]
  exact avg_ext fun v => avg_coords (fun i x =>
    f x (u (bucket i)) * f x (v (bucket i)) / b x)

theorem batch_compare (bucket : I → G) (f : R → U → ℝ) (b : R → ℝ)
    (hf : ∀ x u, 0 ≤ f x u) (hb : ∀ x, 0 ≤ b x)
    (hsupp : ∀ x, b x = 0 → ∀ u, f x u = 0)
    (hm : ∀ u, (𝔼 x, f x u) = 1) (hm' : (𝔼 x, b x) = 1)
    {l C t : ℝ} (hl : 0 ≤ l)
    (hh : ∀ u v, (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1+l else 1)
    (hc : ∀ g, ((univ.filter fun i => bucket i = g).card : ℝ) * l ≤ C)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hs : (Fintype.card G : ℝ) * (Real.exp C / Fintype.card U) ≤ t^2/2) :
    (𝔼 x : I → R, |compressed bucket f x - ∏ i, b (x i)|) ≤ t := by
  apply chi_bound ht (fun x => prod_nonneg fun _ _ => hb _)
  · intro x hx
    obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hx
    exact expect_eq_zero fun u _ => prod_eq_zero hi (hsupp _ he _)
  · unfold compressed
    rw [expect_comm]
    have h (u : G → U) : (𝔼 x : I → R, ∏ i, f (x i) (u (bucket i))) = 1 := by
      rw [avg_coords (fun i x => f x (u (bucket i)))]
      simp only [hm, prod_const_one]
    simp only [h, Fintype.expect_const]
  · rw [avg_coords (fun _ x => b x)]
    simp only [hm', prod_const_one]
  rw [second_moment]
  refine avg_bound fun u => le_trans ?_
    (coincidences bucket hl hc (sq_nonneg t) (by nlinarith) hs u)
  exact avg_le fun v => prod_le_prod
    (fun _ _ => expect_nonneg fun x _ => div_nonneg (mul_nonneg (hf _ _) (hf _ _)) (hb x))
    (fun _ _ => hh _ _)

end Disclosure

end

end Part

/- Disclosure.Affine -/
section Part

/-!
# Affine ticket generation

At each location the slots in a batch read the same seed. Independent
affine functions in the different slots turn it into local tickets.
Two distinct values of the seed give independent tickets over the random
choice of one affine function.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

abbrev F := ZMod 2
abbrev Bits (k : ℕ) := Fin k → F
abbrev Seed (k : ℕ) := Fin k → Bool
abbrev Gen (k t : ℕ) := Bits t × (Fin k → Bits t)

variable {k t : ℕ}

theorem card_bits (a : ℕ) : Fintype.card (Bits a) = 2^a := by
  simp [Bits, F, ZMod.card]

theorem card_seed (a : ℕ) : Fintype.card (Seed a) = 2^a := by
  simp [Seed]

theorem zcases (z : F) : z = 0 ∨ z = 1 := by revert z; decide

theorem zadd (z : F) : z + z = 0 := by revert z; decide

theorem zsub (z w : F) : z - w = z + w := by revert z w; decide

def ticket (p : Gen k t) (u : Seed k) : Bits t :=
  p.1 + ∑ i, if u i then p.2 i else 0

theorem ticket_add (p p' : Gen k t) (u : Seed k) :
    ticket (p+p') u = ticket p u + ticket p' u := by
  simp only [ticket, Prod.fst_add, Prod.snd_add, Pi.add_apply, ite_add_zero, sum_add_distrib]
  abel

theorem ticket_uniform (u : Seed k) (f : Bits t → ℝ) :
    (𝔼 p : Gen k t, f (ticket p u)) = 𝔼 a, f a := by
  rw [avg_product, expect_comm]
  simp only [ticket, avg_shift, Fintype.expect_const]

theorem ticket_pair_shift (u v : Seed k) (h : u ≠ v) (a b : Bits t) :
    ∃ p : Gen k t, ticket p u = a ∧ ticket p v = b := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by
    by_contra! h'
    exact h (funext h')
  let p (x y : Bits t) : Gen k t := (x, fun j => if i = j then y-x else 0)
  have he (x y : Bits t) (w : Seed k) :
      ticket (p x y) w = if w i then y else x := by
    unfold ticket
    rw [sum_eq_single i]
    · cases hw : w i <;> simp [p]
    · intro j _ hj
      simp [p, Ne.symm hj]
    · simp
  cases hu : u i <;> cases hv : v i <;> simp_all only [ne_eq, not_true_eq_false, Bool.false_eq_true,
      Bool.true_eq_false, not_false_eq_true]
  · exact ⟨p a b, by simp [he,hu], by simp [he,hv]⟩
  · exact ⟨p b a, by simp [he,hu], by simp [he,hv]⟩

theorem ticket_independent (u v : Seed k) (h : u ≠ v) (f : Bits t → Bits t → ℝ) :
    (𝔼 p : Gen k t, f (ticket p u) (ticket p v)) = 𝔼 a, 𝔼 b, f a b := by
  have shift (a b : Bits t) :
      (𝔼 p : Gen k t, f (ticket p u + a) (ticket p v + b)) =
        𝔼 p : Gen k t, f (ticket p u) (ticket p v) := by
    obtain ⟨r,r1,r2⟩ := ticket_pair_shift u v h a b
    simpa only [ticket_add, r1, r2] using avg_shift r (fun p => f (ticket p u) (ticket p v))
  calc
    _ = 𝔼 a, 𝔼 b, 𝔼 p : Gen k t, f (ticket p u + a) (ticket p v + b) := by
      simp only [shift, Fintype.expect_const]
    _ = 𝔼 a, 𝔼 b, f a b := by
      simp_rw [expect_comm (univ : Finset (Bits t)) (univ : Finset (Gen k t))]
      simp only [avg_shift_left]
      apply (avg_ext (g := fun _ => 𝔼 a, 𝔼 b, f a b) _).trans (Fintype.expect_const _)
      intro p
      exact avg_shift_left (ticket p u) (fun a => 𝔼 b, f a b)

end Disclosure

end

end Part

/- Disclosure.Channel -/
section Part

/-!
# A batch comparison for one local choice

An independent environment z describes the tickets at other locations.
Averaging a local ticket gives the reference distribution. Random affine
functions allow the comparison to use a second moment averaged over z.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I G Z W A B : Type} [Fintype I] [Fintype G] [Fintype Z] [Fintype W]
  [Fintype A] [Fintype B] [DecidableEq I]

theorem avg_pairs (f : (I → A × B) → ℝ) :
    (𝔼 x, f x) = 𝔼 a : I → A, 𝔼 b : I → B, f (fun i => (a i,b i)) := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)
  rw [← Fintype.expect_equiv e.symm (fun p => f (fun i => (p.1 i,p.2 i))) f (fun _ => rfl)]
  exact avg_product _

/-- A channel with a uniform auxiliary input. -/
structure Channel (Z W : Type) [Fintype Z] [Fintype W] (t : ℕ) (l : ℝ) where
  a : Z → Bits t → W → ℝ
  b : Z → W → ℝ
  nn : ∀ z u w, 0 ≤ a z u w
  norm : ∀ z u, (𝔼 w, a z u w) = 1
  eq : ∀ z w, (𝔼 u, a z u w) = b z w
  variance : (𝔼 z, 𝔼 w, 𝔼 u, (a z u w - b z w)^2 / b z w) ≤ l

namespace Channel
variable {k t : ℕ} {l C ε : ℝ} (p : Channel Z W t l)

theorem b_nn (z : Z) (w : W) : 0 ≤ p.b z w := by
  rw [← p.eq]
  exact expect_nonneg fun _ _ => p.nn _ _ _

theorem b_norm (z : Z) : (𝔼 w, p.b z w) = 1 := by
  simp_rw [← p.eq]
  rw [expect_comm]
  simp only [p.norm, Fintype.expect_const]

theorem vanishes (z : Z) (w : W) (h : p.b z w = 0) (u : Bits t) :
    p.a z u w = 0 := by
  rw [← p.eq] at h
  exact (expect_eq_zero_iff_of_nonneg (fun _ _ => p.nn z _ w)).mp h u (mem_univ _)

theorem moment_identity (z : Z) (w : W) :
    (𝔼 u, p.a z u w * p.a z u w / p.b z w) =
    (𝔼 u, (p.a z u w - p.b z w)^2 / p.b z w) + p.b z w := by
  by_cases h : p.b z w = 0
  · simp [h]
  rw [← expect_div, ← expect_div, div_add' _ _ _ h]
  simp_rw [sub_sq, pow_two, expect_add_distrib, expect_sub_distrib,
    ← expect_mul, ← mul_expect, Fintype.expect_const, p.eq]
  ring

variable [Nonempty Z] [Nonempty W]

omit [Nonempty W] in
theorem cross (u v : Seed k) :
    (𝔼 z : Z, 𝔼 w : W, 𝔼 r : Gen k t,
      p.a z (ticket r u) w * p.a z (ticket r v) w / p.b z w) ≤
      if u = v then 1+l else 1 := by
  split
  next h =>
    subst v
    have unif (z : Z) (w : W) := ticket_uniform u (fun a => p.a z a w * p.a z a w / p.b z w)
    simp_rw [unif]
    simp_rw [p.moment_identity, expect_add_distrib, p.b_norm, Fintype.expect_const]
    linarith [p.variance]
  next h =>
    have hh (z : Z) (w : W) :
        (𝔼 r : Gen k t, p.a z (ticket r u) w * p.a z (ticket r v) w / p.b z w) =
          p.b z w := by
      rw [ticket_independent u v h (fun a b => p.a z a w * p.a z b w / p.b z w)]
      simp_rw [← expect_div, ← Fintype.expect_mul_expect (fun a => p.a z a w)
        (fun b => p.a z b w), p.eq]
      by_cases hz : p.b z w = 0
      · simp [hz]
      · field_simp
    simp only [hh, p.b_norm, Fintype.expect_const, le_refl]

theorem compare [DecidableEq G] (bucket : I → G) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => bucket i = g).card : ℝ) * l ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hs : (Fintype.card G : ℝ) * (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2) :
    (𝔼 z : I → Z, 𝔼 w : I → W, 𝔼 r : I → Gen k t,
       |(𝔼 u : G → Seed k, ∏ i, p.a (z i) (ticket (r i) (u (bucket i))) (w i)) -
          ∏ i, p.b (z i) (w i)|) ≤ ε := by
  let f (x : Z × W × Gen k t) (u : Seed k) := p.a x.1 (ticket x.2.2 u) x.2.1
  let b (x : Z × W × Gen k t) := p.b x.1 x.2.1
  have fm (u : Seed k) : (𝔼 x, f x u) = 1 := by
    simp only [f, avg_product (I := Z), avg_product (I := W)]
    refine (avg_ext (g := fun _ => 1) ?_).trans (Fintype.expect_const _)
    intro z
    rw [expect_comm]
    simp only [p.norm, Fintype.expect_const]
  have bm : (𝔼 x, b x) = 1 := by
    simp only [avg_product, b, Fintype.expect_const, p.b_norm]
  have mm (u v : Seed k) :
      (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1+l else 1 := by
    simp only [avg_product (I := Z), avg_product (I := W), f, b]
    exact p.cross u v
  have H := batch_compare bucket f b (fun _ _ => p.nn _ _ _) (fun _ => p.b_nn _ _)
    (fun x hx u => p.vanishes x.1 x.2.1 hx _) fm bm hl mm hc he he' hs
  rw [avg_pairs] at H
  simp_rw [avg_pairs (I := I) (A := W) (B := Gen k t)] at H
  exact H

end Channel
end Disclosure

end

end Part

/- Disclosure.Design -/
section Part

/-!
# Random affine designs for all locations

The environment in the channel estimate consists of all the slots'
tickets away from one location. For fixed seeds the random design
produces a uniform array of tickets. We can replace the design at a
single location independently after removing that ticket from the
environment.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

abbrev Design (J I : Type) (k t : ℕ) := J → I → Gen k t

/-- Each slot is assigned to one batch at every location. -/
structure Batches (J I : Type) where
  groups : J → ℕ
  bucket : (j : J) → I → Fin (groups j)

namespace Batches
variable {J I W : Type} {k t : ℕ}

abbrev Seeds (b : Batches J I) (k : ℕ) := (j : J) → Fin (b.groups j) → Seed k

def draw (b : Batches J I) (p : Design J I k t) (u : b.Seeds k) (i : I) (j : J) :
    Bits t := ticket (p j i) (u j (b.bucket j i))

variable [DecidableEq J] [DecidableEq I] [Fintype J] [Fintype I] (b : Batches J I)

theorem draw_uniform (u : b.Seeds k) (f : (I → J → Bits t) → ℝ) :
    (𝔼 p, f (b.draw p u)) = 𝔼 z, f z := by
  have inv (z : I → J → Bits t) :
      (𝔼 p, f (b.draw p u + z)) = 𝔼 p, f (b.draw p u) := by
    let r : Design J I k t := fun j i => (z i j,0)
    have h (p : Design J I k t) : b.draw (p + r) u = b.draw p u + z := by
      funext i j
      simp only [draw, Pi.add_apply, ticket_add]
      simp [r, ticket]
    simpa only [h] using avg_shift r (fun p => f (b.draw p u))
  calc
    _ = 𝔼 z, 𝔼 p, f (b.draw p u + z) := by simp only [inv, Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [avg_shift_left, Fintype.expect_const]

variable [Fintype W]

/-- Joint density when every batch uses a single seed. -/
def joint (a : (J → Bits t) → W → ℝ) (p : Design J I k t) (w : I → W) : ℝ :=
  𝔼 u : b.Seeds k, ∏ i, a (b.draw p u i) (w i)

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem draw_update (p : Design J I k t) (u : b.Seeds k) (j : J)
    (v : Fin (b.groups j) → Seed k) (i : I) :
    b.draw p (Function.update u j v) i =
      Function.update (b.draw p u i) j (ticket (p j i) (v (b.bucket j i))) := by
  ext j'
  by_cases h : j' = j
  · subst j'; simp [draw]
  · simp [draw, h]

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem draw_replace (p : Design J I k t) (u : b.Seeds k) (j : J)
    (r : I → Gen k t) (i : I) :
    b.draw (Function.update p j r) u i =
      Function.update (b.draw p u i) j (ticket (r i) (u j (b.bucket j i))) := by
  ext j'
  by_cases h : j' = j
  · subst j'; simp [draw]
  · simp [draw, h]

/-- After averaging the current seed, the discrepancy is a function
of the other tickets and the current design only. -/
def delta (j : J) (a c : (J → Bits t) → W → ℝ)
    (z : I → J → Bits t) (w : I → W) (r : I → Gen k t) : ℝ :=
  (𝔼 v : Fin (b.groups j) → Seed k, ∏ i,
    a (Function.update (z i) j (ticket (r i) (v (b.bucket j i)))) (w i)) -
      ∏ i, c (z i) (w i)

omit [Fintype W] [DecidableEq I] in
theorem joint_sub (j : J) (a c : (J → Bits t) → W → ℝ) (p : Design J I k t) (w : I → W) :
    b.joint a p w - b.joint c p w =
      𝔼 u : b.Seeds k, b.delta j a c (b.draw p u) w (p j) := by
  unfold joint
  rw [← resample (X := fun j => Fin (b.groups j) → Seed k) j
      (fun u => ∏ i, a (b.draw p u i) (w i)), ← expect_sub_distrib]
  simp only [delta, b.draw_update]

omit [Fintype W] [DecidableEq I] [Fintype J] in
theorem delta_update (j : J) (a c : (J → Bits t) → W → ℝ)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w)
    (p : Design J I k t) (w : I → W) (u : b.Seeds k) (r : I → Gen k t) :
    b.delta j a c (b.draw (Function.update p j r) u) w (Function.update p j r j) =
    b.delta j a c (b.draw p u) w r := by
  simp only [delta, b.draw_replace, Function.update_self, Function.update_idem, hc]

omit [Fintype W] in
theorem fresh (j : J) (a c : (J → Bits t) → W → ℝ)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w) (u : b.Seeds k) (w : I → W) :
    (𝔼 p : Design J I k t, |b.delta j a c (b.draw p u) w (p j)|) =
      𝔼 z : I → J → Bits t, 𝔼 r : I → Gen k t, |b.delta j a c z w r| := by
  rw [← resample_const j (fun p : Design J I k t => |b.delta j a c (b.draw p u) w (p j)|)]
  simp_rw [b.delta_update j a c hc]
  exact b.draw_uniform u fun z => 𝔼 r : I → Gen k t, |b.delta j a c z w r|

theorem step [Nonempty W] (j : J) (a c : (J → Bits t) → W → ℝ)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w)
    (e : ℝ)
    (h : (𝔼 z : I → J → Bits t, 𝔼 w, 𝔼 r : I → Gen k t, |b.delta j a c z w r|) ≤ e) :
    (𝔼 p : Design J I k t, 𝔼 w, |b.joint a p w - b.joint c p w|) ≤ e := by
  simp_rw [b.joint_sub j a c]
  refine le_trans (avg_le fun p => avg_le fun w => abs_avg _) ?_
  rw [expect_comm]
  simp_rw [expect_comm (univ : Finset (Design J I k t)) (univ : Finset (b.Seeds k))]
  rw [expect_comm]
  apply avg_bound
  intro u
  simp_rw [b.fresh j a c hc u]
  rw [expect_comm]
  exact h

end Batches
end Disclosure

end

end Part

/- Disclosure.Hybrid -/
section Part

/-!
# The complete comparison

We average the independent choices at the shallower locations first.
At every step the second moment hypothesis is on a single slot. The
bound is uniform over the order used between locations of equal depth.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {J I W : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype W] {k t : ℕ}

def mix (f : (J → Bits t) → W → ℝ) (E : Finset J)
    (z : J → Bits t) (w : W) : ℝ :=
  𝔼 b : J → Bits t, f (fun i => if i ∈ E then b i else z i) w

omit [Fintype W] in
theorem mix_stable (f : (J → Bits t) → W → ℝ) (E : Finset J) (j : J)
    (z : J → Bits t) (l : Bits t) (w : W) :
    mix f (insert j E) (Function.update z j l) w = mix f (insert j E) z w := by
  apply avg_ext
  intro b
  congr 2
  funext i
  by_cases h : i = j <;> simp [h]

omit [Fintype W] in
theorem mix_insert (f : (J → Bits t) → W → ℝ) (E : Finset J) (j : J)
    (hj : j ∉ E) (z : J → Bits t) (w : W) :
    (𝔼 l, mix f E (Function.update z j l) w) = mix f (insert j E) z w := by
  unfold mix
  rw [expect_comm, ← resample_const j (fun b : J → Bits t =>
    f (fun i => if i ∈ insert j E then b i else z i) w)]
  refine avg_ext fun b => avg_ext fun l => ?_
  congr 2
  funext i
  by_cases h : i = j <;> simp [h, hj]

def oneStep (f : (J → Bits t) → W → ℝ) (E : Finset J) (j : J) : ℝ :=
  𝔼 z, 𝔼 w, (mix f E z w - mix f (insert j E) z w)^2 / mix f (insert j E) z w

def localChannel (f : (J → Bits t) → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (E : Finset J) (j : J) (hj : j ∉ E) {l : ℝ} (h : oneStep f E j ≤ l) :
    Channel (J → Bits t) W t l where
  a z a := mix f E (Function.update z j a)
  b := mix f (insert j E)
  nn := fun _ _ _ => expect_nonneg fun _ _ => hn _ _
  norm := by
    intro z a
    unfold mix
    rw [expect_comm]
    simp only [hm, Fintype.expect_const]
  eq := mix_insert f E j hj
  variance := by
    unfold oneStep at h
    rw [← resample_const j (fun z : J → Bits t =>
      𝔼 w, (mix f E z w - mix f (insert j E) z w)^2 / mix f (insert j E) z w)] at h
    simp_rw [mix_stable, expect_comm (univ : Finset (Bits t)) (univ : Finset W)] at h
    exact h

theorem telescope (height : J → ℕ) {g : Finset J → ℝ} {e : ℝ}
    (empty : g ∅ = 0)
    (step : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
      g (insert j E) ≤ g E + e) :
    g univ ≤ Fintype.card J * e := by
  have all (E : Finset J) (hE : ∀ j ∈ E, ∀ i, height i < height j → i ∈ E) :
      g E ≤ E.card * e := by
    induction E using Finset.strongInductionOn with
    | _ E ih =>
      rcases E.eq_empty_or_nonempty with h|h
      · simp [h, empty]
      obtain ⟨j,hj,hmax⟩ := E.exists_max_image height h
      have h' (l) (hl : l ∈ E) (i) (hi : height i < height l) : i ∈ E.erase j :=
        mem_erase.mpr ⟨fun he => (not_lt.mpr (hmax l hl)) (he ▸ hi), hE l hl i hi⟩
      have lo := ih (E.erase j) (erase_ssubset hj)
        (fun l hl => h' l (mem_of_mem_erase hl))
      have up := step (E.erase j) j (notMem_erase j E) (h' j hj)
      rw [insert_erase hj] at up
      have hcard : (E.card : ℝ) = (E.erase j).card + 1 := by
        exact_mod_cast (card_erase_add_one hj).symm
      rw [hcard, add_mul, one_mul]
      exact up.trans (add_le_add_left lo _)
  simpa only [card_univ] using all univ fun _ _ i _ => mem_univ i

/-- Average L1 error over designs. The comparison applies to arbitrary
finite output alphabets. -/
theorem hybrid [Nonempty W] (b : Batches J I) (height : J → ℕ)
    (f : (J → Bits t) → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hv : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) → oneStep f E j ≤ l j)
    {C ε : ℝ} (hc : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l j ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hs : ∀ j, (b.groups j : ℝ) * (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2) :
    (𝔼 p : Design J I k t, 𝔼 w,
      |b.joint f p w - ∏ i : I, 𝔼 z, f z (w i)|) ≤ Fintype.card J * ε := by
  let g (E : Finset J) := 𝔼 p : Design J I k t, 𝔼 w,
      |b.joint f p w - b.joint (mix f E) p w|
  have empty : g ∅ = 0 := by
    have h : mix f ∅ = f := by funext z w; simp [mix]
    simp [g, h]
  have step (E : Finset J) (j : J) (hj : j ∉ E)
      (hsml : ∀ i, height i < height j → i ∈ E) :
      g (insert j E) ≤ g E + ε := by
    let h := localChannel f hn hm E j hj (hv E j hj hsml)
    have hsj : (Fintype.card (Fin (b.groups j)) : ℝ) *
        (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2 := by simpa using hs j
    have step' := b.step j (mix f E) (mix f (insert j E)) (mix_stable f E j)
      ε (h.compare (b.bucket j) (hl j) (hc j) he he' hsj)
    refine le_trans ?_ (add_le_add_right step' (g E))
    unfold g
    simp_rw [← expect_add_distrib]
    exact avg_le fun _ => avg_le fun _ => abs_sub_le _ _ _
  have full (p : Design J I k t) (w : I → W) :
      b.joint (mix f univ) p w = ∏ i : I, 𝔼 z, f z (w i) := by
    simp [Batches.joint, mix]
  have all := telescope height empty step
  unfold g at all
  simp_rw [full] at all
  exact all

end Disclosure

end

end Part

/- Tree.Defs -/
section Part

/-! # Words, group locations and local decisions for the five-way tree -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

abbrev Bit := ZMod 2
abbrev Branch := Fin 5
abbrev Segment := Fin 10 → Bit
abbrev Leaf := Fin 31 → Bit
abbrev Ticket := Fin 26 → Bit
abbrev Choice := Branch → Option (Fin 10)

/-- A local ticket gives either the five decisions in an internal group
or the stop in a final chain. The code need only access these two functions. -/
structure Plan where
  branch : Ticket → Choice
  leaf : Ticket → Fin 32

/-- Only the nonterminal bits are free. The incoming parity determines
the last bit of a final chain. -/
noncomputable def Word : ℕ → Type
  | 0 => Leaf
  | d + 1 => Branch → Segment × Word d

/-- Group locations in the suffix, with the root at depth zero. -/
noncomputable def Node : ℕ → Type
  | 0 => Unit
  | d + 1 => Option (Branch × Node d)

noncomputable instance instWordFintype : ∀ d : ℕ, Fintype (Word d)
  | 0 => inferInstanceAs (Fintype Leaf)
  | d + 1 =>
    letI := instWordFintype d
    inferInstanceAs (Fintype (Branch → Segment × Word d))

noncomputable instance instWordDecidableEq : ∀ d : ℕ, DecidableEq (Word d)
  | 0 => inferInstanceAs (DecidableEq Leaf)
  | d + 1 =>
    letI := instWordDecidableEq d
    inferInstanceAs (DecidableEq (Branch → Segment × Word d))

noncomputable instance instWordGroup : ∀ d : ℕ, AddCommGroup (Word d)
  | 0 => inferInstanceAs (AddCommGroup Leaf)
  | d + 1 =>
    letI := instWordGroup d
    inferInstanceAs (AddCommGroup (Branch → Segment × Word d))

instance instWordInhabited (d : ℕ) : Inhabited (Word d) := ⟨0⟩

noncomputable instance instNodeFintype : ∀ d : ℕ, Fintype (Node d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 =>
    letI := instNodeFintype d
    inferInstanceAs (Fintype (Option (Branch × Node d)))

noncomputable instance instNodeDecidableEq : ∀ d : ℕ, DecidableEq (Node d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 =>
    letI := instNodeDecidableEq d
    inferInstanceAs (DecidableEq (Option (Branch × Node d)))

def root : ∀ d : ℕ, Node d
  | 0 => ()
  | _ + 1 => none

instance instNodeInhabited (d : ℕ) : Inhabited (Node d) := ⟨root d⟩

/-- Add one common prefix bit. -/
abbrev Full (d : ℕ) := Bit × Word d

abbrev Draw (d : ℕ) := Node d → Ticket

def child {d : ℕ} (D : Draw (d + 1)) (i : Branch) : Draw d :=
  fun u => D (some (i, u))

noncomputable def depth : {d : ℕ} → Node d → ℕ
  | 0, _ => 0
  | _ + 1, none => 0
  | _ + 1, some (_, u) => depth u + 1

/-- The terminal value is fixed by the path parity. -/
def leafBit (θ : Bit) (w : Leaf) : Fin 32 → Bit :=
  Fin.lastCases (θ - ∑ i, w i) w

/-- A zero path on a suffix with zero incoming parity. -/
noncomputable def suffixHit : {d : ℕ} → Word d → Prop
  | 0, w => w = 0
  | d + 1, w => ∃ i : Branch, (w i).1 = 0 ∧ suffixHit (d := d) (w i).2

def hit {d : ℕ} (w : Full d) : Prop := w.1 = 0 ∧ suffixHit w.2

/-- Density of a stop at a specified bit. -/
def stop (b : Bit) : ℝ := if b = 1 then 2 else 0

def through (c : Choice) : Finset Branch := univ.filter fun i => c i = none

/-- Target probability of the specified subset, before selecting stops. -/
def q : ℕ → ℝ
  | 0 => 930749736 / 1000000000
  | 1 => 12330000 / 1000000000
  | 2 => 741000 / 1000000000
  | 3 => 18750 / 1000000000
  | 4 => 550 / 1000000000
  | _ => 14 / 1000000000

def tickets : ℕ → ℕ
  | 0 => 27900000
  | 1 => 3320000
  | 2 => 1795000
  | 3 => 409300
  | 4 => 108200
  | _ => 24864

def ratio (k : ℕ) : ℝ := q k / ((tickets k : ℝ) / 2 ^ 26)
def β : ℝ := 19 / 25
def τ : ℝ := 1 / 32

/-- On each path require its first stop to have a mismatch. -/
noncomputable def suffix (P : Plan) : {d : ℕ} → Bit → Draw d → Word d → ℝ
  | 0, θ, D, w => stop (leafBit θ w (P.leaf (D ())))
  | d + 1, θ, D, w =>
    ∏ i : Branch, match P.branch (D none) i with
      | none => suffix P (d := d) (θ - ∑ j, (w i).1 j) (child D i) (w i).2
      | some j => stop ((w i).1 j)

/-- Number of coordinates constrained by the first stops. -/
noncomputable def count (P : Plan) : {d : ℕ} → Draw d → ℕ
  | 0, _ => 1
  | d + 1, D =>
    let J := through (P.branch (D none))
    (5 - J.card) + ∑ i ∈ J, count P (d := d) (child D i)

/-- Likelihood ratio of target and proposal cuts. -/
noncomputable def weight (P : Plan) : {d : ℕ} → Draw d → ℝ
  | 0, _ => 1
  | d + 1, D =>
    let J := through (P.branch (D none))
    ratio J.card * ∏ i ∈ J, weight P (d := d) (child D i)

/-- Sum of inverse depth discounts over visited groups. -/
noncomputable def charge (P : Plan) : {d : ℕ} → Draw d → ℝ
  | 0, _ => 1
  | d + 1, D =>
    1 + (∑ i ∈ through (P.branch (D none)), charge P (d := d) (child D i)) / β

/-- Probability of skipping the common prefix and using the suffix cut. -/
def skipProb (P : Plan) {d : ℕ} (D : Draw d) : ℝ :=
  τ * weight P D / charge P D

/-- Density against the uniform free mismatches, conditional on all local
tickets and averaged over the additional prefix decision. -/
def density (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Full d) : ℝ :=
  (1 - skipProb P D) * stop w.1 + skipProb P D * suffix P (θ - w.1) D w.2

def partialAvg (P : Plan) {d : ℕ} (θ : Bit) (E : Finset (Node d))
    (D : Draw d) (w : Full d) : ℝ :=
  𝔼 b : Draw d, density P θ (fun i => if i ∈ E then b i else D i) w

/-- The probability properties needed by the protocol and by its
comparison with independent decisions. -/
structure Bounds (P : Plan) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  skipProb_range : ∀ {d : ℕ} (D : Draw d), skipProb P D ∈ Set.Icc (0 : ℝ) 1
  thin : ∀ {d : ℕ} (D : Draw d), skipProb P D ^ 2 * 2 ^ count P D ≤ 1
  suffix_nonneg : ∀ {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d), 0 ≤ suffix P θ D w
  suffix_mem : ∀ {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d),
    suffix P θ D w = 0 ∨ suffix P θ D w = 2 ^ count P D
  suffix_avg : ∀ {d : ℕ} (θ : Bit) (D : Draw d), (𝔼 w, suffix P θ D w) = 1
  nonneg : ∀ {d : ℕ} (θ : Bit) (D : Draw d) (w : Full d), 0 ≤ density P θ D w
  avg : ∀ {d : ℕ} (θ : Bit) (D : Draw d), (𝔼 w, density P θ D w) = 1
  no_hit : ∀ {d : ℕ} (D : Draw d) (w : Full d), hit w → density P 0 D w = 0
  hit_prob : ∀ d : ℕ, (5 / 1024 : ℝ) ^ d / C ≤
    𝔼 w : Full d, @ite ℝ (hit w) (Classical.propDecidable _) 1 0
  pos : ∀ {d : ℕ} (w : Full d), 0 < 𝔼 D, density P 1 D w
  inverse : ∀ d : ℕ, (𝔼 w : Full d, (𝔼 D, density P 1 D w)⁻¹) ≤ C
  variance : ∀ {d : ℕ} (θ : Bit) (i : Node d) (E : Finset (Node d)),
    i ∉ E → (∀ j : Node d, depth j < depth i → j ∈ E) →
    (𝔼 D : Draw d, 𝔼 w : Full d,
      (partialAvg P θ E D w - partialAvg P θ (insert i E) D w) ^ 2 /
        partialAvg P θ (insert i E) D w) ≤ C / 5120 ^ depth i

end Tree

end

end Part

/- Disclosure.Pulses -/
section Part

/-!
# Independent pulses

At secret one each slot independently becomes a pulse with probability r.
At secret zero every slot is a background. On a false input the second
moment grows quadratically with r. On a true input the probability of
hitting an all-zero path grows linearly with r.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I W J : Type} [Fintype W] [Nonempty W] [Fintype I] [DecidableEq I]
  {t d : ℕ} {r C : ℝ} {P : Tree.Plan}

def blend (r x : ℝ) : ℝ := r + (1-r)*x

@[simp] theorem blend_zero (x : ℝ) : blend 0 x = x := by simp [blend]
@[simp] theorem blend_one (r : ℝ) : blend r 1 = 1 := by simp [blend]

theorem blend_nn (hr : r ∈ Set.Icc (0:ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ blend r x := add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) hx)

theorem blend_avg (r : ℝ) (f : W → ℝ) :
    (𝔼 w, blend r (f w)) = blend r (𝔼 w, f w) := by
  simp only [blend, expect_add_distrib, Fintype.expect_const, ← mul_expect]

theorem blend_identity (r : ℝ) {a : ℝ} (ha : 0 < a) :
    blend r a ^ 2 / a = a + 2*r*(1-a) + r^2*(a⁻¹ + a - 2) := by
  unfold blend
  field_simp
  ring

theorem independent_private (f : W → ℝ) (hf : ∀ w, 0 < f w)
    (hm : (𝔼 w, f w) = 1) (hi : (𝔼 w, (f w)⁻¹) ≤ C)
    (hC : 0 ≤ C) (hr : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → W, |(∏ i, blend r (f (w i))) - ∏ i, f (w i)|) ≤ 1/5000 := by
  have step : (𝔼 w, blend r (f w) ^ 2 / f w) ≤ 1 + r^2 * C := by
    simp_rw [fun w => blend_identity r (hf w)]
    simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib,
      Fintype.expect_const, hm]
    nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg r)]
  apply chi_bound (by norm_num) (fun w => prod_nonneg fun _ _ => (hf _).le)
  · intro w hw
    exact ((prod_pos (fun i (_ : i ∈ (univ : Finset I)) => hf (w i))).ne' hw).elim
  · rw [avg_coords (fun (_ : I) w => blend r (f w))]
    simp only [blend_avg, hm, blend_one, prod_const_one]
  · rw [avg_coords (fun (_ : I) w => f w)]
    simp only [hm, prod_const_one]
  simp only [← prod_pow, ← prod_div_distrib]
  rw [avg_coords (fun (_ : I) w => blend r (f w)^2 / f w), prod_const, card_univ]
  exact (pow_le_pow_left₀ (expect_nonneg fun w _ => div_nonneg (sq_nonneg _) (hf w).le)
    step _).trans (power_small (by positivity) (by norm_num) (by norm_num) _ hr)

theorem variance_blend {a b : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ b) (hz : b = 0 → a = 0) :
    (blend r a - blend r b)^2 / blend r b ≤ (a-b)^2 / b := by
  rcases hb.eq_or_lt with h|h
  · simp [← h, hz h.symm]
  have hpos : 0 < blend r b := by
    have := hr.1
    have := sub_nonneg.mpr hr.2
    rcases hr.1.eq_or_lt with rfl|h'
    · simpa using h
    · unfold blend; positivity
  have hle : (1-r)^2*b ≤ blend r b := by
    unfold blend
    nlinarith [hr.1, mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) h.le]
  rw [div_le_div_iff₀ hpos h]
  calc
    _ = (a-b)^2 * ((1-r)^2 * b) := by unfold blend; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)

omit [Nonempty W] in
theorem oneStep_blend [Fintype J] [DecidableEq J] (hr : r ∈ Set.Icc (0:ℝ) 1)
    (f : (J → Bits t) → W → ℝ) (hn : ∀ z w, 0 ≤ f z w)
    (E : Finset J) (j : J) (hj : j ∉ E) :
    oneStep (fun z w => blend r (f z w)) E j ≤ oneStep f E j := by
  have h (S : Finset J) (z : J → Bits t) (w : W) :
      mix (fun z w => blend r (f z w)) S z w = blend r (mix f S z w) :=
    blend_avg r _
  unfold oneStep
  simp_rw [h]
  refine avg_le fun z => avg_le fun w => variance_blend hr
    (expect_nonneg fun _ _ => hn _ _) ?_
  intro hc
  rw [← mix_insert f E j hj] at hc
  have ha (l : Bits t) (_ : l ∈ univ) : 0 ≤ mix f E (Function.update z j l) w :=
    expect_nonneg fun _ _ => hn _ _
  simpa only [Function.update_eq_self] using
    (expect_eq_zero_iff_of_nonneg ha).mp hc (z j) (mem_univ _)

def alarm (w : I → Tree.Full d) : F := if ∃ i, Tree.hit (w i) then 1 else 0

def pulseRate (r : ℝ) (s : F) : ℝ := if s = 0 then 0 else r

def signal (P : Tree.Plan) (r : ℝ) (θ : F) (z : Tree.Draw d) (w : Tree.Full d) : ℝ :=
  blend r (Tree.density P θ z w)

theorem signal_mean (hp : Tree.Bounds P C) (r : ℝ) (θ : F) (z : Tree.Draw d) :
    (𝔼 w, signal P r θ z w) = 1 := by
  unfold signal
  rw [blend_avg, hp.avg, blend_one]

theorem miss_bound (h : 0 ≤ r) (ht : r ≤ 1) (n : ℕ)
    (hn : 1000 ≤ n*r) : (1-r)^n ≤ 1/1000 := by
  have v := one_add_mul_le_pow (le_trans (by norm_num : (-2:ℝ) ≤ 0) h) n
  have le : 1000 * (1-r)^n ≤ 1 := by
    calc
      _ ≤ (1+r)^n * (1-r)^n := mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (sub_nonneg.mpr ht) _)
      _ = ((1+r)*(1-r))^n := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) (by nlinarith)
  linarith

omit [DecidableEq I] in
theorem error_product (w : I → Tree.Full d) (p : I → ℝ) :
    (∏ i, p i) * (if alarm w = 1 then 0 else 1) =
      ∏ i, (p i * if Tree.hit (w i) then 0 else 1) := by
  by_cases hh : ∃ i, Tree.hit (w i)
  · rw [show alarm w = 1 from if_pos hh, if_pos rfl, mul_zero]
    obtain ⟨i,hi⟩ := hh
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · simp [alarm, show ∀ i, ¬ Tree.hit (w i) by simpa using hh]

theorem correct (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * ((5/1024 : ℝ)^d / C))
    (z : I → Tree.Draw d) (s : F) :
    (𝔼 w : I → Tree.Full d, (∏ i, signal P (pulseRate r s) 0 (z i) (w i)) *
      (if alarm w = s then 0 else 1)) ≤ 1/1000 := by
  rcases zcases s with rfl|rfl
  · have zero (w : I → Tree.Full d) :
        (∏ i, signal P (pulseRate r 0) 0 (z i) (w i)) *
          (if alarm w = 0 then 0 else 1) = 0 := by
      by_cases hh : ∃ i, Tree.hit (w i)
      · obtain ⟨i,hi⟩ := hh
        rw [prod_eq_zero (mem_univ i) (by simp [signal,pulseRate,hp.no_hit (z i) _ hi]), zero_mul]
      · simp [alarm,hh]
    simp only [zero, Fintype.expect_const]; norm_num
  let a := 𝔼 w : Tree.Full d, if Tree.hit w then (1:ℝ) else 0
  have h0 : 0 ≤ a := expect_nonneg fun _ _ => by split <;> norm_num
  have h1 : a ≤ 1 := avg_bound fun _ => by split <;> norm_num
  have miss (i : I) :
      (𝔼 w, signal P r 0 (z i) w * (if Tree.hit w then 0 else 1)) = 1 - r*a := by
    have eq (w : Tree.Full d) :
        signal P r 0 (z i) w * (if Tree.hit w then 0 else 1) =
          signal P r 0 (z i) w - r * (if Tree.hit w then 1 else 0) := by
      split
      · next h => simp [signal,blend,hp.no_hit (z i) w h]
      · simp
    simp_rw [eq]
    rw [expect_sub_distrib, ← mul_expect, signal_mean hp]
  simp only [pulseRate, one_ne_zero, ↓reduceIte]
  simp_rw [error_product]
  rw [avg_coords (fun i w => signal P r 0 (z i) w * (if Tree.hit w then 0 else 1))]
  simp only [miss, prod_const, card_univ]
  apply miss_bound (mul_nonneg hr.1 h0) (by nlinarith [mul_le_mul_of_nonneg_right hr.2 h0]) _
  rw [← mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left (hp.hit_prob d)
    (mul_nonneg (by positivity) hr.1))

end Disclosure

end

end Part

/- Bridge.Model -/
section Part

/-!
# Abstract distributions for the staged construction

A uniform ticket at each location describes a cut on all suffix paths.
The extra prefix choice is sampled conditionally on the entire cut.
Only the false inputs (parity one) need a bound on the averaged densities.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

abbrev Draw (J : Type) (t : ℕ) := J → Bits t
abbrev Full (W : Type) := F × W

structure Model (J W : Type) (t : ℕ) where
  skip : Draw J t → ℝ
  suffix : F → Draw J t → W → ℝ
  count : Draw J t → ℕ
  hit : Full W → Prop

variable {J W : Type} {t : ℕ}

def Model.density (P : Model J W t) (θ : F) (D : Draw J t) (w : Full W) : ℝ :=
  (1 - P.skip D) * Tree.stop w.1 + P.skip D * P.suffix (θ - w.1) D w.2

structure Bounds [Fintype W] (P : Model J W t) (C η : ℝ) : Prop where
  one_le : 1 ≤ C
  skip_range : ∀ D, P.skip D ∈ Set.Icc (0 : ℝ) 1
  thin : ∀ D, P.skip D * (P.count D : ℝ) ≤ C
  suffix_nonneg : ∀ θ D w, 0 ≤ P.suffix θ D w
  suffix_bound : ∀ θ D w, P.suffix θ D w ≤ 2 ^ P.count D
  suffix_avg : ∀ θ D, (𝔼 w, P.suffix θ D w) = 1
  no_hit : ∀ D w, P.hit w → P.density 0 D w = 0
  hit_prob : η ≤ 𝔼 w, if P.hit w then (1:ℝ) else 0

/-- At each hybrid step, average all the earlier locations and one more. -/
def influence [Fintype J] [DecidableEq J] [Fintype W] (p : ℝ)
    (f : Draw J t → W → ℝ) (E : Finset J) (j : J) : ℝ :=
  𝔼 z, 𝔼 w, |mix f E z w - mix f (insert j E) z w| ^ p /
    (mix f (insert j E) z w) ^ (p - 1)

structure Privacy [Fintype J] [DecidableEq J] [Fintype W]
    (P : Model J W t) (C p r : ℝ) (height : J → ℕ) (l : J → ℝ) : Prop where
  power : p ∈ Set.Ioc (1:ℝ) 2
  rate : r ∈ Set.Ioc (0:ℝ) (1/2)
  inverse : (𝔼 w, ((𝔼 z, P.density 1 z w) + r)⁻¹) ≤ C
  nonneg : ∀ j, 0 ≤ l j
  step : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
    influence p (P.density 1) E j ≤ l j

/-- An edge has a location and a port within it. Port numbers may be
reused on different paths. The index zero is reserved for the prefix. -/
structure Layout (J W : Type) (t m B : ℕ) where
  Path : Type
  edge : Path → Fin m → J × Fin B
  stage : J → Fin B → ℕ
  mark : J → Fin B → Bits t → Prop
  make : (Path → Fin m → F) → W
  aligned : ∀ a i, stage (edge a i).1 (edge a i).2 = i.val + 1

variable {m B : ℕ}

def Layout.Consistent (L : Layout J W t m B) (v : L.Path → Fin m → F) : Prop :=
  ∀ a b i, (∀ j ≤ i, L.edge a j = L.edge b j) → v a i = v b i

def Layout.marked (L : Layout J W t m B) (D : Draw J t) (a : L.Path) (i : Fin m) :=
  L.mark (L.edge a i).1 (L.edge a i).2 (D (L.edge a i).1)

/-- For each path the residual parity is the sum of its answer bits,
up to the common offset from the prefix. Agreement at the first marked
edge of every path suffices to evaluate the fixed density. -/
def Layout.Local [Add W] (L : Layout J W t m B) (P : Model J W t) : Prop :=
  ∀ (D : Draw J t) (v v' : L.Path → Fin m → F) (θ θ' : F),
    L.Consistent v → L.Consistent v' →
    (∀ a, ∑ i, v a i = θ) → (∀ a, ∑ i, v' a i = θ') →
    (∀ a i, L.marked D a i → (∀ j < i, ¬L.marked D a j) → v a i = v' a i) →
    ∀ (δ : F) (z : W),
      P.suffix (θ - δ) D (z + L.make v) = P.suffix (θ' - δ) D (z + L.make v')

end Bridge

end

end Part

/- Tree.Average -/
section Part

/-! # Finite product averages -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

lemma avg_congr {f g : A → ℝ} (h : ∀ a, f a = g a) : (𝔼 a, f a) = 𝔼 a, g a :=
  expect_congr rfl fun a _ => h a

lemma avg_le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : (𝔼 a, f a) ≤ 𝔼 a, g a :=
  expect_le_expect fun a _ => h a

lemma avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ 𝔼 a, f a :=
  expect_nonneg fun a _ => h a

lemma avg_prod (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a, b) := by
  simpa only [univ_product_univ] using expect_product univ univ f

lemma avg_mul (f : A → ℝ) (g : B → ℝ) :
    (𝔼 p : A × B, f p.1 * g p.2) = (𝔼 a, f a) * 𝔼 b, g b := by
  rw [avg_prod, Fintype.expect_mul_expect]

lemma avg_pi (f : I → A → ℝ) :
    (𝔼 v : I → A, ∏ i, f i (v i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
    Fintype.card_pi, Nat.cast_prod]

lemma avg_pi_on [Nonempty A] (s : Finset I) (f : I → A → ℝ) :
    (𝔼 v : I → A, ∏ i ∈ s, f i (v i)) = ∏ i ∈ s, 𝔼 a, f i a := by
  have h := avg_pi (fun i a => if i ∈ s then f i a else 1)
  have he (i : I) : (𝔼 a, if i ∈ s then f i a else 1) =
      if i ∈ s then 𝔼 a, f i a else 1 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simpa only [he, prod_ite_mem, univ_inter] using h

lemma avg_coord [Nonempty A] (i : I) (f : A → ℝ) :
    (𝔼 v : I → A, f (v i)) = 𝔼 a, f a := by
  simpa using avg_pi_on (A := A) {i} (fun _ => f)

lemma avg_restrict [Nonempty A] (p : I → Prop) [DecidablePred p]
    (f : ({i // p i} → A) → ℝ) :
    (𝔼 v : I → A, f (fun i => v i)) = 𝔼 u, f u := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => A)
  have h := Fintype.expect_equiv e (fun v => f (fun i => v i)) (fun v => f v.1)
    (fun _ => rfl)
  simpa only [avg_prod, Fintype.expect_const] using h

lemma avg_twist_pi (f : I → A → B → ℝ) :
    (𝔼 v : I → A, 𝔼 w : I → B, ∏ i, f i (v i) (w i)) =
      ∏ i, 𝔼 a, 𝔼 b, f i a b := by
  simp_rw [avg_pi (A := B)]
  exact avg_pi (fun i a => 𝔼 b, f i a b)

lemma avg_sq (f : A → ℝ) [Nonempty A] :
    (𝔼 a, f a) ^ 2 ≤ 𝔼 a, f a ^ 2 := by
  simpa [Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))

lemma avg_div_const (f : A → ℝ) (c : ℝ) :
    (𝔼 a, f a / c) = (𝔼 a, f a) / c := by
  simp only [div_eq_mul_inv, expect_mul]

lemma avg_sq_div [Nonempty A] (f g : A → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hf : ∀ a, g a = 0 → f a = 0) :
    (𝔼 a, f a) ^ 2 / (𝔼 a, g a) ≤ 𝔼 a, f a ^ 2 / g a := by
  have hpos := avg_nonneg hg
  rcases hpos.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact avg_nonneg fun a => div_nonneg (sq_nonneg _) (hg a)
  let t := (𝔼 a, f a) / (𝔼 a, g a)
  have haux : (𝔼 a, (2 * t * f a - t ^ 2 * g a)) ≤ 𝔼 a, f a ^ 2 / g a := by
    refine avg_le fun a => ?_
    rcases (hg a).eq_or_lt with h | h
    · simp [← h, hf a h.symm]
    rw [le_div_iff₀ h]
    nlinarith [sq_nonneg (f a - t * g a)]
  rw [expect_sub_distrib, ← mul_expect, ← mul_expect] at haux
  convert haux using 1
  dsimp [t]
  field_simp
  ring

lemma avg_eq_zero {f : A → ℝ} (h : ∀ a, 0 ≤ f a) (hz : 𝔼 a, f a = 0) (a : A) :
    f a = 0 :=
  (expect_eq_zero_iff_of_nonneg (s := univ) (fun i _ => h i)).mp hz a (mem_univ _)

lemma avg_entry_le [Nonempty A] {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (a : A) :
    f a ≤ (Fintype.card A : ℝ) * 𝔼 x, f x := by
  rw [Fintype.card_mul_expect]
  exact single_le_sum (fun x _ => hf x) (mem_univ _)

/-- Partition the average over all suffix tickets into root and child draws. -/
def drawEquiv (d : ℕ) : Draw (d + 1) ≃ Ticket × (Branch → Draw d) where
  toFun D := (D none, child D)
  invFun v
    | none => v.1
    | some (i, u) => v.2 i u
  left_inv D := by funext u; rcases u with _ | ⟨i,u⟩ <;> rfl
  right_inv v := rfl

lemma avg_draw {d : ℕ} (f : Draw (d + 1) → ℝ) :
    (𝔼 D, f D) = 𝔼 b, 𝔼 v, f ((drawEquiv d).symm (b, v)) := by
  rw [← avg_prod (fun p => f ((drawEquiv d).symm p))]
  exact Fintype.expect_equiv (drawEquiv d) _ _ (by simp)

lemma avg_draw_zero (f : Draw 0 → ℝ) :
    (𝔼 D, f D) = 𝔼 b : Ticket, f (fun _ => b) := by
  let e : Draw 0 ≃ Ticket :=
    ⟨fun D => D (), fun b _ => b, fun D => by funext u; cases u; rfl, fun _ => rfl⟩
  apply Fintype.expect_equiv e
  intro D
  congr 1

omit [Fintype I] [DecidableEq I] in
lemma sum_subsets (s : Finset I) (f : ℕ → ℝ) :
    ∑ J ∈ s.powerset, f J.card =
      ∑ j ∈ range (s.card + 1), (s.card.choose j : ℝ) * f j := by
  simp only [sum_powerset_apply_card, nsmul_eq_mul]

end Tree

end

end Part

/- Tree.Bit -/
section Part

/-! # Fair bits, segment mismatches and the parity pivot -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

lemma bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  exact (by decide : ∀ x : Bit, x = 0 ∨ x = 1) b

lemma avg_bit (f : Bit → ℝ) : (𝔼 b, f b) = (f 0 + f 1) / 2 := by
  have hu : (univ : Finset Bit) = {0, 1} := by
    ext x; simp [bit_cases]
  rw [expect_eq_sum_div_card, hu]
  norm_num

@[simp] lemma card_bit : Fintype.card Bit = 2 := ZMod.card 2

lemma stop_nonneg (b : Bit) : 0 ≤ stop b := by unfold stop; split <;> norm_num

lemma stop_mem (b : Bit) : stop b = 0 ∨ stop b = 2 := by
  unfold stop; split <;> simp

lemma stop_le (b : Bit) : stop b ≤ 2 := by
  rcases stop_mem b with h | h <;> norm_num [h]

@[simp] lemma stop_zero : stop 0 = 0 := by simp [stop]
@[simp] lemma stop_one : stop 1 = 2 := by simp [stop]
@[simp] lemma stop_avg : (𝔼 b, stop b) = 1 := by norm_num [avg_bit]

lemma avg_stop {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    (𝔼 z : I → Bit, stop (z i)) = 1 := (avg_coord i stop).trans stop_avg

lemma terminal_avg (θ : Bit) :
    (𝔼 w : Leaf, stop (θ - ∑ i, w i)) = 1 := by
  let e (w : Leaf) : Leaf := Function.update w 0 (w 0 + 1)
  have he (w : Leaf) : e (e w) = w := by
    ext j
    by_cases hj : j = 0
    · subst j
      simp only [e, Function.update_self, add_assoc,
        show (1 + 1 : Bit) = 0 from by decide, add_zero]
    · simp [e, hj]
  have hs (w : Leaf) : ∑ j, e w j = (∑ j, w j) + 1 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 31)),
      ← add_sum_erase univ w (mem_univ (0 : Fin 31))]
    have h : ∑ j ∈ univ.erase 0, e w j = ∑ j ∈ univ.erase 0, w j :=
      sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [h]; simp only [e, Function.update_self]; abel
  have h := Fintype.expect_equiv (Equiv.mk e e he he)
    (fun w => stop (θ - ∑ i, w i)) (fun w => 2 - stop (θ - ∑ i, w i)) (by
      intro w
      change stop (θ - ∑ i, w i) = 2 - stop (θ - ∑ i, e w i)
      rw [hs, ← sub_sub]
      rcases bit_cases (θ - ∑ i, w i) with h | h
      · rw [h, show (0 - 1 : Bit) = 1 from by decide, stop_zero, stop_one]
        norm_num
      · rw [h, sub_self, stop_one, stop_zero]; norm_num)
  rw [expect_sub_distrib, Fintype.expect_const] at h
  linarith

lemma leaf_avg (θ : Bit) (i : Fin 32) :
    (𝔼 w : Leaf, stop (leafBit θ w i)) = 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [leafBit, Fin.lastCases_last] using terminal_avg θ
  · simpa only [leafBit, Fin.lastCases_castSucc] using avg_stop j

def seg (s : Segment) : ℝ := 𝔼 j, stop (s j)

lemma seg_nonneg (s : Segment) : 0 ≤ seg s := avg_nonneg fun _ => stop_nonneg _

lemma seg_le (s : Segment) : seg s ≤ 2 :=
  expect_le univ_nonempty fun _ _ => stop_le _

lemma seg_zero_iff (s : Segment) : seg s = 0 ↔ s = 0 := by
  constructor
  · intro h
    funext j
    have hz := avg_eq_zero (f := fun i => stop (s i)) (fun _ => stop_nonneg _) h j
    rcases bit_cases (s j) with he | he
    · exact he
    · norm_num [he] at hz
  · rintro rfl; simp [seg]

lemma seg_pos_min {s : Segment} (h : s ≠ 0) : 1 / 5 ≤ seg s := by
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  have he := avg_entry_le (f := fun i => stop (s i)) (fun _ => stop_nonneg _) i
  rw [(bit_cases (s i)).resolve_left hi, stop_one, Fintype.card_fin] at he
  unfold seg; norm_num at he; linarith

/-- The selected coordinates give a subset of the segment. -/
def ones (s : Segment) : Finset (Fin 10) := univ.filter fun i => s i = 1

def bitsEquiv : Segment ≃ Finset (Fin 10) where
  toFun := ones
  invFun J i := if i ∈ J then 1 else 0
  left_inv s := by
    funext i
    rcases bit_cases (s i) with h | h <;> simp [ones,h]
  right_inv J := by ext i; simp [ones]

lemma seg_eq (s : Segment) : seg s = (ones s).card / (5 : ℝ) := by
  unfold seg
  rw [Fintype.expect_eq_sum_div_card]
  simp only [stop, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_fin, ones]
  norm_num; ring

lemma avg_seg_fun (f : ℝ → ℝ) :
    (𝔼 s, f (seg s)) = (∑ i ∈ range 11, (Nat.choose 10 i : ℝ) * f (i / 5)) / 1024 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, card_bit,
    Fintype.sum_equiv bitsEquiv _ (fun J => f (J.card / (5 : ℝ))) (fun s => by rw [seg_eq]; rfl)]
  have he := sum_subsets (univ : Finset (Fin 10)) (fun i => f (i / 5))
  rw [powerset_univ, card_univ, Fintype.card_fin] at he
  rw [he]; norm_num

lemma avg_seg : (𝔼 s, seg s) = 1 := by
  unfold seg; rw [expect_comm]
  simp_rw [avg_stop]; simp

lemma avg_seg_sq : (𝔼 s, seg s ^ 2) = 11 / 10 := by
  rw [avg_seg_fun (fun x => x ^ 2)]
  norm_num [sum_range_succ, Nat.choose]

end Tree

end

end Part

/- Tree.Fixed -/
section Part

/-! # Every fixed cut gives a density with controlled weight -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

def H : ℝ := 8 / 5
def L : ℝ := 51 / 4
def M : ℝ := 21 / 4

lemma H_pos : 0 < H := by norm_num [H]
lemma L_pos : 0 < L := by norm_num [L]
lemma M_pos : 0 < M := by norm_num [M]
lemma β_pos : 0 < β := by norm_num [β]
lemma τ_pos : 0 < τ := by norm_num [τ]

lemma q_pos (j : ℕ) : 0 < q j := by
  unfold q; split <;> norm_num

lemma q_le (j : ℕ) : q j ≤ 1 := by
  unfold q; split <;> norm_num

lemma q_min (j : ℕ) : 1 / 1000000000 ≤ q j := by
  unfold q; split <;> norm_num

lemma tickets_pos (j : ℕ) : 0 < tickets j := by
  unfold tickets; split <;> norm_num

lemma ratio_pos (j : ℕ) : 0 < ratio j :=
  div_pos (q_pos j) (div_pos (by exact_mod_cast tickets_pos j) (by norm_num))

lemma ratio_sq (j : ℕ) (hj : j ≤ 5) :
    ratio j ^ 2 * 2 ^ (5 - j) * (L ^ 2) ^ j ≤ L ^ 2 := by
  interval_cases j <;> norm_num [ratio, q, tickets, L]

lemma branch_card (J : Finset Branch) : J.card ≤ 5 :=
  (card_le_univ J).trans_eq (Fintype.card_fin 5)

lemma branch_compl_card (J : Finset Branch) : Jᶜ.card = 5 - J.card := by
  rw [card_compl, Fintype.card_fin]

@[simp] lemma mem_through {c : Choice} {i : Branch} : i ∈ through c ↔ c i = none :=
  by simp [through]

def atStop (s : Segment) (o : Option (Fin 10)) : ℝ := stop (s (o.getD 0))

def inheritParity (θ : Bit) (s : Segment) : Bit := θ - ∑ j, s j

lemma suffix_step (P : Plan) {d : ℕ} (θ : Bit) (D : Draw (d + 1)) (w : Word (d + 1)) :
    suffix P θ D w =
      (∏ i ∈ (through (P.branch (D none)))ᶜ, atStop (w i).1 (P.branch (D none) i)) *
      ∏ i ∈ through (P.branch (D none)),
        suffix P (inheritParity θ (w i).1) (child D i) (w i).2 := by
  rw [suffix, ← prod_mul_prod_compl (through (P.branch (D none))) _, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have h := mem_compl.mp hi
    rw [mem_through] at h
    cases he : P.branch (D none) i
    · contradiction
    · rfl
  · refine prod_congr rfl fun i hi => ?_
    rw [mem_through.mp hi]
    rfl

lemma suffix_avg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) :
    (𝔼 w, suffix P θ D w) = 1 := by
  induction d generalizing θ with
  | zero =>
    simp only [suffix]
    exact leaf_avg θ (P.leaf (D ()))
  | succ d ih =>
    let f (i : Branch) (w : Segment × Word d) :=
      match P.branch (D none) i with
      | none => suffix P (θ - ∑ j, w.1 j) (child D i) w.2
      | some j => stop (w.1 j)
    refine (avg_pi f).trans ?_
    apply prod_eq_one
    intro i _
    unfold f
    cases P.branch (D none) i with
    | none =>
      rw [avg_prod]; simp only [ih, Fintype.expect_const]
    | some j =>
      rw [avg_prod]; simp only [Fintype.expect_const, avg_stop]

lemma suffix_mem (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) :
    suffix P θ D w = 0 ∨ suffix P θ D w = 2 ^ count P D := by
  induction d generalizing θ with
  | zero => exact (stop_mem _).imp id (by simp [suffix, count])
  | succ d ih =>
    rw [suffix_step, count]
    let J := through (P.branch (D none))
    let g (i : Branch) := atStop (w i).1 (P.branch (D none) i)
    let f (i : Branch) := suffix P (inheritParity θ (w i).1) (child D i) (w i).2
    change (∏ i ∈ Jᶜ, g i) * (∏ i ∈ J, f i) = 0 ∨
      (∏ i ∈ Jᶜ, g i) * (∏ i ∈ J, f i) = 2 ^ (5 - J.card + ∑ i ∈ J, count P (child D i))
    by_cases hz : ∃ i ∈ Jᶜ, g i = 0
    · left; obtain ⟨i,hi,h⟩ := hz; rw [prod_eq_zero hi h, zero_mul]
    push Not at hz
    by_cases hx : ∃ i ∈ J, f i = 0
    · left; obtain ⟨i,hi,h⟩ := hx; rw [prod_eq_zero hi h, mul_zero]
    push Not at hx
    right
    rw [pow_add, ← branch_compl_card, ← prod_const, ← prod_pow_eq_pow_sum]
    congr 1
    · exact prod_congr rfl fun i hi => (stop_mem _).resolve_left (hz i hi)
    · exact prod_congr rfl fun i hi => (ih _ _ _).resolve_left (hx i hi)

lemma suffix_nonneg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) :
    0 ≤ suffix P θ D w := by
  rcases suffix_mem P θ D w with h | h
  · exact h.ge
  · rw [h]; positivity

lemma suffix_miss (P : Plan) {d : ℕ} (D : Draw d) (w : Word d)
    (h : suffixHit w) : suffix P 0 D w = 0 := by
  induction d with
  | zero =>
    change w = 0 at h
    subst w
    rw [suffix]
    change stop (leafBit 0 (0 : Leaf) (P.leaf (D ()))) = 0
    suffices ∀ i, leafBit 0 0 i = 0 by rw [this, stop_zero]
    intro i; refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [leafBit, Fin.lastCases_last, Pi.zero_apply, sum_const_zero, sub_zero]
    · simp only [leafBit, Fin.lastCases_castSucc, Pi.zero_apply]
  | succ d ih =>
    rcases h with ⟨i, hs, hw⟩
    rw [suffix]
    refine prod_eq_zero (mem_univ i) ?_
    cases P.branch (D none) i <;> simp [hs, ih (child D i) _ hw]

lemma weight_pos (P : Plan) {d : ℕ} (D : Draw d) : 0 < weight P D := by
  induction d with
  | zero => simp [weight]
  | succ d ih =>
    rw [weight]
    exact mul_pos (ratio_pos _) (prod_pos fun i _ => ih _)

lemma one_le_charge (P : Plan) {d : ℕ} (D : Draw d) : 1 ≤ charge P D := by
  induction d with
  | zero => simp [charge]
  | succ d ih =>
    rw [charge]
    exact le_add_of_nonneg_right (div_nonneg
      (sum_nonneg fun i _ => le_trans zero_le_one (ih _)) β_pos.le)

lemma charge_pos (P : Plan) {d : ℕ} (D : Draw d) : 0 < charge P D :=
  lt_of_lt_of_le zero_lt_one (one_le_charge P D)

lemma weight_cap (P : Plan) {d : ℕ} (D : Draw d) :
    weight P D ^ 2 * 2 ^ count P D ≤ L ^ 2 := by
  induction d with
  | zero => norm_num [weight, count, L]
  | succ d ih =>
    let J := through (P.branch (D none))
    have h : ∏ i ∈ J, weight P (child D i) ^ 2 * (2 : ℝ) ^ count P (child D i) ≤
        (L ^ 2) ^ J.card := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => ih _)
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow] at h
    rw [count, weight]
    rw [pow_add, mul_pow, mul_mul_mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left h (by positivity)) (ratio_sq _ (branch_card J))

lemma weight_le (P : Plan) {d : ℕ} (D : Draw d) : weight P D ≤ L := by
  have h := weight_cap P D
  have h' : (1 : ℝ) ≤ 2 ^ count P D := one_le_pow₀ (by norm_num)
  nlinarith [L_pos, sq_nonneg (weight P D), mul_le_mul_of_nonneg_left h' (sq_nonneg (weight P D))]

lemma thin (P : Plan) {d : ℕ} (D : Draw d) : skipProb P D ^ 2 * 2 ^ count P D ≤ 1 := by
  have h := weight_cap P D
  have hc := one_le_charge P D
  rw [skipProb, div_pow, mul_pow, div_mul_eq_mul_div, mul_assoc]
  rw [div_le_iff₀ (by have := charge_pos P D; positivity)]
  have he : τ ^ 2 * L ^ 2 ≤ 1 := by norm_num [τ, L]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg τ)]

lemma skipProb_nonneg (P : Plan) {d : ℕ} (D : Draw d) : 0 ≤ skipProb P D :=
  div_nonneg (mul_nonneg τ_pos.le (weight_pos P D).le) (charge_pos P D).le

lemma skipProb_le_half (P : Plan) {d : ℕ} (D : Draw d) : skipProb P D ≤ 1 / 2 := by
  rw [skipProb, div_le_iff₀ (charge_pos P D)]
  have hw := weight_le P D
  have hc := one_le_charge P D
  unfold τ L at *
  linarith

lemma density_nonneg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Full d) :
    0 ≤ density P θ D w :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (le_trans (skipProb_le_half P D) (by norm_num)))
    (stop_nonneg _)) (mul_nonneg (skipProb_nonneg P D) (suffix_nonneg _ _ _ _))

lemma density_avg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) :
    (𝔼 w, density P θ D w) = 1 := by
  rw [avg_prod]
  simp only [density, expect_add_distrib, Fintype.expect_const, ← mul_expect,
    suffix_avg, stop_avg]
  ring

lemma density_no_hit (P : Plan) {d : ℕ} (D : Draw d) (w : Full d)
    (h : hit w) : density P 0 D w = 0 := by
  rcases h with ⟨hz,hw⟩
  simp [density, hz, suffix_miss _ _ _ hw]

/-- Cut density times the likelihood ratio. -/
def W (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) : ℝ :=
  weight P D * suffix P θ D w

lemma W_nonneg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) (w : Word d) : 0 ≤ W P θ D w :=
  mul_nonneg (weight_pos P D).le (suffix_nonneg P θ D w)

lemma W_avg (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) : (𝔼 w, W P θ D w) = weight P D := by
  simp only [W, ← mul_expect, suffix_avg, mul_one]

lemma W_sq (P : Plan) {d : ℕ} (θ : Bit) (D : Draw d) :
    (𝔼 w, W P θ D w ^ 2) ≤ L ^ 2 := by
  have he (w : Word d) : W P θ D w ^ 2 = weight P D ^ 2 * 2 ^ count P D * suffix P θ D w := by
    unfold W
    rcases suffix_mem P θ D w with h | h <;> rw [h] <;> ring
  simp_rw [he, ← mul_expect, suffix_avg, mul_one]
  exact weight_cap P D

end Tree

end

end Part

/- Tree.Patch -/
section Part

/-! # Resampling arbitrary sets of independent tickets -/

noncomputable section

open Finset
open scoped BigOperators

namespace Tree

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

def patch (E : Finset I) (D b : I → A) : I → A := fun i => if i ∈ E then b i else D i

def resample (E : Finset I) (f : (I → A) → ℝ) (D : I → A) : ℝ :=
  𝔼 b, f (patch E D b)

omit [Fintype I] [Fintype A] [Nonempty A] in
lemma patch_patch (E : Finset I) (D b : I → A) :
    patch E (patch E D b) (patch E b D) = D := by
  ext i; by_cases hi : i ∈ E <;> simp [patch, hi]

lemma resample_avg (E : Finset I) (f : (I → A) → ℝ) :
    (𝔼 D, resample E f D) = 𝔼 D, f D := by
  let e (z : (I → A) × (I → A)) := (patch E z.1 z.2, patch E z.2 z.1)
  have he (z) : e (e z) = z := by simp only [e, patch_patch]
  have h := Fintype.expect_equiv (Equiv.mk e e he he)
    (fun z => f (patch E z.1 z.2)) (fun z => f z.1) (fun _ => rfl)
  simpa only [avg_prod, Fintype.expect_const, resample] using h

omit [Nonempty A] in
@[simp] lemma resample_univ (f : (I → A) → ℝ) (D : I → A) :
    resample univ f D = 𝔼 x, f x := by
  refine avg_congr fun b => congrArg f ?_
  funext i; simp [patch]

lemma resample_one (i : I) (f : (I → A) → ℝ) (D : I → A) :
    resample {i} f D = 𝔼 a, f (Function.update D i a) := by
  rw [← avg_coord i (fun a => f (Function.update D i a))]
  refine avg_congr fun v => congrArg f ?_
  ext j
  by_cases hj : j = i
  · subst j; simp [patch]
  · simp [patch, hj]

lemma avg_replace (i : I) (f : (I → A) → ℝ) :
    (𝔼 D, 𝔼 a, f (Function.update D i a)) = 𝔼 D, f D := by
  simp_rw [← resample_one]
  exact resample_avg _ _

lemma resample_insert (E : Finset I) (i : I) (f : (I → A) → ℝ) (D : I → A) :
    resample (insert i E) f D = 𝔼 a, resample E f (Function.update D i a) := by
  unfold resample
  rw [expect_comm (ι := A)]
  have he (v : I → A) (a : A) :
      patch E (Function.update D i a) v =
        patch (insert i E) D (Function.update v i (if i ∈ E then v i else a)) := by
    funext j
    by_cases hj : j = i
    · subst j; by_cases hi : i ∈ E <;> simp [patch, hi]
    · simp [patch, hj]
  by_cases hi : i ∈ E
  · simp only [he, hi, ite_true, Function.update_eq_self, Fintype.expect_const]
  · simp only [he, hi, ite_false]
    exact (avg_replace i (fun v => f (patch (insert i E) D v))).symm

lemma resample_entry (E : Finset I) (i : I) {f : (I → A) → ℝ} (hf : ∀ D, 0 ≤ f D)
    (D : I → A) :
    resample E f D ≤ (Fintype.card A : ℝ) * resample (insert i E) f D := by
  rw [resample_insert]
  have h := avg_entry_le (f := fun a => resample E f (Function.update D i a))
    (fun _ => avg_nonneg fun _ => hf _) (D i)
  simpa only [Function.update_eq_self] using h

lemma resample_sq (E : Finset I) (f : (I → A) → ℝ) :
    (𝔼 D, resample E f D ^ 2) ≤ 𝔼 D, f D ^ 2 := by
  rw [← resample_avg E (fun D => f D ^ 2)]
  exact avg_le fun _ => avg_sq _

variable {d : ℕ}

def stepNode (i : Branch) (u : Node d) : Node (d + 1) := some (i,u)

@[simp] lemma stepNode_inj {i j : Branch} {u v : Node d} :
    stepNode i u = stepNode j v ↔ i = j ∧ u = v := by
  change some (i,u) = some (j,v) ↔ _
  simp

@[simp] lemma depth_step (i : Branch) (u : Node d) :
    depth (stepNode i u) = depth u + 1 := rfl

def below (E : Finset (Node (d + 1))) (i : Branch) : Finset (Node d) :=
  univ.filter fun u => stepNode i u ∈ E

@[simp] lemma mem_below {E : Finset (Node (d + 1))} {i : Branch} {u : Node d} :
    u ∈ below E i ↔ stepNode i u ∈ E := by simp [below]

lemma patch_child (E : Finset (Node (d + 1))) (D b : Draw (d + 1)) (i : Branch) :
    child (patch E D b) i = patch (below E i) (child D i) (child b i) := by
  funext u
  change patch E D b (stepNode i u) = _
  by_cases hu : u ∈ below E i
  · rw [patch, if_pos (mem_below.mp hu), patch, if_pos hu]; rfl
  · rw [patch, if_neg (mt mem_below.mpr hu), patch, if_neg hu]; rfl

lemma below_insert_eq (E : Finset (Node (d + 1))) (i : Branch) (u : Node d) :
    below (insert (stepNode i u) E) i = insert u (below E i) := by
  ext v; simp

lemma below_insert_ne (E : Finset (Node (d + 1))) {i j : Branch} (hi : j ≠ i) (u : Node d) :
    below (insert (stepNode i u) E) j = below E j := by
  ext v; simp [hi]

/-- Joint ticket and word second moment contracts on taking a partial average. -/
def joint {d : ℕ} (f : Draw d → Word d → ℝ) : ℝ :=
  𝔼 D, 𝔼 w, f D w

lemma joint_resample (E : Finset (Node d)) (f : Draw d → Word d → ℝ) :
    joint (fun D w => resample E (fun b => f b w) D) = joint f := by
  unfold joint
  rw [expect_comm, expect_comm (f := fun D w => f D w)]
  exact avg_congr fun _ => resample_avg _ _

lemma joint_resample_sq (E : Finset (Node d)) (f : Draw d → Word d → ℝ) :
    joint (fun D w => resample E (fun b => f b w) D ^ 2) ≤ joint (fun D w => f D w ^ 2) := by
  unfold joint
  rw [expect_comm, expect_comm (f := fun D w => f D w ^ 2)]
  exact avg_le fun _ => resample_sq _ _

end Tree

end

end Part

/- Statement -/
section Part

/-!
# Classical conditional disclosure of secrets

For the upper bounds Alice holds an input and the secret. Bob holds an n-bit address.
Both see the same uniform random tape. Each sends one message to a referee
who knows both inputs. Neither running time nor public description size
is charged.

The upper bounds quantify over every Alice input type X.
For INDEX take X to be the type of all Boolean functions on n bits.
For a balanced table take X to be the type of n-bit strings.

-/

namespace CDS

/-- Alice uses her input, the secret and the shared tape. Bob uses his own
input and the same tape. The referee sees both inputs and both messages. -/
structure Protocol (X Y R A B : Type) where
  alice : X → ZMod 2 → R → A
  bob : Y → R → B
  decode : X → Y → A → B → ZMod 2

variable {X Y R A B : Type}

/-- The transcript consists of both messages. -/
def Protocol.view (p : Protocol X Y R A B) (x : X) (y : Y) (s : ZMod 2) (r : R) : A × B :=
  (p.alice x s r, p.bob y r)

/-- The probability that `g` takes the value `o` when the tape is uniform. -/
noncomputable def mass {K O : Type} (g : K → O) (o : O) : ℝ :=
  (Nat.card {k : K // g k = o} : ℝ) / Nat.card K

/-- The total variation distance between the laws of `g` and `h` when the
tape is uniform. -/
noncomputable def distance {K O : Type} [Fintype O] (g h : K → O) : ℝ :=
  (∑ o, |mass g o - mass h o|) / 2

/-- Both errors of the protocol for the predicate `f` are at most `ε`. If
`f x y` is true, the referee misses each secret with probability at most `ε`.
If `f x y` is false, the transcripts for the two secrets have total variation
distance at most `ε`. -/
def Protocol.Errors [Fintype A] [Fintype B] (p : Protocol X Y R A B) (f : X → Y → Bool)
    (ε : ℝ) : Prop :=
  (∀ x y, f x y = true → ∀ s, mass (fun r =>
    decide (p.decode x y (p.alice x s r) (p.bob y r) ≠ s)) true ≤ ε) ∧
  ∀ x y, f x y = false → distance (p.view x y 0) (p.view x y 1) ≤ ε

/-- The protocol is perfect for the predicate `f`. If `f x y` is true, the
referee always finds the secret. If `f x y` is false, every transcript occurs
on equally many tapes for the two secrets. -/
def Protocol.Perfect (p : Protocol X Y R A B) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s) ∧
  ∀ x y, f x y = false → ∀ v : A × B,
    Nat.card {r : R // p.view x y 0 r = v} = Nat.card {r : R // p.view x y 1 r = v}

/-- A string of `n` bits. -/
abbrev Input (n : ℕ) := Fin n → Bool

/-- Bob has `n` input bits. The shared tape has `r` independent fair bits.
Alice sends `a` bits and Bob sends `b` bits. -/
abbrev BitProtocol (X : Type) (n r a b : ℕ) :=
  Protocol X (Input n) (Input r) (Input a) (Input b)

/-- Tapes that give Bob's message `b` at address `y`. -/
abbrev Protocol.Fiber (p : Protocol X Y R A B) (y : Y) (b : B) :=
  {r : R // p.bob y r = b}

/-- Error bounds when the tape is uniform on each fiber. A true address
`y'` must decode even after we condition on Bob's message at another address
`y`. At a false address `y` only Alice's message varies on the fiber. -/
def Protocol.ConditionalErrors [Fintype A] (p : Protocol X Y R A B) (f : X → Y → Bool)
    (ε : ℝ) : Prop :=
  (∀ x y b y', f x y' = true → ∀ s, mass (fun r : p.Fiber y b =>
    decide (p.decode x y' (p.alice x s r.val) (p.bob y' r.val) ≠ s)) true ≤ ε) ∧
  ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 0 r.val)
    (fun r : p.Fiber y b => p.alice x 1 r.val) ≤ ε

/-! ## The simultaneous bounds in the paper

The resources are in bits and the constants work uniformly in the
address length, row type and predicate. All powers below are powers of
the positive integer n, with no suppressed factors.
-/

namespace Paper

/-- The order of the four inequalities is Alice, Bob, total, shared tape. -/
def Resources (C e : ℝ) (n r a b : ℕ) : Prop :=
  (a : ℝ) ≤ C * (n : ℝ) ^ (e-1) ∧
  (b : ℝ) ≤ C * (n : ℝ) ^ e ∧
  ((a+b : ℕ) : ℝ) ≤ C * (n : ℝ) ^ e ∧
  (r : ℝ) ≤ C * (n : ℝ) ^ e

/-- Two protocols for the same predicate. Each protocol meets all
four cost bounds and both security requirements simultaneously. -/
def UpperAt (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (X : Type) (f : X → Input n → Bool),
    (∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Errors f (1/100) ∧ Resources C e n r a b) ∧
    (∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Perfect f ∧ Resources C (e+1) n r a b)

end Paper

/-- The total message length and the tape length are each bounded by
a constant times a power of n+1 and a fixed power of the logarithm.
Alice's message has an exponent lower by one. -/
def Costs (C k : ℕ) (e : ℝ) (n r a b : ℕ) : Prop :=
  (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1) ∧
  ((a + b : ℕ) : ℝ) ≤ C * (n + 1 : ℝ) ^ e * (Nat.log 2 (n+2) : ℝ) ^ k ∧
  (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e * (Nat.log 2 (n+2) : ℝ) ^ k

namespace StageBridge

/-- Both errors and all three cost bounds hold for the same protocol. -/
def Bounded (e : ℝ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (X : Type) (f : X → Input n → Bool),
    ∃ (r a b : ℕ) (p : BitProtocol X n r a b), p.Errors f (1 / 100) ∧ Costs C 0 e n r a b

/-- One perfect protocol satisfying all cost bounds simultaneously for each table. -/
def Perfect (e : ℝ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ (X : Type) (f : X → Input n → Bool),
    ∃ (r a b : ℕ) (p : BitProtocol X n r a b), p.Perfect f ∧ Costs C 0 e n r a b

end StageBridge

end CDS

end Part

/- Exact.Counting -/
section Part

/-!
# Counting uniform tapes

A histogram of the right total size has a deterministic sampler. For two laws
on the same tape, total variation is the normalized sum of positive excesses.
We also give the coupling bound and union bound used to repair correctness.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

abbrev Bit := ZMod 2
abbrev Word (a : ℕ) := Fin a → Bit

theorem bit_cases : ∀ s : Bit, s = 0 ∨ s = 1 := by decide

def count {R A : Type} (f : R → A) (v : A) : ℕ := Nat.card {r : R // f r = v}

theorem count_sum {R A : Type} [Fintype R] (f : R → A) (v : A) :
    count f v = ∑ r, if f r = v then 1 else 0 := by
  simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

theorem total_count {R A : Type} [Fintype R] [Fintype A] (f : R → A) :
    ∑ v, count f v = Nat.card R := by
  simp_rw [count_sum]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem count_reindex {R T A : Type} (e : R ≃ T) (f : T → A) (a : A) :
    count (fun r => f (e r)) a = count f a :=
  Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem sample_counts {R A : Type} [Fintype R] [Fintype A] (w : A → ℕ)
    (hw : ∑ v, w v = Nat.card R) : ∃ f : R → A, ∀ v, count f v = w v := by
  obtain ⟨e⟩ : Nonempty (R ≃ (Σ v, Fin (w v))) := by
    apply Fintype.card_eq.mp
    simpa [Nat.card_eq_fintype_card] using hw.symm
  refine ⟨fun r => (e r).1, fun v => ?_⟩
  rw [count_reindex e Sigma.fst]
  let g : {s : (Σ v, Fin (w v)) // s.1 = v} ≃ Fin (w v) :=
    { toFun := fun ⟨⟨_,i⟩,h⟩ => h ▸ i
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨_,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr g).trans (Nat.card_fin _)

def excess {R A : Type} [Fintype A] (f g : R → A) : ℕ := ∑ v, (count f v - count g v)

theorem excess_symm {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    excess f g = excess g f := by
  have eq : ∑ v, ((count f v - count g v) + count g v) =
      ∑ v, ((count g v - count f v) + count f v) := by
    apply sum_congr rfl
    intro v _
    omega
  simpa only [sum_add_distrib, total_count, Nat.add_right_cancel_iff, excess] using eq

theorem distance_eq_excess {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    distance f g = (excess f g : ℝ) / Nat.card R := by
  have atom (v : A) : |mass f v - mass g v| =
      (((count f v - count g v : ℕ) : ℝ) + ((count g v - count f v : ℕ) : ℝ)) / Nat.card R := by
    unfold mass
    change |(count f v : ℝ) / _ - (count g v : ℝ) / _| = _
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (Nat.card R) : 0 ≤ (Nat.card R : ℝ))]
    congr 1
    rcases le_total (count f v) (count g v) with h | h
    · have h' : (count f v : ℝ) ≤ count g v := by exact_mod_cast h
      simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr h')]
    · have h' : (count g v : ℝ) ≤ count f v := by exact_mod_cast h
      simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]
  unfold distance
  simp_rw [atom]
  rw [← sum_div, sum_add_distrib]
  simp only [← Nat.cast_sum]
  change ((excess f g : ℝ) + excess g f) / _ / 2 = _
  rw [excess_symm g f]
  ring

theorem mass_sum {R A : Type} [Fintype R] (f : R → A) (v : A) :
    mass f v = (∑ r, if f r = v then (1:ℝ) else 0) / Nat.card R := by
  change (count f v : ℝ) / _ = _
  rw [count_sum]
  push_cast
  rfl

theorem mass_map {R A B : Type} [Fintype R] [Fintype A] (g : A → B) (f : R → A) (b : B) :
    mass (fun r => g (f r)) b = ∑ a, mass f a * (if g a = b then 1 else 0) := by
  simp_rw [mass_sum, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro r _
  symm
  rw [sum_eq_single (f r)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem distance_map {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    (g : A → B) (f f' : R → A) :
    distance (fun r => g (f r)) (fun r => g (f' r)) ≤ distance f f' := by
  unfold distance
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [mass_map, ← sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ b, ∑ a, |(mass f a - mass f' a) * (if g a = b then 1 else 0)| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = _ := by rw [sum_comm]; simp [mul_ite, apply_ite abs]

theorem distance_comm {R A : Type} [Fintype A] (f g : R → A) :
    distance f g = distance g f := by simp [distance, abs_sub_comm]

theorem distance_triangle {R A : Type} [Fintype A] (f g h : R → A) :
    distance f h ≤ distance f g + distance g h := by
  unfold distance
  rw [← add_div, ← sum_add_distrib]
  gcongr with a
  exact abs_sub_le _ _ _

theorem distance_couple {R A : Type} [Fintype R] [Fintype A] (f g : R → A) :
    distance f g ≤ mass (fun r => decide (f r ≠ g r)) true := by
  rw [distance_eq_excess]
  change (excess f g : ℝ) / _ ≤ (count _ _ : ℝ) / _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [count_sum]
  unfold excess
  calc
    _ ≤ ∑ a, ∑ r, if f r = a ∧ f r ≠ g r then 1 else 0 := by
      apply sum_le_sum
      intro a _
      rw [count_sum, count_sum, Nat.sub_le_iff_le_add, ← sum_add_distrib]
      apply sum_le_sum
      intro r _
      split_ifs <;> grind
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      by_cases h : f r = g r <;> simp [h]

theorem avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    𝔼 t, f t = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset A) (univ : Finset B) f

theorem mass_nonneg {R X : Type} (f : R → X) (x : X) : 0 ≤ mass f x := by
  unfold mass
  positivity

theorem sum_mass {R X : Type} [Fintype R] [Nonempty R] [Fintype X] (f : R → X) :
    ∑ x, mass f x = 1 := by
  change (∑ x, (count f x : ℝ) / Nat.card R) = 1
  rw [← sum_div, ← Nat.cast_sum, total_count, div_self (by exact_mod_cast Nat.card_pos.ne')]

theorem mass_eq_avg {R X : Type} [Fintype R] (f : R → X) (x : X) :
    mass f x = 𝔼 r, if f r = x then (1:ℝ) else 0 := by
  rw [mass_sum, Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card]

/-- An event contained in another has no greater probability. -/
theorem mass_mono {R : Type} [Fintype R] {E F : R → Prop} {hE : DecidablePred E}
    {hF : DecidablePred F} (h : ∀ r, E r → F r) :
    mass (fun r => decide (E r)) true ≤ mass (fun r => decide (F r)) true := by
  simp_rw [mass_eq_avg]
  apply Finset.expect_le_expect
  intro r _
  by_cases hE : E r
  · simp [hE, h r hE]
  · by_cases hF : F r <;> simp [hE, hF]

/-- The union bound. -/
theorem mass_exists_le {R I : Type} [Fintype R] [Fintype I] (E : I → R → Prop)
    {hE : ∀ i, DecidablePred (E i)} {hex : DecidablePred fun r => ∃ i, E i r} :
    mass (fun r => decide (∃ i, E i r)) true ≤ ∑ i, mass (fun r => decide (E i r)) true := by
  simp_rw [mass_eq_avg]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro r _
  split_ifs with h
  · have h' : ∃ i, E i r := by simpa using h
    obtain ⟨i, hi⟩ := h'
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · simp [hi]
    · split_ifs <;> norm_num
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- Two functions of the tape that agree outside an event are at most the
probability of the event apart. -/
theorem distance_le_mass {R O : Type} [Fintype R] [Fintype O] (g h : R → O) (F : R → Prop)
    {hF : DecidablePred F} (himp : ∀ r, g r ≠ h r → F r) :
    distance g h ≤ mass (fun r => decide (F r)) true :=
  (distance_couple g h).trans (mass_mono himp)

theorem mass_reindex {R T O : Type} (e : R ≃ T) (f : T → O) (o : O) :
    mass (fun r => f (e r)) o = mass f o := by
  change (count _ _ : ℝ) / Nat.card R = (count f o : ℝ) / Nat.card T
  rw [count_reindex e f, Nat.card_congr e]

theorem distance_reindex {R T O : Type} [Fintype O] (e : R ≃ T) (f g : T → O) :
    distance (fun r => f (e r)) (fun r => g (e r)) = distance f g := by
  simp only [distance, mass_reindex e]

end CDS.Compiler

end

end Part

/- Bridge.Detector -/
section Part

/-!
# Detecting true inputs

Conditionally on the complete ticket array, the prefix choice is still
random. On a true input a background word cannot be a hit. Each pulse
produces a hit with probability at least η, for every ticket array.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I : Type} {t : ℕ} {P : Model J W t} {C η r : ℝ}

def Model.signal (P : Model J W t) (r : ℝ) (θ : F) (z : Draw J t) (w : Full W) : ℝ :=
  blend r (P.density θ z w)

def Model.alarm (P : Model J W t) (w : I → Full W) : F :=
  if ∃ i, P.hit (w i) then 1 else 0

variable [Fintype W]

theorem Bounds.nonneg (hp : Bounds P C η) (θ : F) (D : Draw J t) (w : Full W) :
    0 ≤ P.density θ D w := by
  have hn : 0 ≤ Tree.stop w.1 := by unfold Tree.stop; split <;> norm_num
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp.skip_range D).2) hn)
    (mul_nonneg (hp.skip_range D).1 (hp.suffix_nonneg _ _ _))

variable [Nonempty W]

theorem stop_avg : (𝔼 b, Tree.stop b) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [Tree.stop, Tree.Bit, ZMod.card]

theorem Bounds.avg (hp : Bounds P C η) (θ : F) (D : Draw J t) :
    (𝔼 w, P.density θ D w) = 1 := by
  rw [avg_product]
  simp only [Model.density, expect_add_distrib, ← mul_expect, Fintype.expect_const,
    hp.suffix_avg, stop_avg]
  ring

theorem signal_mean (hp : Bounds P C η) (r : ℝ) (θ : F) (D : Draw J t) :
    (𝔼 w, P.signal r θ D w) = 1 := by
  unfold Model.signal
  rw [blend_avg, hp.avg, blend_one]

variable [Fintype I]

omit [Fintype W] [Nonempty W] in
theorem error_product (P : Model J W t) (w : I → Full W) (p : I → ℝ) :
    (∏ i, p i) * (if P.alarm w = 1 then 0 else 1) =
      ∏ i, (p i * if P.hit (w i) then 0 else 1) := by
  by_cases hh : ∃ i, P.hit (w i)
  · rw [show P.alarm w = 1 from if_pos hh, if_pos rfl, mul_zero]
    obtain ⟨i,hi⟩ := hh
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · simp [Model.alarm, show ∀ i, ¬ P.hit (w i) by simpa using hh]

theorem correct [DecidableEq I] (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * η)
    (z : I → Draw J t) (s : F) :
    (𝔼 w : I → Full W, (∏ i, P.signal (pulseRate r s) 0 (z i) (w i)) *
      (if P.alarm w = s then 0 else 1)) ≤ 1/1000 := by
  rcases zcases s with rfl|rfl
  · have zero (w : I → Full W) :
        (∏ i, P.signal (pulseRate r 0) 0 (z i) (w i)) *
          (if P.alarm w = 0 then 0 else 1) = 0 := by
      by_cases hh : ∃ i, P.hit (w i)
      · obtain ⟨i,hi⟩ := hh
        rw [prod_eq_zero (mem_univ i) (by simp [Model.signal,pulseRate,hp.no_hit (z i) _ hi]),
          zero_mul]
      · simp [Model.alarm,hh]
    simp only [zero, Fintype.expect_const]; norm_num
  let a := 𝔼 w : Full W, if P.hit w then (1:ℝ) else 0
  have h0 : 0 ≤ a := expect_nonneg fun _ _ => by split <;> norm_num
  have h1 : a ≤ 1 := avg_bound fun _ => by split <;> norm_num
  have miss (i : I) :
      (𝔼 w, P.signal r 0 (z i) w * (if P.hit w then 0 else 1)) = 1 - r*a := by
    have eq (w : Full W) :
        P.signal r 0 (z i) w * (if P.hit w then 0 else 1) =
          P.signal r 0 (z i) w - r * (if P.hit w then 1 else 0) := by
      split
      · next h => simp [Model.signal,blend,hp.no_hit (z i) w h]
      · simp
    simp_rw [eq]
    rw [expect_sub_distrib, ← mul_expect, signal_mean hp]
  simp only [pulseRate, one_ne_zero, ↓reduceIte]
  simp_rw [error_product]
  rw [avg_coords (fun i w => P.signal r 0 (z i) w * (if P.hit w then 0 else 1))]
  simp only [miss, prod_const, card_univ]
  apply miss_bound (mul_nonneg hr.1 h0) (by nlinarith [mul_le_mul_of_nonneg_right hr.2 h0]) _
  rw [← mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left hp.hit_prob
    (mul_nonneg (by positivity) hr.1))

end Bridge

end

end Part

/- Bridge.Moment -/
section Part

/-!
# Power moments of a local change of density

The centered power controls the likelihood moment with linear term
integrating to zero. Mixing with a constant density cannot increase the
centered power. We allow zero densities and any power in (1, 2].
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {p r x y : ℝ}

theorem rpow_succ (hx : 0 ≤ x) (hp : 1 < p) :
    x ^ p = x ^ (p - 1) * x := by
  rw [← Real.rpow_add_one' hx (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]

theorem rpow_center (hp : p ∈ Set.Ioc (1:ℝ) 2) (hx : 0 ≤ x) :
    x ^ p ≤ 1 + p * (x - 1) + |x - 1| ^ p := by
  have hp0 : 0 ≤ p - 1 := sub_nonneg.mpr hp.1.le
  have hp1 : p - 1 ≤ 1 := by linarith [hp.2]
  have h := rpow_one_add_le_one_add_mul_self (show -1 ≤ x - 1 by linarith) hp0 hp1
  rw [show 1 + (x-1) = x by ring] at h
  rw [rpow_succ hx hp.1, rpow_succ (abs_nonneg _) hp.1]
  rcases le_total 1 x with hl|hl
  · have h' := Real.rpow_add_le_add_rpow (by norm_num : (0:ℝ) ≤ 1)
      (sub_nonneg.mpr hl) hp0 hp1
    rw [show 1 + (x-1) = x by ring, Real.one_rpow] at h'
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hl)]
  · have h' := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hl) hp0 hp1
    rw [show x + (1-x) = 1 by ring, Real.one_rpow] at h'
    rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
    nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hl)]

theorem rpow_density (hp : p ∈ Set.Ioc (1:ℝ) 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ p / y ^ (p - 1) ≤ y + p * (x - y) + |x - y| ^ p / y ^ (p - 1) := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simp only [Real.zero_rpow (by linarith [hp.1] : p - 1 ≠ 0), div_zero, sub_zero, zero_add,
      add_zero]
    exact mul_nonneg (by linarith [hp.1]) hx
  have H := mul_le_mul_of_nonneg_right (rpow_center hp (div_nonneg hx h.le)) h.le
  rw [Real.div_rpow hx h.le, div_sub_one h.ne', abs_div, abs_of_pos h,
    Real.div_rpow (abs_nonneg _) h.le] at H
  rw [Real.rpow_sub_one h.ne']
  have hp' := Real.rpow_pos_of_pos h p
  field_simp at H ⊢
  linarith

theorem blend_divergence (hp : 1 < p) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hy : 0 ≤ y) (hz : y = 0 → x = 0) :
    |blend r x - blend r y| ^ p / (blend r y) ^ (p - 1) ≤ |x - y| ^ p / y ^ (p - 1) := by
  have h0 : 0 < 1 - r := sub_pos.mpr hr.2
  rcases hy.eq_or_lt with h|h
  · simp [← h, hz h.symm, Real.zero_rpow (by linarith : p ≠ 0)]
  have h1 : 0 < blend r y := add_pos_of_nonneg_of_pos hr.1 (mul_pos h0 h)
  have he : |blend r x - blend r y| = (1-r) * |x-y| := by
    rw [show blend r x - blend r y = (1-r)*(x-y) by unfold blend; ring, abs_mul,
      abs_of_pos h0]
  have h2 : (1-r)^p * y^(p-1) ≤ (blend r y)^(p-1) := by
    calc
      _ ≤ (1-r)^(p-1) * y^(p-1) := mul_le_mul_of_nonneg_right (by
        rw [rpow_succ h0.le hp]
        exact mul_le_of_le_one_right (by positivity) (by linarith [hr.1])) (by positivity)
      _ = ((1-r)*y)^(p-1) := (Real.mul_rpow h0.le h.le).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left hr.1)
        (sub_nonneg.mpr hp.le)
  rw [he, Real.mul_rpow h0.le (abs_nonneg _), div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_left_comm, mul_assoc, mul_comm] using
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |x-y|^p)

theorem influence_blend {J W : Type} [Fintype W] [Fintype J] [DecidableEq J] {t : ℕ}
    (hp : 1 < p) (hr : r ∈ Set.Ico (0:ℝ) 1)
    (f : Draw J t → W → ℝ) (hn : ∀ z w, 0 ≤ f z w)
    (E : Finset J) (j : J) (hj : j ∉ E) :
    influence p (fun z w => blend r (f z w)) E j ≤ influence p f E j := by
  have h (S : Finset J) (z : J → Bits t) (w : W) :
      mix (fun z w => blend r (f z w)) S z w = blend r (mix f S z w) :=
    blend_avg r _
  unfold influence
  simp_rw [h]
  refine avg_le fun z => avg_le fun w => blend_divergence hp hr
    (expect_nonneg fun _ _ => hn _ _) ?_
  intro hc
  rw [← mix_insert f E j hj] at hc
  have ha (l : Bits t) (_ : l ∈ univ) : 0 ≤ mix f E (Function.update z j l) w :=
    expect_nonneg fun _ _ => hn _ _
  simpa only [Function.update_eq_self] using
    (expect_eq_zero_iff_of_nonneg ha).mp hc (z j) (mem_univ _)

end Bridge

end

end Part

/- Bridge.Clip -/
section Part

/-!
# Discarding batches with large likelihood

We work with an arbitrary single-slot distribution. For each fixed seed
the power moment over a batch is at most the exponential of its total
influence. This bounds the mass lost by discarding a whole sample if
one of its batches has likelihood above the threshold.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

/-- All the public randomness and the output of one slot are grouped
into R. Only distinct seeds require a mixed second moment. -/
structure Law (R U : Type) [Fintype R] (p l : ℝ) where
  f : R → U → ℝ
  b : R → ℝ
  f_nn : ∀ x u, 0 ≤ f x u
  b_nn : ∀ x, 0 ≤ b x
  support : ∀ x, b x = 0 → ∀ u, f x u = 0
  f_mean : ∀ u, (𝔼 x, f x u) = 1
  b_mean : (𝔼 x, b x) = 1
  cross : ∀ u v, u ≠ v → (𝔼 x, f x u * f x v / b x) ≤ 1
  moment : ∀ u, (𝔼 x, (f x u)^p / (b x)^(p-1)) ≤ 1 + l

namespace Law

variable {I G R U : Type} [Fintype I] [Fintype R] {p l C H : ℝ}
  (P : Law R U p l) (d : I → G)

def base (x : I → R) : ℝ := ∏ i, P.b (x i)
def raw (x : I → R) (u : G → U) : ℝ := ∏ i, P.f (x i) (u (d i))

variable [DecidableEq G]

def keep (H : ℝ) (x : I → R) (u : G → U) : Prop :=
  ∀ g, (∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (u (d i))) ≤
    H * ∏ i ∈ univ.filter (fun i => d i = g), P.b (x i)

def cut (H : ℝ) (x : I → R) (u : G → U) : ℝ :=
  if P.keep d H x u then P.raw d x u else 0

def penalty (g : G) (x : I → R) (u : G → U) : ℝ :=
  ∏ i, if d i = g then (P.f (x i) (u (d i)))^p / (P.b (x i))^(p-1)
    else P.f (x i) (u (d i))

omit [DecidableEq G] in
theorem raw_nn (x : I → R) (u : G → U) : 0 ≤ P.raw d x u :=
  prod_nonneg fun _ _ => P.f_nn _ _

theorem cut_nn (H : ℝ) (x : I → R) (u : G → U) : 0 ≤ P.cut d H x u := by
  unfold cut
  split
  · exact P.raw_nn _ _ _
  · exact le_rfl

theorem cut_le (H : ℝ) (x : I → R) (u : G → U) : P.cut d H x u ≤ P.raw d x u := by
  unfold cut
  split
  · exact le_rfl
  · exact P.raw_nn _ _ _

theorem penalty_nn (g : G) (x : I → R) (u : G → U) : 0 ≤ P.penalty d g x u := by
  apply prod_nonneg
  intro i _
  split
  · exact div_nonneg (Real.rpow_nonneg (P.f_nn _ _) _) (Real.rpow_nonneg (P.b_nn _) _)
  · exact P.f_nn _ _

private theorem product_rpow {A : Type} (s : Finset A) (f : A → ℝ) (hf : ∀ i, 0 ≤ f i)
    (p : ℝ) : ∏ i ∈ s, (f i)^p = (∏ i ∈ s, f i)^p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, Real.mul_rpow (hf a) (prod_nonneg fun i _ => hf i)]

private theorem heavy {x y : ℝ} (hp : 1 < p) (hH : 0 < H) (hy : 0 ≤ y)
    (hz : y = 0 → x = 0) (h : H*y < x) :
    x * H^(p-1) ≤ x^p / y^(p-1) := by
  rcases hy.eq_or_lt with he|he
  · rw [← he, hz he.symm, mul_zero] at h
    exact (lt_irrefl _ h).elim
  have hx := (mul_pos hH he).trans h
  have h' := Real.rpow_le_rpow (mul_nonneg hH.le he.le) h.le (sub_nonneg.mpr hp.le)
  rw [Real.mul_rpow hH.le he.le] at h'
  rw [le_div_iff₀ (by positivity), rpow_succ hx.le hp, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h' hx.le).trans_eq (mul_comm _ _)

theorem loss [Fintype G] (hp : 1 < p) (hH : 0 < H) (x : I → R) (u : G → U) :
    P.raw d x u - P.cut d H x u ≤ ∑ g, P.penalty d g x u / H^(p-1) := by
  have hn (g : G) (_ : g ∈ univ) : 0 ≤ P.penalty d g x u / H^(p-1) :=
    div_nonneg (P.penalty_nn _ _ _ _) (by positivity)
  by_cases hk : P.keep d H x u
  · rw [cut, if_pos hk, sub_self]
    exact sum_nonneg hn
  rw [cut, if_neg hk, sub_zero]
  unfold keep at hk
  push Not at hk
  obtain ⟨g,hg⟩ := hk
  refine le_trans ?_ (single_le_sum hn (mem_univ g))
  have hz : (∏ i ∈ univ.filter (fun i => d i = g), P.b (x i)) = 0 →
      (∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (u (d i))) = 0 := by
    intro he
    obtain ⟨i,hi,hb⟩ := prod_eq_zero_iff.mp he
    exact prod_eq_zero hi (P.support _ hb _)
  have he := heavy hp hH (prod_nonneg fun _ _ => P.b_nn _) hz hg
  rw [le_div_iff₀ (by positivity), raw, penalty, prod_ite, prod_div_distrib,
    product_rpow _ _ (fun i => P.f_nn _ _), product_rpow _ _ (fun i => P.b_nn _),
    ← prod_filter_mul_prod_filter_not univ (fun i => d i = g), mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (prod_nonneg fun _ _ => P.f_nn _ _)

variable [DecidableEq I]

theorem penalty_mean (hl : 0 ≤ l) (g : G)
    (hc : ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) (u : G → U) :
    (𝔼 x, P.penalty d g x u) ≤ Real.exp C := by
  unfold penalty
  rw [avg_coords (fun i x => if d i = g then (P.f x (u (d i)))^p / (P.b x)^(p-1)
    else P.f x (u (d i)))]
  refine le_trans (b := ∏ i, if d i = g then (1 + l) else 1) ?_ ?_
  · apply prod_le_prod
    · intro i _
      apply expect_nonneg
      intro x _
      split
      · exact div_nonneg (Real.rpow_nonneg (P.f_nn _ _) _) (Real.rpow_nonneg (P.b_nn _) _)
      · exact P.f_nn _ _
    intro i _
    by_cases h : d i = g
    · simpa only [if_pos h] using P.moment (u (d i))
    · simp [h, P.f_mean]
  rw [← prod_filter, prod_const]
  refine le_trans ?_ (Real.exp_le_exp.mpr hc)
  rw [Real.exp_nat_mul, add_comm]
  exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _

theorem loss_mean [Fintype G] (hp : 1 < p) (hH : 0 < H) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) (u : G → U) :
    (𝔼 x, (P.raw d x u - P.cut d H x u)) ≤ Fintype.card G * (Real.exp C / H^(p-1)) := by
  refine le_trans (avg_le fun x => P.loss d hp hH x u) ?_
  rw [expect_sum_comm]
  have h (g : G) (_ : g ∈ univ) :
      (𝔼 x, P.penalty d g x u / H^(p-1)) ≤ Real.exp C / H^(p-1) := by
    rw [← expect_div]
    exact div_le_div_of_nonneg_right (P.penalty_mean d hl g (hc g) u) (by positivity)
  simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ _ _ h

end Law
end Bridge

end

end Part

/- Bridge.Collision -/
section Part

/-!
# Collisions after clipping

Distinct seeds cost at most one in the product of two densities. For
each coinciding seed the clipping condition bounds one batch likelihood
by the threshold. Thus the loss in the second moment only depends on
the threshold and the probability of a seed coincidence.
-/

noncomputable section
namespace Bridge.Law
open Disclosure Finset
open scoped Classical BigOperators

variable {I G R U : Type} [Fintype I] [Fintype R] [Fintype G]
  [DecidableEq G] [DecidableEq U] {p l H ε : ℝ} (P : Law R U p l) (d : I → G)

def pair (x : R) (u v : U) : ℝ :=
  if u = v then P.f x u else P.f x u * P.f x v / P.b x

theorem pair_nn (x : R) (u v : U) : 0 ≤ P.pair x u v := by
  unfold pair
  split
  · exact P.f_nn _ _
  · exact div_nonneg (mul_nonneg (P.f_nn _ _) (P.f_nn _ _)) (P.b_nn _)

theorem pair_mean (u v : U) : (𝔼 x, P.pair x u v) ≤ 1 := by
  by_cases h : u = v
  · simp [pair, h, P.f_mean]
  · simpa only [pair, if_neg h] using P.cross u v h

omit [Fintype G] in
theorem fiber_bound (hH : 0 ≤ H) (x : I → R) (u v : G → U) (hu : P.keep d H x u) (g : G) :
    (∏ i ∈ univ.filter (fun i => d i = g),
      P.f (x i) (u (d i)) * P.f (x i) (v (d i)) / P.b (x i)) ≤
    (if u g = v g then H else 1) *
      ∏ i ∈ univ.filter (fun i => d i = g), P.pair (x i) (u (d i)) (v (d i)) := by
  by_cases he : u g = v g
  · rw [if_pos he, prod_div_distrib, prod_mul_distrib]
    have he' : (∏ i ∈ univ.filter (fun i => d i = g), P.pair (x i) (u (d i)) (v (d i))) =
        ∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (v (d i)) := by
      exact prod_congr rfl fun i hi => by simp [pair, (mem_filter.mp hi).2, he]
    rw [he']
    have h := hu g
    have hn : 0 ≤ ∏ i ∈ univ.filter (fun i => d i = g), P.b (x i) :=
      prod_nonneg fun _ _ => P.b_nn _
    have hv : 0 ≤ ∏ i ∈ univ.filter (fun i => d i = g), P.f (x i) (v (d i)) :=
      prod_nonneg fun _ _ => P.f_nn _ _
    rcases hn.eq_or_lt with hb|hb
    · rw [← hb, div_zero]
      exact mul_nonneg hH hv
    rw [div_le_iff₀ hb, mul_right_comm H]
    exact mul_le_mul_of_nonneg_right h hv
  · rw [if_neg he, one_mul]
    exact le_of_eq (prod_congr rfl fun i hi => by simp [pair, (mem_filter.mp hi).2, he])

theorem cross_bound (hH : 0 ≤ H) (x : I → R) (u v : G → U) :
    P.cut d H x u * P.cut d H x v / P.base x ≤
      (∏ g, if u g = v g then H else 1) * ∏ i, P.pair (x i) (u (d i)) (v (d i)) := by
  have hn : 0 ≤ (∏ g, if u g = v g then H else 1) *
      ∏ i, P.pair (x i) (u (d i)) (v (d i)) := by
    exact mul_nonneg (prod_nonneg fun _ _ => by split <;> positivity)
      (prod_nonneg fun _ _ => P.pair_nn _ _ _)
  by_cases hu : P.keep d H x u
  · refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.cut_le d H x v) (P.cut_nn d H x u))
      (show 0 ≤ P.base x from prod_nonneg fun _ _ => P.b_nn _)) ?_
    rw [cut, if_pos hu, raw, raw, base, ← prod_mul_distrib, ← prod_div_distrib,
      ← prod_fiberwise univ d, ← prod_fiberwise univ d (fun i => P.pair (x i) (u (d i)) (v (d i))),
      ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => prod_nonneg fun _ _ =>
      div_nonneg (mul_nonneg (P.f_nn _ _) (P.f_nn _ _)) (P.b_nn _))
      (fun g _ => P.fiber_bound d hH x u v hu g)
  · rw [cut, if_neg hu, zero_mul, zero_div]
    exact hn

variable [DecidableEq I]

theorem cross_mean (hH : 0 ≤ H) (u v : G → U) :
    (𝔼 x, P.cut d H x u * P.cut d H x v / P.base x) ≤
      ∏ g, if u g = v g then H else 1 := by
  refine le_trans (avg_le fun x => P.cross_bound d hH x u v) ?_
  rw [← mul_expect, avg_coords (fun i x => P.pair x (u (d i)) (v (d i)))]
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => by split <;> positivity)
  simpa only [prod_const_one] using prod_le_prod
    (f := fun i : I => 𝔼 x, P.pair x (u (d i)) (v (d i))) (g := fun _ => (1:ℝ))
    (s := univ) (fun _ _ => expect_nonneg fun _ _ => P.pair_nn _ _ _)
    (fun _ _ => P.pair_mean _ _)

variable [Fintype U] [Nonempty U]

private theorem seed_bound (H : ℝ) (u : U) :
    (𝔼 v, if u = v then H else 1) ≤ 1 + H / Fintype.card U := by
  refine le_trans (b := 𝔼 v : U, ((1:ℝ) + if u = v then H else 0)) ?_ ?_
  · apply avg_le
    intro v
    split <;> linarith
  rw [expect_add_distrib, Fintype.expect_const]
  simp only [Fintype.expect_eq_sum_div_card, sum_ite_eq, mem_univ, ite_true, le_refl]

private theorem seed_product (hH : 0 ≤ H) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : (Fintype.card G : ℝ) * (H / Fintype.card U) ≤ ε/2) (u : G → U) :
    (𝔼 v : G → U, ∏ g, if u g = v g then H else 1) ≤ 1 + ε := by
  rw [avg_coords (fun g v => if u g = v then H else 1)]
  refine le_trans ?_ (power_small (by positivity) he he' _ hs)
  rw [← card_univ (α := G), ← prod_const]
  exact prod_le_prod (fun _ _ => expect_nonneg fun _ _ => by split <;> positivity)
    (fun _ _ => seed_bound H _)

theorem cut_second (hH : 0 ≤ H) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hs : (Fintype.card G : ℝ) * (H / Fintype.card U) ≤ ε/2) :
    (𝔼 x, (𝔼 u, P.cut d H x u)^2 / P.base x) ≤ 1 + ε := by
  simp only [pow_two, Fintype.expect_mul_expect, expect_div]
  rw [expect_comm]
  apply avg_bound
  intro u
  rw [expect_comm]
  exact le_trans (avg_le fun v => P.cross_mean d hH u v) (seed_product hH he he' hs u)

end Bridge.Law

end

end Part

/- Bridge.Batch -/
section Part

/-!
# A comparison for one location with a power moment

After clipping, we compare the second moment with the reference density.
The two error terms are the discarded mass and the seed collisions.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

structure Accuracy (groups seeds : ℕ) (C p H ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  threshold : 0 < H
  tail : (groups:ℝ) * (Real.exp C / H^(p-1)) ≤ ε^2/8
  collision : (groups:ℝ) * (H / seeds) ≤ ε^2/16

variable {X : Type} [Fintype X] {ε : ℝ}

theorem clipped_compare {a c b : X → ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hz : ∀ x, b x = 0 → c x = 0)
    (hma : (𝔼 x, a x) = 1) (hmb : (𝔼 x, b x) = 1)
    (hle : ∀ x, c x ≤ a x)
    (hl : (𝔼 x, (a x - c x)) ≤ ε^2/8)
    (hc : (𝔼 x, (c x)^2 / b x) ≤ 1 + ε^2/8) :
    (𝔼 x, |a x - b x|) ≤ ε := by
  have hh := avg_le (fun x => point_chi (t := ε/2) (hb x) (hz x))
  rw [← mul_expect, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    ← mul_expect, hmb] at hh
  have tri := avg_le (fun x => abs_sub_le (a x) (c x) (b x))
  simp_rw [fun x => abs_of_nonneg (sub_nonneg.mpr (hle x)), expect_add_distrib] at tri
  have h' := mul_le_mul_of_nonneg_left hl he.le
  rw [expect_sub_distrib, hma] at hl h' tri
  apply le_of_mul_le_mul_left _ he
  linarith [sq_nonneg ε, mul_le_mul_of_nonneg_left tri he.le,
    mul_le_mul_of_nonneg_right he' (sq_nonneg ε)]

namespace Law

variable {I G R U : Type} [Fintype I] [Fintype R] [Fintype G] [Fintype U]
  [DecidableEq G] [DecidableEq U] [DecidableEq I] [Nonempty U]
  {p l C H : ℝ} (P : Law R U p l) (d : I → G)

theorem compare (hp : 1 < p) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C)
    (ha : Accuracy (Fintype.card G) (Fintype.card U) C p H ε) :
    (𝔼 x, |(𝔼 u, P.raw d x u) - P.base x|) ≤ ε := by
  refine clipped_compare (c := fun x => 𝔼 u, P.cut d H x u) ha.pos ha.small
    (fun _ => prod_nonneg fun _ _ => P.b_nn _) ?_ ?_ ?_
    (fun _ => avg_le fun _ => P.cut_le _ _ _ _) ?_
    (P.cut_second d ha.threshold.le (by positivity) (by nlinarith [ha.pos, ha.small]) ?_)
  · intro x hx
    obtain ⟨i,hi,he⟩ := prod_eq_zero_iff.mp hx
    apply expect_eq_zero
    intro u _
    unfold cut
    split
    · exact prod_eq_zero hi (P.support _ he _)
    · rfl
  · rw [expect_comm]
    have hm (u : G → U) : (𝔼 x, P.raw d x u) = 1 := by
      unfold raw
      rw [avg_coords (fun i x => P.f x (u (d i)))]
      simp only [P.f_mean, prod_const_one]
    simp only [hm, Fintype.expect_const]
  · unfold base
    rw [avg_coords (fun _ x => P.b x)]
    simp only [P.b_mean, prod_const_one]
  · simp_rw [← expect_sub_distrib]
    rw [expect_comm]
    exact avg_bound fun u => (P.loss_mean d hp ha.threshold hl hc u).trans ha.tail
  · linarith [ha.collision]

end Law
end Bridge

end

end Part

/- Bridge.Channel -/
section Part

/-!
# Affine seeds with a local power bound

The environment, output word and affine map together are one slot.
Single tickets are uniform and two distinct seeds produce independent
tickets. We need the power bound only after averaging the environment.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {X Z W I G : Type} [Fintype X] [Fintype Z] [Fintype W]
  [Fintype I] [Fintype G] {p l l' H C ε : ℝ} {k t : ℕ}

theorem power_bound (a b : X → ℝ) (hp : p ∈ Set.Ioc (1:ℝ) 2)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ma : (𝔼 x, a x) = 1) (mb : (𝔼 x, b x) = 1)
    (hl : (𝔼 x, |a x - b x|^p / (b x)^(p-1)) ≤ l) :
    (𝔼 x, (a x)^p / (b x)^(p-1)) ≤ 1 + l := by
  refine le_trans (avg_le fun x => rpow_density hp (ha x) (hb x)) ?_
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect,
    expect_sub_distrib, ma, mb]
  linarith

variable [Nonempty Z]

theorem channel_compare [DecidableEq G] [DecidableEq I] (d : I → G)
    (q : Channel Z W t l') (hp : p ∈ Set.Ioc (1:ℝ) 2) (hl : 0 ≤ l)
    (hv : (𝔼 z, 𝔼 w, 𝔼 v, |q.a z v w - q.b z w| ^ p / (q.b z w)^(p-1)) ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C)
    (ha : Accuracy (Fintype.card G) (Fintype.card (Seed k)) C p H ε) :
    (𝔼 z : I → Z, 𝔼 w : I → W, 𝔼 r : I → Gen k t,
       |(𝔼 u : G → Seed k, ∏ i, q.a (z i) (ticket (r i) (u (d i))) (w i)) -
          ∏ i, q.b (z i) (w i)|) ≤ ε := by
  let f (x : Z × W × Gen k t) (u : Seed k) := q.a x.1 (ticket x.2.2 u) x.2.1
  let b (x : Z × W × Gen k t) := q.b x.1 x.2.1
  have fm (u : Seed k) : (𝔼 x, f x u) = 1 := by
    simp only [f, avg_product (I := Z), avg_product (I := W)]
    refine (avg_ext (g := fun _ => 1) ?_).trans (Fintype.expect_const _)
    intro z
    rw [expect_comm]
    simp only [q.norm, Fintype.expect_const]
  have bm : (𝔼 x, b x) = 1 := by
    simp only [avg_product, b, Fintype.expect_const, q.b_norm]
  have mm (u v : Seed k) (h : u ≠ v) :
      (𝔼 x, f x u * f x v / b x) ≤ 1 := by
    simp only [avg_product (I := Z), avg_product (I := W), f, b]
    simpa only [if_neg h] using q.cross u v
  have pm (u : Seed k) : (𝔼 x, (f x u)^p / (b x)^(p-1)) ≤ 1 + l := by
    refine power_bound (fun x => f x u) b hp (fun _ => q.nn _ _ _)
      (fun _ => q.b_nn _ _) (fm u) bm ?_
    have h (z : Z) (w : W) := ticket_uniform u
      (fun v => |q.a z v w - q.b z w| ^ p / (q.b z w)^(p-1))
    simp only [avg_product (I := Z), avg_product (I := W), f, b, h]
    exact hv
  let P : Law (Z × W × Gen k t) (Seed k) p l :=
    ⟨f,b,fun _ _ => q.nn _ _ _,fun _ => q.b_nn _ _,
      fun x hx _ => q.vanishes x.1 x.2.1 hx _,fm,bm,mm,pm⟩
  have h := P.compare d hp.1 hl hc ha
  rw [avg_pairs] at h
  simp_rw [avg_pairs (I := I) (A := W) (B := Gen k t)] at h
  exact h

end Bridge

end

end Part

/- Bridge.Hybrid -/
section Part

/-!
# Replacing independent tickets by one fixed design

Order the locations by increasing height. A local influence estimate
holds for any order within the same level. Each replacement costs the
specified accuracy in expected absolute error over the design.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J I W : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype W] {k t : ℕ} {C p H ε : ℝ} {l : J → ℝ}

structure Valid (b : Batches J I) (C p : ℝ) (l : J → ℝ) (k : ℕ) (H ε : ℝ) : Prop where
  size : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l j ≤ C
  accuracy : ∀ j, Accuracy (b.groups j) (Fintype.card (Seed k)) C p H ε
  total : (Fintype.card J : ℝ) * ε ≤ 1/10000

theorem hybrid [Nonempty W] (b : Batches J I) (height : J → ℕ)
    (f : Draw J t → W → ℝ) (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (hp : p ∈ Set.Ioc (1:ℝ) 2) (hl : ∀ j, 0 ≤ l j)
    (hv : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) → influence p f E j ≤ l j)
    (hb : Valid b C p l k H ε) :
    (𝔼 q : Design J I k t, 𝔼 w,
      |b.joint f q w - ∏ i : I, 𝔼 z, f z (w i)|) ≤ 1/10000 := by
  let g (E : Finset J) := 𝔼 q : Design J I k t, 𝔼 w,
      |b.joint f q w - b.joint (mix f E) q w|
  have empty : g ∅ = 0 := by
    have h : mix f ∅ = f := by funext z w; simp [mix]
    simp [g, h]
  have step (E : Finset J) (j : J) (hj : j ∉ E)
      (hsml : ∀ i, height i < height j → i ∈ E) :
      g (insert j E) ≤ g E + ε := by
    let h := localChannel f hn hm E j hj (le_refl _)
    have hsj : Accuracy (Fintype.card (Fin (b.groups j))) (Fintype.card (Seed k)) C p H ε :=
      by simpa using hb.accuracy j
    have hpow : (𝔼 z, 𝔼 w, 𝔼 v, |h.a z v w - h.b z w| ^ p / (h.b z w)^(p-1)) ≤ l j := by
      have hh := hv E j hj hsml
      unfold influence at hh
      rw [← resample_const j (fun z : J → Bits t =>
        𝔼 w, |mix f E z w - mix f (insert j E) z w| ^ p / (mix f (insert j E) z w)^(p-1))] at hh
      simp_rw [mix_stable, expect_comm (univ : Finset (Bits t)) (univ : Finset W)] at hh
      exact hh
    have step' := b.step j (mix f E) (mix f (insert j E)) (mix_stable f E j)
      ε (channel_compare (b.bucket j) h hp (hl j) hpow (hb.size j) hsj)
    refine le_trans ?_ (add_le_add_right step' (g E))
    unfold g
    simp_rw [← expect_add_distrib]
    exact avg_le fun _ => avg_le fun _ => abs_sub_le _ _ _
  have full (q : Design J I k t) (w : I → W) :
      b.joint (mix f univ) q w = ∏ i : I, 𝔼 z, f z (w i) := by
    simp [Batches.joint, mix]
  have all := telescope height empty step
  unfold g at all
  simp_rw [full] at all
  exact all.trans hb.total

end Bridge

end

end Part

/- Bridge.Pulse -/
section Part

/-!
# Comparing independent pulses to the background

We use the pulsed distribution in the denominator of the second moment.
Its density dominates half the sum of the background density and the
pulse probability, so a truncated inverse estimate suffices.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {I W : Type} [Fintype W] [Nonempty W] [Fintype I] [DecidableEq I] {r C η : ℝ}

theorem pulse_bound (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) {x : ℝ} (hx : 0 ≤ x) :
    x^2 / blend r x ≤ x + r*(x-1) + r^2*(2*(x + (x+r)⁻¹)) := by
  have hr0 := hr.1
  have hr1 := hr.2
  have h : 0 < blend r x := add_pos_of_pos_of_nonneg hr0
    (mul_nonneg (by linarith) hx)
  have he : x^2 / blend r x = x + r*(x-1) + r^2*((x-1)^2 / blend r x) := by
    field_simp
    unfold blend
    ring
  rw [he]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _
  have hh : x+r ≤ 2*blend r x := by unfold blend; nlinarith
  rw [div_le_iff₀ h, mul_comm 2 (x+_), mul_assoc]
  refine le_trans (b := (x + (x+r)⁻¹)*(x+r)) ?_
    (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [add_mul, inv_mul_cancel₀ (by positivity)]
  nlinarith

theorem independent (f : W → ℝ) (hf : ∀ w, 0 ≤ f w)
    (hm : (𝔼 w, f w) = 1) (hi : (𝔼 w, (f w + r)⁻¹) ≤ C)
    (hC : 1 ≤ C) (hr : r ∈ Set.Ioc (0:ℝ) (1/2))
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → W, |(∏ i, f (w i)) - ∏ i, blend r (f (w i))|) ≤ 1/5000 := by
  have hC0 : 0 ≤ C := by linarith
  have hb (w : W) : 0 < blend r (f w) := add_pos_of_pos_of_nonneg hr.1
    (mul_nonneg (by linarith [hr.2]) (hf w))
  have step : (𝔼 w, f w ^ 2 / blend r (f w)) ≤ 1 + r^2 * (2*(C+1)) := by
    refine le_trans (avg_le fun w => pulse_bound hr (hf w)) ?_
    simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib,
      Fintype.expect_const, hm]
    nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg r)]
  apply chi_bound (by norm_num) (fun w => prod_nonneg fun _ _ => (hb _).le)
  · intro w hw
    exact ((prod_pos (fun i (_ : i ∈ (univ : Finset I)) => hb (w i))).ne' hw).elim
  · rw [avg_coords (fun (_ : I) w => f w)]
    simp only [hm, prod_const_one]
  · rw [avg_coords (fun (_ : I) w => blend r (f w))]
    simp only [blend_avg, hm, blend_one, prod_const_one]
  simp only [← prod_pow, ← prod_div_distrib]
  rw [avg_coords (fun (_ : I) w => f w^2 / blend r (f w)), prod_const, card_univ]
  exact (pow_le_pow_left₀ (expect_nonneg fun w _ => div_nonneg (sq_nonneg _) (hb w).le)
    step _).trans (power_small (by positivity)
      (by norm_num) (by norm_num) _ ht)

end Bridge

end

end Part

/- Bridge.Pairwise -/
section Part

/-! # The untruncated second moment for affine sampling

For each group, two independent seeds coincide with probability 2⁻ᵏ.
A coincidence costs at most exp(C), while unequal seeds give independent
tickets. We average the discrepancy over public affine maps. A reference
density may vanish, in which case every corresponding conditional density
also vanishes.
-/

noncomputable section
namespace Bridge.Pairwise

open Disclosure Finset
open scoped Classical BigOperators

variable {I G R U Z W J : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype R] [Fintype U] [DecidableEq U] [Nonempty U] [Fintype Z] [Nonempty Z]
  [Fintype W] [Fintype J] [DecidableEq J] {l C ε : ℝ} {k t : ℕ}

omit [DecidableEq I] [Fintype G] in
/-- Derive the group hypothesis from a common upper bound S on group sizes. -/
theorem group_cost (d : I → G) {S : ℕ} (hS : 0 < S)
    (hd : ∀ g, (univ.filter fun i => d i = g).card ≤ S) (hl : 0 ≤ l) (hv : l ≤ C / S) :
    ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C := by
  intro g
  calc
    _ ≤ (S : ℝ) * l := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd g)) hl
    _ ≤ C := by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (S : ℝ))).mp hv

omit [DecidableEq I] in
private theorem collisions (d : I → G) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) (u : G → U) :
    (𝔼 v : G → U, ∏ i : I, if u (d i) = v (d i) then 1 + l else 1) ≤
      (1 + Real.exp C / Fintype.card U) ^ Fintype.card G := by
  let size (g : G) := (univ.filter fun i => d i = g).card
  have he (v : G → U) :
      (∏ i : I, if u (d i) = v (d i) then 1 + l else 1) =
        ∏ g : G, (if u g = v g then 1 + l else 1) ^ size g := by
    rw [← prod_fiberwise univ d]
    refine prod_congr rfl fun g _ => ?_
    unfold size
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he]
  rw [avg_coords (fun g v => (if u g = v then 1 + l else 1) ^ size g),
    ← card_univ (α := G), ← prod_const]
  refine prod_le_prod ?_ fun g _ => one_bucket (size g) hl (hc g) (u g)
  exact fun _ _ => expect_nonneg fun _ _ => by split <;> positivity

private theorem raw (d : I → G) (f : R → U → ℝ) (b : R → ℝ)
    (hf : ∀ x u, 0 ≤ f x u) (hb : ∀ x, 0 ≤ b x)
    (hz : ∀ x, b x = 0 → ∀ u, f x u = 0)
    (hm : ∀ u, (𝔼 x, f x u) = 1) (hm' : (𝔼 x, b x) = 1)
    (hl : 0 ≤ l) (hv : ∀ u v, (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1 + l else 1)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) :
    (𝔼 x : I → R, (compressed d f x - ∏ i, b (x i)) ^ 2 / ∏ i, b (x i)) ≤
      (1 + Real.exp C / Fintype.card U) ^ Fintype.card G - 1 := by
  have h₂ : (𝔼 x : I → R, compressed d f x ^ 2 / ∏ i, b (x i)) ≤
      (1 + Real.exp C / Fintype.card U) ^ Fintype.card G := by
    rw [second_moment]
    refine avg_bound fun u => le_trans ?_ (collisions d hl hc u)
    exact avg_le fun _ => prod_le_prod
      (fun _ _ => expect_nonneg fun x _ => div_nonneg (mul_nonneg (hf _ _) (hf _ _)) (hb x))
      (fun _ _ => hv _ _)
  have h₁ : (𝔼 x, compressed d f x) = 1 := by
    unfold compressed
    rw [expect_comm]
    have h (u : G → U) : (𝔼 x : I → R, ∏ i, f (x i) (u (d i))) = 1 := by
      rw [avg_coords (fun i x => f x (u (d i)))]
      simp only [hm, prod_const_one]
    simp only [h, Fintype.expect_const]
  have h₀ : (𝔼 x : I → R, ∏ i, b (x i)) = 1 := by
    rw [avg_coords (fun _ x => b x)]
    simp only [hm', prod_const_one]
  have he (x : I → R) :
      (compressed d f x - ∏ i, b (x i)) ^ 2 / ∏ i, b (x i) =
      compressed d f x ^ 2 / (∏ i, b (x i)) - 2 * compressed d f x + ∏ i, b (x i) := by
    by_cases h : (∏ i, b (x i)) = 0
    · obtain ⟨i, hi, hi'⟩ := prod_eq_zero_iff.mp h
      have ha : compressed d f x = 0 :=
        expect_eq_zero fun _ _ => prod_eq_zero hi (hz _ hi' _)
      simp [h, ha]
    · field_simp
      ring
  simp_rw [he, expect_add_distrib, expect_sub_distrib, ← mul_expect, h₁, h₀]
  linarith

/-- Chi-squared divergence for all groups of one channel at once, averaged
over independent environments z and independent affine maps r. -/
theorem channel (d : I → G) (q : Channel Z W t l) (hl : 0 ≤ l)
    (hc : ∀ g, ((univ.filter fun i => d i = g).card : ℝ) * l ≤ C) :
    (𝔼 z : I → Z, 𝔼 w : I → W, 𝔼 r : I → Gen k t,
      ((𝔼 u : G → Seed k, ∏ i, q.a (z i) (ticket (r i) (u (d i))) (w i)) -
        ∏ i, q.b (z i) (w i)) ^ 2 / ∏ i, q.b (z i) (w i)) ≤
      (1 + Real.exp C / 2 ^ k) ^ Fintype.card G - 1 := by
  let f (x : Z × W × Gen k t) (u : Seed k) := q.a x.1 (ticket x.2.2 u) x.2.1
  let b (x : Z × W × Gen k t) := q.b x.1 x.2.1
  have fm (u : Seed k) : (𝔼 x, f x u) = 1 := by
    simp only [f, avg_product (I := Z), avg_product (I := W)]
    refine (avg_ext (g := fun _ => 1) ?_).trans (Fintype.expect_const _)
    intro z
    rw [expect_comm]
    simp only [q.norm, Fintype.expect_const]
  have bm : (𝔼 x, b x) = 1 := by
    simp only [avg_product, b, Fintype.expect_const, q.b_norm]
  have h (u v : Seed k) :
      (𝔼 x, f x u * f x v / b x) ≤ if u = v then 1 + l else 1 := by
    simp only [avg_product (I := Z), avg_product (I := W), f, b]
    exact q.cross u v
  have hh := raw d f b (fun _ _ => q.nn _ _ _) (fun _ => q.b_nn _ _)
    (fun x hx _ => q.vanishes x.1 x.2.1 hx _) fm bm hl h hc
  rw [avg_pairs, card_seed, Nat.cast_pow, Nat.cast_ofNat] at hh
  simp_rw [avg_pairs (I := I) (A := W) (B := Gen k t)] at hh
  exact hh

section Transfer

variable (b : Batches J I) (j : J) (a c : Draw J t → W → ℝ)

private def loss (z : I → Draw J t) (w : I → W) (r : I → Gen k t) : ℝ :=
  (b.delta j a c z w r) ^ 2 / ∏ i, c (z i) (w i)

omit [Fintype W] in
/-- Keep all seeds fixed. The current affine maps can be refreshed because
the current tickets in z are ignored by both terms. The remaining tickets
then become an independent array upon averaging the other maps. -/
private theorem fresh (hc : ∀ z l w, c (Function.update z j l) w = c z w)
    (u : b.Seeds k) (w : I → W) :
    (𝔼 q : Design J I k t, loss b j a c (b.draw q u) w (q j)) =
      𝔼 z : I → Draw J t, 𝔼 r : I → Gen k t, loss b j a c z w r := by
  have he (q : Design J I k t) (r : I → Gen k t) :
      loss b j a c (b.draw (Function.update q j r) u) w (Function.update q j r j) =
        loss b j a c (b.draw q u) w r := by
    rw [loss, b.delta_update j a c hc]
    simp only [loss, b.draw_replace, hc]
  rw [← resample_const j (fun q : Design J I k t => loss b j a c (b.draw q u) w (q j))]
  simp_rw [he]
  exact b.draw_uniform u fun z => 𝔼 r : I → Gen k t, loss b j a c z w r

private theorem average_design (hn : ∀ z w, 0 ≤ c z w)
    (hz : ∀ z w, c z w = 0 → ∀ v, a (Function.update z j v) w = 0)
    (hc : ∀ z l w, c (Function.update z j l) w = c z w) :
    (𝔼 q : Design J I k t, 𝔼 w, (b.joint a q w - b.joint c q w) ^ 2 / b.joint c q w) ≤
      𝔼 z : I → Draw J t, 𝔼 w, 𝔼 r : I → Gen k t, loss b j a c z w r := by
  have h (q : Design J I k t) (w : I → W) :
      (b.joint a q w - b.joint c q w) ^ 2 / b.joint c q w ≤
        𝔼 u : b.Seeds k, loss b j a c (b.draw q u) w (q j) := by
    rw [b.joint_sub j a c]
    refine Tree.avg_sq_div (fun u => b.delta j a c (b.draw q u) w (q j))
      (fun u => ∏ i, c (b.draw q u i) (w i)) (fun _ => prod_nonneg fun _ _ => hn _ _) ?_
    intro u hu
    unfold Batches.delta
    rw [hu, sub_zero]
    obtain ⟨i, hi, hi'⟩ := prod_eq_zero_iff.mp hu
    exact expect_eq_zero fun _ _ => prod_eq_zero hi (hz _ _ hi' _)
  refine (avg_le fun q => avg_le fun w => h q w).trans ?_
  rw [expect_comm]
  simp_rw [expect_comm (univ : Finset (Design J I k t)) (univ : Finset (b.Seeds k))]
  rw [expect_comm]
  apply avg_bound
  intro u
  simp_rw [fresh b j a c hc u]
  rw [expect_comm]

end Transfer

theorem influence_two (f : Draw J t → W → ℝ) (E : Finset J) (j : J) :
    influence 2 f E j = oneStep f E j := by
  simp only [influence, oneStep, Real.rpow_two, sq_abs,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- At one location compare the actual mixtures over all seeds, with the
same public design on the two sides. The previous locations E have already
been averaged. Only the local influence averaged over the environment is used. -/
theorem location (b : Batches J I) (f : Draw J t → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (E : Finset J) (j : J) (hj : j ∉ E) (hl : 0 ≤ l) (hv : influence 2 f E j ≤ l)
    (hc : ∀ g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l ≤ C) :
    (𝔼 q : Design J I k t, 𝔼 w,
      (b.joint (mix f E) q w - b.joint (mix f (insert j E)) q w) ^ 2 /
        b.joint (mix f (insert j E)) q w) ≤
      (1 + Real.exp C / 2 ^ k) ^ b.groups j - 1 := by
  rw [influence_two] at hv
  let a := localChannel f hn hm E j hj hv
  refine (average_design b j (mix f E) (mix f (insert j E)) a.b_nn a.vanishes
    (mix_stable f E j)).trans ?_
  have h := channel (k := k) (b.bucket j) a hl hc
  rw [Fintype.card_fin] at h
  exact h

section Shifts

variable [AddGroup W]

/-- At each fixed design a common translation is a permutation of all the
label words. The translation can therefore depend on all public maps. -/
theorem shifted_mean (s : Design J I k t → I → W) (f : Design J I k t → (I → W) → ℝ) :
    (𝔼 q, 𝔼 w, f q (w + s q)) = 𝔼 q, 𝔼 w, f q w :=
  avg_ext fun q => avg_shift (s q) (f q)

theorem location_shift (b : Batches J I) (f : Draw J t → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (E : Finset J) (j : J) (hj : j ∉ E) (hl : 0 ≤ l) (hv : influence 2 f E j ≤ l)
    (hc : ∀ g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * l ≤ C)
    (s : Design J I k t → I → W) :
    (𝔼 q, 𝔼 w, (b.joint (mix f E) q (w + s q) -
        b.joint (mix f (insert j E)) q (w + s q)) ^ 2 /
        b.joint (mix f (insert j E)) q (w + s q)) ≤
      (1 + Real.exp C / 2 ^ k) ^ b.groups j - 1 := by
  rw [shifted_mean s (fun q w => (b.joint (mix f E) q w -
    b.joint (mix f (insert j E)) q w) ^ 2 / b.joint (mix f (insert j E)) q w)]
  exact location b f hn hm E j hj hl hv hc

/-- Sum the untruncated L¹ comparison over all locations. This is the
second-moment hybrid with the influence convention of the staged tree.
Every translation is fixed given the design and public data, independently
of the private seeds still being averaged. -/
theorem hybrid (b : Batches J I) (height : J → ℕ) (f : Draw J t → W → ℝ)
    (hn : ∀ z w, 0 ≤ f z w) (hm : ∀ z, (𝔼 w, f z w) = 1)
    (L : J → ℝ) (hl : ∀ j, 0 ≤ L j)
    (hv : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) → influence 2 f E j ≤ L j)
    (hc : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * L j ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : ∀ j, (b.groups j : ℝ) * (Real.exp C / 2 ^ k) ≤ ε^2/2)
    (s : Design J I k t → I → W) :
    (𝔼 q, 𝔼 w, |b.joint f q (w + s q) - ∏ i : I, 𝔼 z, f z ((w + s q) i)|) ≤
      Fintype.card J * ε := by
  rw [shifted_mean s (fun q w => |b.joint f q w - ∏ i : I, 𝔼 z, f z (w i)|)]
  refine Disclosure.hybrid b height f hn hm L hl ?_ hc he he' ?_
  · simpa only [influence_two] using hv
  · simpa only [card_seed, Nat.cast_pow, Nat.cast_ofNat] using hs

/-- A single design works for both secret values and every public translation.
Choose it using only the two untranslated discrepancies. -/
theorem fixed_design (b : Batches J I) (height : J → ℕ)
    (f : Bool → Draw J t → W → ℝ) (hn : ∀ a z w, 0 ≤ f a z w)
    (hm : ∀ a z, (𝔼 w, f a z w) = 1) (L : J → ℝ) (hl : ∀ j, 0 ≤ L j)
    (hv : ∀ a E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
      influence 2 (f a) E j ≤ L j)
    (hc : ∀ j g, ((univ.filter fun i => b.bucket j i = g).card : ℝ) * L j ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : ∀ j, (b.groups j : ℝ) * (Real.exp C / 2 ^ k) ≤ ε^2/2) :
    ∃ q : Design J I k t, ∀ a : Bool, ∀ s : I → W,
      (𝔼 w, |b.joint (f a) q (w + s) - ∏ i : I, 𝔼 z, f a z ((w + s) i)|) ≤
        2 * (Fintype.card J * ε) := by
  let err (a : Bool) (q : Design J I k t) :=
    𝔼 w, |b.joint (f a) q w - ∏ i : I, 𝔼 z, f a z (w i)|
  have h (a : Bool) : (𝔼 q, err a q) ≤ Fintype.card J * ε := by
    simpa only [add_zero] using
      hybrid b height (f a) (hn a) (hm a) L hl (hv a) hc he he' hs (fun _ => 0)
  have both : (𝔼 q, (err false q + err true q)) ≤ 2 * (Fintype.card J * ε) := by
    rw [expect_add_distrib, two_mul]
    exact add_le_add (h false) (h true)
  obtain ⟨q, _, hq⟩ := exists_le_of_expect_le univ_nonempty both
  refine ⟨q, fun a s => ?_⟩
  rw [avg_shift s (fun w => |b.joint (f a) q w - ∏ i : I, 𝔼 z, f a z (w i)|)]
  have nn (a : Bool) : 0 ≤ err a q := expect_nonneg fun _ _ => abs_nonneg _
  change err a q ≤ _
  cases a
  · exact (le_add_of_nonneg_right (nn true)).trans hq
  · exact (le_add_of_nonneg_left (nn false)).trans hq

end Shifts

end Bridge.Pairwise

end

end Part

/- Bridge.Privacy -/
section Part

/-!
# One public design for all rows, addresses and secrets

At the second moment we use the affine seed-pair comparison directly.
For other powers we use the clipped comparison. We choose a single
design good at rates zero and r. The independent distributions are close by
the truncated inverse bound.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I : Type} [Fintype W] [Nonempty W] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I] {t k : ℕ} {P : Model J W t} {C η p r H ε : ℝ}
  {height : J → ℕ} {l : J → ℝ}

private theorem pairwise_accuracy {g M : ℕ} (a : Accuracy g M C 2 H ε) :
    (g:ℝ) * (Real.exp C / M) ≤ ε^2/2 := by
  by_cases hg : g = 0
  · rw [hg, Nat.cast_zero, zero_mul]
    positivity
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hg
  have h := a.tail
  rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one] at h
  have hH := a.threshold
  have he : Real.exp C / H ≤ 1 :=
    (le_mul_of_one_le_left (by positivity) hg').trans
      (h.trans (by nlinarith [a.small,a.pos]))
  have he' : Real.exp C ≤ H := (div_le_one hH).mp he
  refine le_trans (b := (g:ℝ) * (H / M))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he' (by positivity))
      (by positivity)) ?_
  exact a.collision.trans (by nlinarith [sq_nonneg ε])

theorem signal_compare (hp : Bounds P C η) (hv : Privacy P C p r height l)
    {r' : ℝ} (hr : r' ∈ Set.Ico (0:ℝ) 1) (b : Batches J I) (hb : Valid b C p l k H ε) :
    (𝔼 q : Design J I k t, 𝔼 w : I → Full W,
      |b.joint (P.signal r' 1) q w - ∏ i : I, 𝔼 z, P.signal r' 1 z (w i)|) ≤ 1/10000 := by
  have hn : ∀ z w, 0 ≤ P.signal r' 1 z w :=
    fun z w => blend_nn ⟨hr.1,hr.2.le⟩ (hp.nonneg _ _ _)
  have he : ∀ E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
      influence p (P.signal r' 1) E j ≤ l j :=
    fun E j hj hs => (influence_blend hv.power.1 hr (P.density 1) (hp.nonneg _) E j hj).trans
      (hv.step E j hj hs)
  by_cases h : p = 2 ∧ Nonempty J
  · obtain ⟨rfl,⟨j⟩⟩ := h
    have a := hb.accuracy j
    refine le_trans (Disclosure.hybrid b height _ hn (signal_mean hp _ _) l hv.nonneg ?_
      hb.size a.pos a.small fun i => pairwise_accuracy (hb.accuracy i)) hb.total
    simpa only [Pairwise.influence_two] using he
  · exact hybrid b height _ hn (signal_mean hp _ _) hv.power hv.nonneg he hb

def Model.reference (P : Model J W t) (r : ℝ) (w : I → Full W) : ℝ :=
  ∏ i, 𝔼 z, P.signal r 1 z (w i)

def approxError (P : Model J W t) (r : ℝ) (b : Batches J I) (q : Design J I k t) : ℝ :=
  𝔼 w : I → Full W, |b.joint (P.signal r 1) q w - P.reference r w|

theorem reference_private (hp : Bounds P C η) (hv : Privacy P C p r height l)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → Full W, |P.reference 0 w - P.reference r w|) ≤ 1/5000 := by
  have hm : (𝔼 w, 𝔼 z, P.density 1 z w) = 1 := by
    rw [expect_comm]
    simp only [hp.avg, Fintype.expect_const]
  simp only [Model.reference, Model.signal, blend_avg, blend_zero]
  exact independent (fun w : Full W => 𝔼 z, P.density 1 z w)
    (fun _ => expect_nonneg fun _ _ => hp.nonneg _ _ _) hm hv.inverse hp.one_le hv.rate ht

theorem private_design (hp : Bounds P C η) (hv : Privacy P C p r height l)
    (b : Batches J I) (hb : Valid b C p l k H ε)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    ∃ q : Design J I k t,
      (𝔼 w : I → Full W, |b.joint (P.signal 0 1) q w - b.joint (P.signal r 1) q w|) ≤
        1/1000 := by
  have h : (𝔼 q : Design J I k t, (approxError P 0 b q + approxError P r b q))
      ≤ 1/10000 + 1/10000 := by
    rw [expect_add_distrib]
    exact add_le_add (signal_compare hp hv (by constructor <;> norm_num) b hb)
      (signal_compare hp hv ⟨hv.rate.1.le, by linarith [hv.rate.2]⟩ b hb)
  obtain ⟨q,_,h⟩ := exists_le_of_expect_le univ_nonempty h
  refine ⟨q,?_⟩
  have br (w : I → Full W) :
      |b.joint (P.signal 0 1) q w - b.joint (P.signal r 1) q w| ≤
      |b.joint (P.signal 0 1) q w - P.reference 0 w| +
      |b.joint (P.signal r 1) q w - P.reference r w| +
      |P.reference 0 w - P.reference r w| := by
    have h1 := abs_sub_le (b.joint (P.signal 0 1) q w) (P.reference 0 w)
      (b.joint (P.signal r 1) q w)
    have h2 := abs_sub_le (P.reference 0 w) (P.reference r w) (b.joint (P.signal r 1) q w)
    rw [abs_sub_comm (P.reference r w)] at h2
    linarith
  have hp' := reference_private hp hv ht
  have le := avg_le br
  simp only [expect_add_distrib] at le
  unfold approxError at h
  linarith

/-- The selected design works simultaneously under every common
translation. This includes every address and every publication of Bob's masked blocks. -/
theorem private_design_shift [AddCommGroup W] (hp : Bounds P C η)
    (hv : Privacy P C p r height l) (b : Batches J I) (hb : Valid b C p l k H ε)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2) :
    ∃ q : Design J I k t, ∀ v : I → Full W,
      (𝔼 w : I → Full W,
        |b.joint (P.signal 0 1) q (w+v) - b.joint (P.signal r 1) q (w+v)|) ≤ 1/1000 := by
  obtain ⟨q,hq⟩ := private_design hp hv b hb ht
  refine ⟨q, fun v => ?_⟩
  exact (Disclosure.avg_shift v
    (fun z => |b.joint (P.signal 0 1) q z - b.joint (P.signal r 1) q z|)).trans_le hq

end Bridge

end

end Part

/- Bridge.Switch -/
section Part

/-!
# Sampling the common prefix choice

Each control contains the batch seeds and one prefix decision per slot.
The expected number of constrained bits is bounded even when a rare
choice constrains nearly every path.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I : Type} {t k : ℕ} {P : Model J W t} {C η r : ℝ}

abbrev Control (b : Batches J I) (k : ℕ) := b.Seeds k × (I → Bool)

namespace Model

def flag (P : Model J W t) (D : Draw J t) (a : Bool) : ℝ :=
  if a then P.skip D else 1 - P.skip D

def fixed (P : Model J W t) (θ : F) (D : Draw J t) (a : Bool) (w : Full W) : ℝ :=
  if a then P.suffix (θ - w.1) D w.2 else Tree.stop w.1

def cost (P : Model J W t) (D : Draw J t) (a : Bool) : ℕ := if a then P.count D else 1

theorem flag_sum (P : Model J W t) (D : Draw J t) : ∑ a, P.flag D a = 1 := by
  rw [Fintype.sum_bool]
  simp [flag]

theorem flag_mix (P : Model J W t) (θ : F) (D : Draw J t) (w : Full W) (r : ℝ) :
    (∑ a, P.flag D a * blend r (P.fixed θ D a w)) = P.signal r θ D w := by
  rw [Fintype.sum_bool]
  simp only [flag, fixed, signal, density, blend, Bool.false_eq_true, ↓reduceIte]
  ring

variable [Fintype W]

theorem flag_nn (hp : Bounds P C η) (D : Draw J t) (a : Bool) : 0 ≤ P.flag D a := by
  cases a
  · exact sub_nonneg.mpr (hp.skip_range D).2
  · exact (hp.skip_range D).1

theorem fixed_nn (hp : Bounds P C η) (θ : F) (D : Draw J t) (a : Bool)
    (w : Full W) : 0 ≤ P.fixed θ D a w := by
  cases a
  · simp only [fixed, Tree.stop, Bool.false_eq_true, ↓reduceIte]; split <;> norm_num
  · exact hp.suffix_nonneg _ _ _

theorem fixed_avg [Nonempty W] (hp : Bounds P C η) (θ : F) (D : Draw J t) (a : Bool) :
    (𝔼 w, P.fixed θ D a w) = 1 := by
  rw [avg_product]
  cases a
  · simp only [fixed, Bool.false_eq_true, ↓reduceIte, Fintype.expect_const, stop_avg]
  · simp only [fixed, ↓reduceIte, hp.suffix_avg, Fintype.expect_const]

theorem fixed_bound (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (θ : F) (D : Draw J t) (a : Bool) (w : Full W) :
    blend r (P.fixed θ D a w) ≤ 2 ^ P.cost D a := by
  have ha := hr.1
  have hb := hr.2
  cases a
  · simp only [blend, fixed, Tree.stop, cost, Bool.false_eq_true, ↓reduceIte, pow_one]
    split <;> linarith
  · simp only [blend, fixed, cost, ↓reduceIte]
    have hi : 1 ≤ (2:ℝ)^P.count D := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (hp.suffix_bound (θ - w.1) D w.2)
      (sub_nonneg.mpr hb)]

theorem cost_mean (hp : Bounds P C η) (D : Draw J t) :
    (∑ a, P.flag D a * (P.cost D a : ℝ)) ≤ C + 1 := by
  rw [Fintype.sum_bool]
  simp only [flag,cost,Bool.false_eq_true,↓reduceIte,Nat.cast_one]
  linarith [hp.thin D, (hp.skip_range D).1]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (P : Model J W t) (b : Batches J I) (q : Design J I k t)

def prob (x : Control b k) : ℝ :=
  (∏ i, P.flag (b.draw q x.1 i) (x.2 i)) / Fintype.card (b.Seeds k)

def out (r : ℝ) (θ : F) (x : Control b k) (w : I → Full W) : ℝ :=
  ∏ i, blend r (P.fixed θ (b.draw q x.1 i) (x.2 i) (w i))

def total (x : Control b k) : ℕ := ∑ i, P.cost (b.draw q x.1 i) (x.2 i)

omit [Fintype W] in
theorem integrate (f : b.Seeds k → I → Bool → ℝ) :
    (∑ x : Control b k, P.prob b q x * ∏ i, f x.1 i (x.2 i)) =
    𝔼 u : b.Seeds k, ∏ i, ∑ a, P.flag (b.draw q u i) a * f u i a := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  simp only [prob, div_mul_eq_mul_div, ← sum_div, ← prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

omit [Fintype W] in
theorem prob_sum : ∑ x, P.prob b q x = 1 := by
  simpa only [prod_const_one, mul_one, flag_sum, Fintype.expect_const] using
    P.integrate b q (fun _ _ _ => 1)

omit [Fintype W] in
theorem out_mix (r : ℝ) (θ : F) (w : I → Full W) :
    (∑ x, P.prob b q x * P.out b q r θ x w) = b.joint (P.signal r θ) q w := by
  simpa only [out, Batches.joint, flag_mix] using
    P.integrate b q (fun u i a => blend r (P.fixed θ (b.draw q u i) a (w i)))

variable {P}

omit [DecidableEq I] in
theorem prob_nn (hp : Bounds P C η) (x : Control b k) : 0 ≤ P.prob b q x :=
  div_nonneg (prod_nonneg fun _ _ => flag_nn hp _ _) (by positivity)

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem out_nn (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (w : I → Full W) : 0 ≤ P.out b q r θ x w :=
  prod_nonneg fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _)

omit [Fintype J] [DecidableEq J] in
theorem out_avg [Nonempty W] (hp : Bounds P C η) (r : ℝ) (θ : F) (x : Control b k) :
    (𝔼 w, P.out b q r θ x w) = 1 := by
  unfold out
  rw [avg_coords (fun i w => blend r (P.fixed θ (b.draw q x.1 i) (x.2 i) w))]
  simp only [blend_avg, fixed_avg hp, blend_one, prod_const_one]

theorem total_mean (hp : Bounds P C η) :
    (∑ x, P.prob b q x * (P.total b q x : ℝ)) ≤ Fintype.card I * (C + 1) := by
  simp only [total, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  have hi (i : I) (_ : i ∈ univ) :
      (∑ x, P.prob b q x * (P.cost (b.draw q x.1 i) (x.2 i) : ℝ)) ≤ C + 1 := by
    let f (u : b.Seeds k) (j : I) (a : Bool) :=
      if i = j then (P.cost (b.draw q u j) a : ℝ) else 1
    have hu (u : b.Seeds k) (j : I) :
        (∑ a, P.flag (b.draw q u j) a * f u j a) =
        if i = j then (∑ a, P.flag (b.draw q u j) a * (P.cost (b.draw q u j) a : ℝ))
        else 1 := by
      by_cases h : i = j <;> simp [h, f, flag]
    have he := P.integrate b q f
    simp_rw [hu, prod_ite_eq, mem_univ, ite_true] at he
    have h := he.trans_le (avg_bound fun u => cost_mean hp (b.draw q u i))
    simpa only [f, prod_ite_eq, mem_univ, ite_true] using h
  simpa only [card_univ, nsmul_eq_mul] using sum_le_card_nsmul univ _ _ hi

def limit (C : ℝ) (S : ℕ) := 10000 * (⌈C⌉₊ + 1) * S + 1

def tall (P : Model J W t) (b : Batches J I) (q : Design J I k t) (C : ℝ)
    (x : Control b k) : Prop :=
  limit C (Fintype.card I) < P.total b q x

theorem tall_small (hp : Bounds P C η) :
    (∑ x, if P.tall b q C x then P.prob b q x else 0) ≤ 1/10000 := by
  have hc : 0 < (limit C (Fintype.card I) : ℝ) := by unfold limit; positivity
  apply le_of_mul_le_mul_right _ hc
  rw [sum_mul]
  refine le_trans (b := ∑ x, P.prob b q x * (P.total b q x : ℝ)) (sum_le_sum ?_)
    ((total_mean b q hp).trans ?_)
  · intro x _
    split
    · next hx =>
      have h : (limit C (Fintype.card I) : ℝ) ≤ P.total b q x := by
        exact_mod_cast (show limit C (Fintype.card I) < P.total b q x from hx).le
      exact mul_le_mul_of_nonneg_left h (prob_nn b q hp x)
    · rw [zero_mul]
      exact mul_nonneg (prob_nn b q hp x) (by positivity)
  · unfold limit
    push_cast
    linarith [mul_le_mul_of_nonneg_left (Nat.le_ceil C) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem out_bound (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (hx : ¬P.tall b q C x) (w : I → Full W) :
    P.out b q r θ x w ≤ 2 ^ limit C (Fintype.card I) := by
  refine le_trans (b := 2 ^ P.total b q x) ?_
    (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hx))
  rw [total, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _))
    (fun _ _ => fixed_bound hp hr _ _ _ _)

end Model
end Bridge

end

end Part

/- Disclosure.Privacy -/
section Part

/-!
# A fixed design for both secrets

Only the false inputs require a comparison of the affine samples with
independent ones. On a true input the estimate for the detector holds
for every draw of the local tickets.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {d k : ℕ} {r C ε : ℝ} {P : Tree.Plan}

/-- Bounds on the batch sizes and the seed length for a given accuracy. -/
structure Valid (b : Batches (Tree.Node d) I) (C ε : ℝ) (k : ℕ) : Prop where
  size : ∀ j g, (univ.filter fun i => b.bucket j i = g).card ≤ 5120 ^ Tree.depth j
  seed : ∀ j, (b.groups j : ℝ) * (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2
  pos : 0 < ε
  small : ε ≤ 1
  total : (Fintype.card (Tree.Node d) : ℝ) * ε ≤ 1/10000

theorem signal_compare (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (b : Batches (Tree.Node d) I) (hb : Valid b C ε k) :
    (𝔼 p : Design (Tree.Node d) I k 26, 𝔼 w : I → Tree.Full d,
      |b.joint (signal P r 1) p w - ∏ i : I, 𝔼 z, signal P r 1 z (w i)|) ≤ 1/10000 := by
  let l (j : Tree.Node d) := C / 5120 ^ Tree.depth j
  have c := hp.one_le
  have hc : 0 ≤ C := by linarith
  refine le_trans (hybrid b Tree.depth (signal P r 1)
    (fun z w => blend_nn hr (hp.nonneg _ _ _)) (signal_mean hp _ _) l
    (fun _ => div_nonneg hc (by positivity)) ?_ ?_ hb.pos hb.small hb.seed) hb.total
  · intro E j hj hs
    exact (oneStep_blend hr (Tree.density P 1) (hp.nonneg _) E j hj).trans (hp.variance _ j E hj hs)
  intro j g
  have h : ((univ.filter fun i => b.bucket j i = g).card : ℝ) ≤
      (5120:ℝ) ^ Tree.depth j := by exact_mod_cast hb.size j g
  unfold l
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm C]
  exact mul_le_mul_of_nonneg_right h hc

def reference (P : Tree.Plan) (r : ℝ) (w : I → Tree.Full d) : ℝ :=
  ∏ i, 𝔼 z, signal P r 1 z (w i)

def approxError (P : Tree.Plan) (r : ℝ) (b : Batches (Tree.Node d) I)
    (p : Design (Tree.Node d) I k 26) : ℝ :=
  𝔼 w : I → Tree.Full d, |b.joint (signal P r 1) p w - reference P r w|

theorem reference_private (hp : Tree.Bounds P C)
    (ht : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2) :
    (𝔼 w : I → Tree.Full d, |reference P 0 w - reference P r w|) ≤ 1/5000 := by
  have hC := hp.one_le
  have hm : (𝔼 w : Tree.Full d, 𝔼 z, Tree.density P 1 z w) = 1 := by
    rw [expect_comm]
    simp only [hp.avg, Fintype.expect_const]
  have h := independent_private (fun w : Tree.Full d => 𝔼 z, Tree.density P 1 z w)
    hp.pos hm (hp.inverse d) (by linarith) ht
  simp only [reference, signal, blend_avg, blend_zero]
  simpa only [abs_sub_comm (∏ i : I, blend r _) _] using h

/-- One public choice suffices for all addresses and all database rows. -/
theorem private_design (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (b : Batches (Tree.Node d) I) (hb : Valid b C ε k)
    (ht : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2) :
    ∃ p : Design (Tree.Node d) I k 26,
      (𝔼 w : I → Tree.Full d, |b.joint (signal P 0 1) p w - b.joint (signal P r 1) p w|) ≤
        1/1000 := by
  have h : (𝔼 p : Design (Tree.Node d) I k 26, (approxError P 0 b p + approxError P r b p))
      ≤ 1/10000 + 1/10000 := by
    rw [expect_add_distrib]
    exact add_le_add (signal_compare hp (by constructor <;> norm_num) b hb)
      (signal_compare hp hr b hb)
  obtain ⟨p,_,h⟩ := exists_le_of_expect_le univ_nonempty h
  refine ⟨p,?_⟩
  have br (w : I → Tree.Full d) :
      |b.joint (signal P 0 1) p w - b.joint (signal P r 1) p w| ≤
      |b.joint (signal P 0 1) p w - reference P 0 w| +
      |b.joint (signal P r 1) p w - reference P r w| +
      |reference P 0 w - reference P r w| := by
    have h1 := abs_sub_le (b.joint (signal P 0 1) p w) (reference P 0 w)
      (b.joint (signal P r 1) p w)
    have h2 := abs_sub_le (reference P 0 w) (reference P r w) (b.joint (signal P r 1) p w)
    rw [abs_sub_comm (reference P r w)] at h2
    linarith
  have hp' := reference_private (d := d) hp ht
  have le := avg_le br
  simp only [expect_add_distrib] at le
  unfold approxError at h
  linarith

end Disclosure

end

end Part

/- Disclosure.Switch -/
section Part

/-!
# A choice between the prefix and the suffix

Given the ticket array, an extra bit per slot chooses the part of the tree
whose stops are enforced. The square root of the maximum density at a
fixed choice has bounded mean. This gives a short index for Alice even
though the largest possible density can be much greater.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {d : ℕ} {P : Tree.Plan} {r C : ℝ}

def flagProb (P : Tree.Plan) (D : Tree.Draw d) (a : Bool) : ℝ :=
  if a then Tree.skipProb P D else 1 - Tree.skipProb P D

def fixed (P : Tree.Plan) (θ : F) (D : Tree.Draw d) (a : Bool) (w : Tree.Full d) : ℝ :=
  if a then Tree.suffix P (θ - w.1) D w.2 else Tree.stop w.1

def costRoot (P : Tree.Plan) (D : Tree.Draw d) (a : Bool) : ℝ :=
  if a then Real.sqrt (2^Tree.count P D) else 2

theorem flag_nn (hp : Tree.Bounds P C) (D : Tree.Draw d) (a : Bool) :
    0 ≤ flagProb P D a := by
  cases a
  · exact sub_nonneg.mpr (hp.skipProb_range D).2
  · exact (hp.skipProb_range D).1

theorem flag_sum (P : Tree.Plan) (D : Tree.Draw d) : ∑ a, flagProb P D a = 1 := by
  rw [Fintype.sum_bool]
  simp [flagProb]

theorem fixed_nn (hp : Tree.Bounds P C) (θ : F) (D : Tree.Draw d) (a : Bool)
    (w : Tree.Full d) : 0 ≤ fixed P θ D a w := by
  cases a
  · simp only [fixed, Tree.stop, Bool.false_eq_true, ↓reduceIte]; split <;> norm_num
  · exact hp.suffix_nonneg _ _ _

theorem fixed_avg (hp : Tree.Bounds P C) (θ : F) (D : Tree.Draw d) (a : Bool) :
    (𝔼 w, fixed P θ D a w) = 1 := by
  rw [avg_product]
  cases a
  · simp only [fixed, Bool.false_eq_true, ↓reduceIte, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card]
    simp [Tree.stop, Tree.Bit, ZMod.card]
  · simp only [fixed, ↓reduceIte, hp.suffix_avg, Fintype.expect_const]

theorem flag_mix (P : Tree.Plan) (θ : F) (D : Tree.Draw d) (w : Tree.Full d) (r : ℝ) :
    (∑ a, flagProb P D a * blend r (fixed P θ D a w)) = signal P r θ D w := by
  rw [Fintype.sum_bool]
  simp only [flagProb, fixed, signal, Tree.density, blend, Bool.false_eq_true, ↓reduceIte]
  ring

theorem root_nn (P : Tree.Plan) (D : Tree.Draw d) (a : Bool) :
    0 ≤ costRoot P D a := by unfold costRoot; split <;> positivity

theorem root_bound (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (θ : F) (D : Tree.Draw d) (a : Bool) (w : Tree.Full d) :
    blend r (fixed P θ D a w) ≤ costRoot P D a ^ 2 := by
  have ha := hr.1
  have hb := hr.2
  cases a
  · simp only [blend, fixed, Tree.stop, costRoot, Bool.false_eq_true, ↓reduceIte]
    split <;> linarith
  · simp only [blend, fixed, costRoot, ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^Tree.count P D)]
    have hi : 1 ≤ (2:ℝ)^Tree.count P D := one_le_pow₀ (by norm_num)
    rcases hp.suffix_mem (θ - w.1) D w.2 with h|h <;> rw [h] <;> nlinarith

theorem root_mean (hp : Tree.Bounds P C) (D : Tree.Draw d) :
    (∑ a, flagProb P D a * costRoot P D a) ≤ 3 := by
  have h : Tree.skipProb P D * Real.sqrt (2^Tree.count P D) ≤ 1 := by
    have H := hp.thin D
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^Tree.count P D), ← mul_pow] at H
    nlinarith
  rw [Fintype.sum_bool]
  simp only [flagProb,costRoot,Bool.false_eq_true,↓reduceIte]
  linarith [(hp.skipProb_range D).1]

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

abbrev Control (b : Batches (Tree.Node d) I) (k : ℕ) := b.Seeds k × (I → Bool)

namespace Batches
variable (b : Batches (Tree.Node d) I) (P : Tree.Plan) (p : Design (Tree.Node d) I k 26)

def prob (x : Control b k) : ℝ :=
  (∏ i, flagProb P (b.draw p x.1 i) (x.2 i)) / Fintype.card (b.Seeds k)

def out (r : ℝ) (θ : F) (x : Control b k) (w : I → Tree.Full d) : ℝ :=
  ∏ i, blend r (fixed P θ (b.draw p x.1 i) (x.2 i) (w i))

def sizeRoot (x : Control b k) : ℝ :=
  ∏ i, costRoot P (b.draw p x.1 i) (x.2 i)

def tall (x : Control b k) : Prop :=
  10000 * 3^(Fintype.card I) < b.sizeRoot P p x

theorem integrate (f : b.Seeds k → I → Bool → ℝ) :
    (∑ x : Control b k, b.prob P p x * ∏ i, f x.1 i (x.2 i)) =
    𝔼 u : b.Seeds k, ∏ i, ∑ a, flagProb P (b.draw p u i) a * f u i a := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  simp only [prob, div_mul_eq_mul_div, ← sum_div, ← prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

theorem prob_sum : ∑ x, b.prob P p x = 1 := by
  simpa only [prod_const_one, mul_one, flag_sum, Fintype.expect_const] using
    b.integrate P p (fun _ _ _ => 1)

theorem out_mix (r : ℝ) (θ : F) (w : I → Tree.Full d) :
    (∑ x, b.prob P p x * b.out P p r θ x w) = b.joint (signal P r θ) p w := by
  simpa only [out, joint, flag_mix] using
    b.integrate P p (fun u i a => blend r (fixed P θ (b.draw p u i) a (w i)))

variable {P}

omit [DecidableEq I] in
theorem prob_nn (hp : Tree.Bounds P C) (x : Control b k) : 0 ≤ b.prob P p x :=
  div_nonneg (prod_nonneg fun _ _ => flag_nn hp _ _) (by positivity)

omit [DecidableEq I] in
theorem out_nn (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (w : I → Tree.Full d) : 0 ≤ b.out P p r θ x w :=
  prod_nonneg fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _)

theorem out_avg (hp : Tree.Bounds P C) (r : ℝ) (θ : F) (x : Control b k) :
    (𝔼 w, b.out P p r θ x w) = 1 := by
  unfold out
  rw [avg_coords (fun i w => blend r (fixed P θ (b.draw p x.1 i) (x.2 i) w))]
  simp only [blend_avg, fixed_avg hp, blend_one, prod_const_one]

theorem tall_small (hp : Tree.Bounds P C) :
    (∑ x, if b.tall P p x then b.prob P p x else 0) ≤ 1/10000 := by
  have H : (∑ x, b.prob P p x * b.sizeRoot P p x) ≤ 3 ^ Fintype.card I := by
    unfold sizeRoot
    rw [b.integrate P p (fun u i a => costRoot P (b.draw p u i) a)]
    apply avg_bound
    intro u
    rw [← card_univ (α := I), ← prod_const]
    exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (flag_nn hp _ _) (root_nn P _ _)) (fun _ _ => root_mean hp _)
  have hc : 0 < (10000:ℝ) * 3 ^ Fintype.card I := by positivity
  apply le_of_mul_le_mul_right _ hc
  rw [sum_mul]
  refine le_trans (b := ∑ x, b.prob P p x * b.sizeRoot P p x) (sum_le_sum ?_) (by linarith)
  intro x _
  split
  · next hx => exact mul_le_mul_of_nonneg_left (le_of_lt hx) (b.prob_nn p hp x)
  · rw [zero_mul]
    exact mul_nonneg (b.prob_nn p hp x) (prod_nonneg fun _ _ => root_nn _ _ _)

omit [DecidableEq I] in
theorem out_bound (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1) (θ : F)
    (x : Control b k) (hx : ¬b.tall P p x) (w : I → Tree.Full d) :
    b.out P p r θ x w ≤ 2 ^ (28 + 4 * Fintype.card I) := by
  have h : b.out P p r θ x w ≤ (b.sizeRoot P p x)^2 := by
    unfold sizeRoot
    rw [← prod_pow]
    exact prod_le_prod (fun _ _ => blend_nn hr (fixed_nn hp _ _ _ _))
      (fun _ _ => root_bound hp hr _ _ _ _)
  refine h.trans ((pow_le_pow_left₀ (prod_nonneg fun _ _ => root_nn _ _ _) (le_of_not_gt hx) 2).trans ?_)
  rw [mul_pow, pow_add, pow_mul, ← pow_mul, mul_comm (Fintype.card I), pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by positivity)

end Batches
end Disclosure

end

end Part

/- Exact.Encoding -/
section Part

/-!
# Encoding finite alphabets by bit strings

The intermediate protocols use convenient finite types. A bijection for
the tape and two injections for the messages turn them into protocols on
strings of the stated lengths. The decoder returns zero on invalid labels.
-/

noncomputable section
namespace CDS
open Compiler

variable {X Y R A B : Type} {n r a b : ℕ}

def Protocol.Bits (_p : Protocol X Y R A B) (r a b : ℕ) : Prop :=
  Finite R ∧ Finite A ∧ Finite B ∧
  Nat.card R = 2 ^ r ∧ Nat.card A ≤ 2 ^ a ∧ Nat.card B ≤ 2 ^ b

structure Encoding (R A B : Type) (r a b : ℕ) where
  tape : Input r ≃ R
  left : A ↪ Input a
  right : B ↪ Input b

theorem Protocol.Bits.encoding {p : Protocol X Y R A B} (h : p.Bits r a b) :
    Nonempty (Encoding R A B r a b) := by
  obtain ⟨hr, ha, hb, hR, hA, hB⟩ := h
  have : Fintype R := Fintype.ofFinite R
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card] at hR hA hB
  obtain ⟨e⟩ : Nonempty (Input r ≃ R) := Fintype.card_eq.mp (by simpa [Input] using hR.symm)
  obtain ⟨l⟩ : Nonempty (A ↪ Input a) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Input] using hA)
  obtain ⟨t⟩ : Nonempty (B ↪ Input b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Input] using hB)
  exact ⟨⟨e, l, t⟩⟩

namespace Encoding
variable (e : Encoding R A B r a b) (p : Protocol X (Input n) R A B)

def encode : BitProtocol X n r a b where
  alice x s u := e.left (p.alice x s (e.tape u))
  bob y u := e.right (p.bob y (e.tape u))
  decode x y v w :=
    match Function.partialInv e.left v, Function.partialInv e.right w with
    | some a, some b => p.decode x y a b
    | _, _ => 0

theorem decode (x : X) (y : Input n) (s : ZMod 2) (u : Input r) :
    (e.encode p).decode x y ((e.encode p).alice x s u) ((e.encode p).bob y u) =
      p.decode x y (p.alice x s (e.tape u)) (p.bob y (e.tape u)) := by
  simp only [encode, Function.partialInv_left e.left.injective,
    Function.partialInv_left e.right.injective]

private theorem reindex {T O : Type} (t : T ≃ R) (g : R → O) (v : O) :
    mass (fun u => g (t u)) v = mass g v := by
  unfold mass
  rw [Nat.card_congr t, Nat.card_congr (t.subtypeEquiv (p := fun u => g (t u) = v)
    (q := fun w => g w = v) (fun _ => Iff.rfl))]

variable {p} {f : X → Input n → Bool}

theorem errors [Fintype A] [Fintype B] {ε : ℝ} (h : p.Errors f ε) :
    (e.encode p).Errors f ε := by
  constructor
  · intro x y he s
    simp only [decode]
    rw [reindex e.tape (fun t => decide (p.decode x y (p.alice x s t) (p.bob y t) ≠ s))]
    exact h.1 x y he s
  intro x y he
  refine le_trans (distance_map (e.left.prodMap e.right)
    (fun u => p.view x y 0 (e.tape u)) (fun u => p.view x y 1 (e.tape u))) ?_
  simpa only [distance, reindex] using h.2 x y he

theorem perfect (h : p.Perfect f) : (e.encode p).Perfect f := by
  constructor
  · intro x y he s u
    rw [decode]
    exact h.1 x y he s _
  intro x y he v
  let i := e.left.prodMap e.right
  by_cases hv : ∃ w, i w = v
  · obtain ⟨w, rfl⟩ := hv
    have hc (s : ZMod 2) :
        Nat.card {u // (e.encode p).view x y s u = i w} =
        Nat.card {t // p.view x y s t = w} :=
      Nat.card_congr (e.tape.subtypeEquiv (fun u => by
        change i (p.view x y s (e.tape u)) = i w ↔ _
        exact i.injective.eq_iff))
    rw [hc, hc, h.2 x y he w]
  have hc (s : ZMod 2) : Nat.card {u // (e.encode p).view x y s u = v} = 0 := by
    have : IsEmpty {u // (e.encode p).view x y s u = v} :=
      ⟨fun u => hv ⟨p.view x y s (e.tape u.val), u.property⟩⟩
    simp [Nat.card]
  rw [hc, hc]

end Encoding
end CDS

end

end Part

/- Exact.Conditional -/
section Part

/-!
# Conditioning on Bob's publication

We require privacy on each fiber of Bob's message. For correctness the
address used to define the fiber may differ from the address decoded.
Averaging over the fibers gives the ordinary error bounds.
-/

namespace CDS

variable {X Y R A B : Type}

namespace Compiler
open scoped Classical

/-- Fixing the second output gives the histogram of the first on the fiber. -/
theorem count_pair (u : R → A) (v : R → B) (a : A) (b : B) :
    count (fun r => (u r, v r)) (a, b) =
      count (fun r : {r // v r = b} => u r.val) a := by
  apply Nat.card_congr
  exact {
    toFun := fun r => ⟨⟨r.val, congrArg Prod.snd r.property⟩, congrArg Prod.fst r.property⟩
    invFun := fun t => ⟨t.val.val, Prod.ext t.property t.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable [Fintype R] [Nonempty R] [Fintype B]

/-- Add numerators and denominators before dividing, even for empty fibers. -/
private theorem fiber_bound (v : R → B) (w : B → ℕ) {ε : ℝ}
    (h : ∀ b, (w b : ℝ) / count v b ≤ ε)
    (hzero : ∀ b, IsEmpty {r // v r = b} → w b = 0) :
    ((∑ b, w b : ℕ) : ℝ) / Nat.card R ≤ ε := by
  apply (div_le_iff₀ (by exact_mod_cast (Nat.card_pos (α := R)) : (0 : ℝ) < Nat.card R)).mpr
  rw [← total_count v, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rcases isEmpty_or_nonempty {r // v r = b} with hb | hb
  · simp [hzero b hb, count]
  · have hc : 0 < count v b := Nat.card_pos
    exact (div_le_iff₀ (by exact_mod_cast hc : (0 : ℝ) < count v b)).mp (h b)

theorem mass_of_fibers (u : R → A) (v : R → B) (a : A) {ε : ℝ}
    (h : ∀ b, mass (fun r : {r // v r = b} => u r.val) a ≤ ε) :
    mass u a ≤ ε := by
  have heq : count u a = ∑ b, count (fun r : {r // v r = b} => u r.val) a := by
    simp_rw [count_sum]
    exact (Fintype.sum_fiberwise v (fun r => if u r = a then 1 else 0)).symm
  change (count u a : ℝ) / _ ≤ ε
  rw [heq]
  refine fiber_bound v _ h ?_
  intro b hb
  simp [count_sum]

theorem distance_of_fibers [Fintype A] (u u' : R → A) (v : R → B) {ε : ℝ}
    (h : ∀ b, distance (fun r : {r // v r = b} => u r.val)
      (fun r : {r // v r = b} => u' r.val) ≤ ε) :
    distance (fun r => (u r, v r)) (fun r => (u' r, v r)) ≤ ε := by
  have heq : excess (fun r => (u r, v r)) (fun r => (u' r, v r)) =
      ∑ b, excess (fun r : {r // v r = b} => u r.val)
        (fun r : {r // v r = b} => u' r.val) := by
    simp only [excess, Fintype.sum_prod_type, count_pair]
    exact Finset.sum_comm
  rw [distance_eq_excess, heq]
  refine fiber_bound v _ (fun b => ?_) ?_
  · simpa only [distance_eq_excess, count] using h b
  · intro b hb
    simp [excess, count_sum]

end Compiler

/-- The conditional hypotheses imply both transcript error bounds. -/
theorem Protocol.ConditionalErrors.errors [Fintype R] [Nonempty R] [Fintype A] [Fintype B]
    {p : Protocol X Y R A B} {f : X → Y → Bool} {ε : ℝ} (h : p.ConditionalErrors f ε) :
    p.Errors f ε := by
  constructor
  · intro x y hxy s
    exact Compiler.mass_of_fibers _ (p.bob y) true (fun b => h.1 x y b y hxy s)
  · intro x y hxy
    exact Compiler.distance_of_fibers (p.alice x 0) (p.alice x 1) (p.bob y)
      (fun b => h.2 x y b hxy)

end CDS

end Part

/- Exact.BaseDefs -/
section Part

/-!
# Data for the bounded-error protocol

A control selects a permutation of the public mask and a density on an
additive group of words. The locality equation lets Alice evaluate the
density without Bob's address. We use a short public list of words and
send just the index of the sampled entry.
-/

namespace CDS
open scoped BigOperators Classical

/-- Number of bits used to index the public list of words. -/
def baseWidth (u D k : ℕ) : ℕ := 2 * k + Nat.log 2 (u + D + 11) + 40

/-- Finite data for a protocol on an arbitrary row type. The control law
`p` uses counting measure and each density `E` uses uniform measure on `Z`. -/
structure BaseData {n : ℕ} {X : Type} (f : X → Input n → Bool)
    (K Z M : Type) [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
    (b u D k : ℕ) where
  cardK : Fintype.card K ≤ 2 ^ u
  cardZ : Fintype.card Z ≤ 2 ^ D
  cardM : Fintype.card M = 2 ^ b
  p : K → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  publish : K → Input n → Equiv.Perm M
  shift : X → Input n → M → Z
  E : ZMod 2 → Bool → K → Z → ℝ
  E_nonneg : ∀ s θ i z, 0 ≤ E s θ i z
  E_mean : ∀ s θ i, (𝔼 z, E s θ i z) = 1
  h : Z → ZMod 2
  Tall : K → Prop
  tall_mass : (∑ i, if Tall i then p i else 0) ≤ 1 / 10000
  bounded : ∀ s θ i, ¬ Tall i → ∀ z, E s θ i z ≤ 2 ^ k
  locality : ∀ x s i r z y y',
    E s (f x y) i (z + shift x y (publish i y r)) =
      E s (f x y') i (z + shift x y' (publish i y' r))
  privacy : (𝔼 z, |∑ i, p i * (E 0 false i z - E 1 false i z)|) ≤ 1 / 1000
  correctness : ∀ s,
    (∑ i, p i * (𝔼 z, E s true i z * (if h z = s then 0 else 1))) ≤ 1 / 1000

end CDS

end Part

/- Disclosure.Experiment -/
section Part

/-!
# From the distribution estimates to the input of the sampling theorem

The remaining algebraic obligation is Access.agrees. It states that
the density of every fixed cut can be computed without knowing the
address. The total number of controls and words determines the size
of the list used for sampling.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {I M : Type} [Fintype I] [DecidableEq I] {d k n : ℕ} {r C ε : ℝ} {P : Tree.Plan}

namespace Batches
variable (b : Batches (Tree.Node d) I) (p : Design (Tree.Node d) I k 26)

def controlBits (k : ℕ) : ℕ := (∑ j, b.groups j * k) + Fintype.card I

theorem control_card (k : ℕ) : Fintype.card (Control b k) = 2 ^ b.controlBits k := by
  unfold Control Seeds controlBits
  rw [Fintype.card_prod, Fintype.card_pi, pow_add, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    mul_comm k]

theorem expected_output (P : Tree.Plan) (r : ℝ) (θ : F) (e : (I → Tree.Full d) → ℝ) :
    (∑ x, b.prob P p x * (𝔼 w, b.out P p r θ x w * e w)) =
       𝔼 u : b.Seeds k, 𝔼 w, (∏ i, signal P r θ (b.draw p u i) (w i)) * e w := by
  simp_rw [mul_expect, ← mul_assoc]
  rw [← expect_sum_comm, expect_comm (univ : Finset (b.Seeds k))]
  apply avg_ext
  intro w
  rw [← sum_mul, ← expect_mul, b.out_mix]
  rfl

theorem check_correct (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * ((5/1024 : ℝ)^d / C)) (s : F) :
    (∑ x, b.prob P p x * (𝔼 w, b.out P p (pulseRate r s) 0 x w *
      (if alarm w = s then 0 else 1))) ≤ 1/1000 := by
  rw [b.expected_output p P _ 0 (fun w => if alarm w = s then 0 else 1)]
  exact avg_bound fun _ => correct hp hr hs _ s

end Batches

/-- Each slot has a word of answers. The public mask is permuted as
a function of Bob's address and the control. At a fixed initial mask
Alice can evaluate the fixed density for any word and every row. -/
structure Access (P : Tree.Plan) (b : Batches (Tree.Node d) I)
    (p : Design (Tree.Node d) I k 26) (n : ℕ) (M : Type) where
  publish : Control b k → Bits n → Equiv.Perm M
  shift : (Bits n → F) → Bits n → M → I → Tree.Full d
  agrees : ∀ (g : Bits n → F) (x : Control b k) (m : M) (z : I → Tree.Full d)
      (i : I) (y y' : Bits n),
    fixed P (g y) (b.draw p x.1 i) (x.2 i) ((z + shift g y (publish x y m)) i) =
    fixed P (g y') (b.draw p x.1 i) (x.2 i) ((z + shift g y' (publish x y' m)) i)

/-- The path parity is zero at a true cell. -/
def theta (v : Bool) : F := if v then 0 else 1

def address (y : CDS.Input n) : Bits n := fun i => if y i then 1 else 0

def row {X : Type} (f : X → CDS.Input n → Bool) (x : X) (v : Bits n) : F :=
  theta (f x (fun i => decide (v i = 1)))

theorem row_address {X : Type} (f : X → CDS.Input n → Bool) (x : X) (y : CDS.Input n) :
    row f x (address y) = theta (f x y) := by
  unfold row
  congr 2
  funext i
  cases h : y i <;> simp [address, h]

theorem pulseRate_mem (hr : r ∈ Set.Icc (0:ℝ) 1) (s : F) :
    pulseRate r s ∈ Set.Icc (0:ℝ) 1 := by
  unfold pulseRate
  split
  · constructor <;> norm_num
  · exact hr

/-- The probability and the masks now give every field of the
list sampler. The same parameters work on all rows at once. -/
theorem experiment (hp : Tree.Bounds P C) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (b : Batches (Tree.Node d) I) (hb : Valid b C ε k)
    (ht : (Fintype.card I : ℝ) * (r^2 * C) ≤ (1/5000:ℝ)^2/2)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * ((5/1024 : ℝ)^d / C))
    [Fintype M] {B D : ℕ} (hm : Fintype.card M = 2^B)
    (hw : Fintype.card (I → Tree.Full d) ≤ 2^D)
    (get : ∀ p : Design (Tree.Node d) I k 26, Access P b p n M)
    {X : Type} (f : X → CDS.Input n → Bool) :
    Nonempty (CDS.BaseData f (Control b k) (I → Tree.Full d) M B (b.controlBits k)
      D (28 + 4 * Fintype.card I)) := by
  obtain ⟨p,hp'⟩ := private_design hp hr b hb ht
  let a := get p
  refine ⟨{
    cardK := (b.control_card k).le
    cardM := hm
    cardZ := hw
    p := b.prob P p
    p_nonneg := b.prob_nn p hp
    p_sum := b.prob_sum P p
    publish := fun i y => a.publish i (address y)
    shift := fun x y => a.shift (row f x) (address y)
    E := fun s θ => b.out P p (pulseRate r s) (theta θ)
    E_nonneg := fun s _ => b.out_nn p hp (pulseRate_mem hr s) _
    E_mean := fun _ _ => b.out_avg p hp _ _
    h := alarm
    Tall := b.tall P p
    tall_mass := b.tall_small p hp
    bounded := fun s _ => b.out_bound p hp (pulseRate_mem hr s) _
    locality := ?_
    privacy := ?_
    correctness := b.check_correct p hp hr hs }⟩
  · intro x s i m z y y'
    unfold Batches.out
    apply prod_congr rfl
    intro j _
    have h := a.agrees (row f x) i m z j (address y) (address y')
    rw [row_address,row_address] at h
    exact congrArg (blend (pulseRate r s)) h
  · simp only [mul_sub, sum_sub_distrib, b.out_mix, pulseRate, theta,
      Bool.false_eq_true, one_ne_zero, ↓reduceIte]
    exact hp'

end Disclosure

end

end Part

/- Bridge.Experiment -/
section Part

/-!
# From a staged experiment to the list sampler

The only obligation left to the algebraic construction is Access.agrees.
It expresses locality for every fixed cut, before averaging any controls.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators

variable {J W I M : Type} {t k n : ℕ} {P : Model J W t} {C η p r H ε : ℝ}
  {height : J → ℕ} {l : J → ℝ}

/-- The public mask is permuted as a function of Bob's address and the
control. At a fixed initial mask Alice can evaluate the fixed density
for any word and every row without knowing Bob's address. -/
structure Access [Add W] (P : Model J W t) (b : Batches J I) (q : Design J I k t)
    (n : ℕ) (M : Type) where
  publish : Control b k → Bits n → Equiv.Perm M
  shift : (Bits n → F) → Bits n → M → I → Full W
  agrees : ∀ (g : Bits n → F) (x : Control b k) (m : M) (z : I → Full W)
      (i : I) (y y' : Bits n),
    P.fixed (g y) (b.draw q x.1 i) (x.2 i) ((z + shift g y (publish x y m)) i) =
    P.fixed (g y') (b.draw q x.1 i) (x.2 i) ((z + shift g y' (publish x y' m)) i)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Batches J I) (q : Design J I k t)

def controlBits (k : ℕ) : ℕ := (∑ j, b.groups j * k) + Fintype.card I

theorem control_card (k : ℕ) : Fintype.card (Control b k) = 2 ^ controlBits b k := by
  unfold Control Batches.Seeds controlBits
  rw [Fintype.card_prod, Fintype.card_pi, pow_add, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    mul_comm k]

variable [Fintype W]

namespace Model

theorem expected_output (P : Model J W t) (r : ℝ) (θ : F) (e : (I → Full W) → ℝ) :
    (∑ x, P.prob b q x * (𝔼 w, P.out b q r θ x w * e w)) =
       𝔼 u : b.Seeds k, 𝔼 w, (∏ i, P.signal r θ (b.draw q u i) (w i)) * e w := by
  simp_rw [mul_expect, ← mul_assoc]
  rw [← expect_sum_comm, expect_comm (univ : Finset (b.Seeds k))]
  apply avg_ext
  intro w
  rw [← sum_mul, ← expect_mul, P.out_mix]
  rfl

theorem check_correct [Nonempty W] (hp : Bounds P C η) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * η) (s : F) :
    (∑ x, P.prob b q x * (𝔼 w, P.out b q (pulseRate r s) 0 x w *
      (if P.alarm w = s then 0 else 1))) ≤ 1/1000 := by
  rw [P.expected_output b q _ 0 (fun w => if P.alarm w = s then 0 else 1)]
  exact avg_bound fun _ => correct hp hr hs _ s

end Model

theorem experiment [AddCommGroup W] (hp : Bounds P C η) (hv : Privacy P C p r height l)
    (hb : Valid b C p l k H ε)
    (ht : (Fintype.card I : ℝ) * (r^2 * (2*(C+1))) ≤ (1/5000:ℝ)^2/2)
    (hs : 1000 ≤ (Fintype.card I : ℝ) * r * η)
    [Fintype M] {B D : ℕ} (hm : Fintype.card M = 2^B)
    (hw : Fintype.card (I → Full W) ≤ 2^D)
    (get : ∀ q : Design J I k t, Access P b q n M)
    {X : Type} (f : X → CDS.Input n → Bool) :
    Nonempty (CDS.BaseData f (Control b k) (I → Full W) M B (controlBits b k)
      D (Model.limit C (Fintype.card I))) := by
  obtain ⟨q,hq⟩ := private_design hp hv b hb ht
  let a := get q
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hv.rate.1.le, by linarith [hv.rate.2]⟩
  refine ⟨{
    cardK := (control_card b k).le
    cardM := hm
    cardZ := hw
    p := P.prob b q
    p_nonneg := Model.prob_nn b q hp
    p_sum := P.prob_sum b q
    publish := fun i y => a.publish i (address y)
    shift := fun x y => a.shift (row f x) (address y)
    E := fun s θ => P.out b q (pulseRate r s) (theta θ)
    E_nonneg := fun s _ => Model.out_nn b q hp (pulseRate_mem hr s) _
    E_mean := fun _ _ => Model.out_avg b q hp _ _
    h := P.alarm
    Tall := P.tall b q C
    tall_mass := Model.tall_small b q hp
    bounded := fun s _ => Model.out_bound b q hp (pulseRate_mem hr s) _
    locality := ?_
    privacy := ?_
    correctness := Model.check_correct b q hp hr hs }⟩
  · intro x s i m z y y'
    unfold Model.out
    apply prod_congr rfl
    intro j _
    have h := a.agrees (row f x) i m z j (address y) (address y')
    rw [row_address,row_address] at h
    exact congrArg (blend (pulseRate r s)) h
  · simp only [mul_sub, sum_sub_distrib, P.out_mix, pulseRate, theta,
      Bool.false_eq_true, one_ne_zero, ↓reduceIte]
    exact hq

end Bridge

end

end Part

/- Disclosure.Features -/
section Part

/-!
# Writing a decision as a sum of products

An arbitrary Boolean function of a ticket separates into one factor
depending on its affine map and one factor depending on the seed.
The number of terms is polynomial in the seed length for fixed ticket
length. This expansion works for all local decision rules.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

variable {k t : ℕ}

abbrev Term (k t : ℕ) := Bits t × (Fin t → Option (Fin k))

theorem card_term (k t : ℕ) : Fintype.card (Term k t) = 2^t * (k+1)^t := by
  simp [Term, Bits, F, ZMod.card]

def letter (p : Gen k t) (v : Bits t) (j : Fin t) : Option (Fin k) → F
  | none => 1 + v j + p.1 j
  | some i => p.2 i j

def selectBit (u : Seed k) : Option (Fin k) → F
  | none => 1
  | some i => if u i then 1 else 0

def feature (p : Gen k t) (h : Bits t → F) (a : Term k t) : F :=
  h a.1 * ∏ j, letter p a.1 j (a.2 j)

def coefficient (u : Seed k) (a : Term k t) : F :=
  ∏ j, selectBit u (a.2 j)

theorem equality_bit (x y : F) : 1 + x + y = if x = y then 1 else 0 := by
  revert x y
  decide

theorem letter_sum (p : Gen k t) (v : Bits t) (j : Fin t) (u : Seed k) :
    (∑ a, letter p v j a * selectBit u a) = if v j = ticket p u j then 1 else 0 := by
  rw [← equality_bit, Fintype.sum_option]
  simp only [ticket, letter, selectBit, Pi.add_apply, Finset.sum_apply, mul_one, add_assoc,
    mul_ite, mul_zero, ite_apply, Pi.zero_apply]

theorem feature_sum (p : Gen k t) (h : Bits t → F) (u : Seed k) :
    (∑ a, feature p h a * coefficient u a) = h (ticket p u) := by
  rw [Fintype.sum_prod_type]
  have at_v (v : Bits t) : (∑ a : Fin t → Option (Fin k),
      feature p h (v,a) * coefficient u (v,a)) = if v = ticket p u then h v else 0 := by
    simp only [feature, coefficient, mul_assoc, ← prod_mul_distrib, ← mul_sum]
    rw [← Fintype.prod_sum (fun j a => letter p v j a * selectBit u a)]
    simp_rw [letter_sum]
    by_cases hv : v = ticket p u
    · simp [hv]
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ ticket p u j := by
      by_contra! h'
      exact hv (funext h')
    rw [prod_eq_zero (mem_univ j) (by simp [hj]), mul_zero, if_neg hv]
  simp_rw [at_v]
  simp

end Disclosure

end

end Part

/- Retrieval.Defs -/
section Part

/-! # The chain of binary queries

A block consists of a uniformly masked address and one auxiliary mask for each address
coordinate. Each answer reads the preceding blocks unchanged and its own block transformed
by the address. The block widths are allowed to grow geometrically along the chain.
-/

namespace Retrieval

abbrev Bits (n : ℕ) := Fin n → ZMod 2

abbrev Mask (n w : ℕ) := Bits n × (Fin n → Bits w)

abbrev Tape (n : ℕ) (w : ℕ → ℕ) := (i : ℕ) → Mask n (w i)

/-- The first coordinate is the masked address. Each bit of the masked address gates one
linear measurement of the first mask. -/
def visible {n w : ℕ} (C : Fin n → Bits n →ₗ[ZMod 2] Bits w) (y : Bits n)
    (ρ : Mask n w) : Mask n w :=
  (ρ.1 + y, fun i => ρ.2 i + (ρ.1 i + y i) • C i ρ.1)

/-- A chain of length m, including the terminal answer. The constant c controls the
width. Only blocks with indices strictly below m are needed. -/
structure Chain (n m c : ℕ) where
  w : ℕ → ℕ
  C : (j : ℕ) → Fin n → Bits n →ₗ[ZMod 2] Bits (w j)
  A : (Bits n → ZMod 2) → ℕ → Tape n w → ZMod 2
  width : ∀ j, w j ≤ c * 2 ^ j * (Nat.log 2 (n + 2)) ^ 4
  «prefix» : ∀ f j ρ ρ', (∀ i ≤ j, ρ i = ρ' i) → A f j ρ = A f j ρ'
  sum : ∀ f y ρ, (∑ j ∈ Finset.range m,
      A f j (Function.update ρ j (visible (C j) y (ρ j)))) = f y

end Retrieval

end Part

/- Disclosure.Blocks -/
section Part

/-!
# Packing masks for many slots

The first array carries one address mask per term of a separated decision.
The second carries products of two terms. After the publication permutation,
a slot reads its original block if its decision is zero. At a stop, its
visible query is independent of the address.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Mask visible)

variable {L : Type} [Fintype L] {n w : ℕ}

abbrev Pack (L : Type) (n w : ℕ) :=
  (L → Bits n) × (L → L → Fin n → Bits w)

theorem card_pack (L : Type) [Fintype L] [DecidableEq L] (n w : ℕ) :
    Fintype.card (Pack L n w) =
      2 ^ (n * (Fintype.card L + Fintype.card L ^ 2 * w)) := by
  simp only [Pack, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    F, ZMod.card, Bits, ← pow_mul, ← pow_add]
  congr 1
  ring

def readBlock (φ : L → F) (m : Pack L n w) : Mask n w :=
  (∑ l, φ l • m.1 l, fun i => ∑ l, ∑ l', (φ l * φ l') • m.2 l l' i)

def change (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v : L → F)
    (a : L → Bits n) : L → L → Fin n → Bits w :=
  fun l l' i => (v l * a l' i) • C i y

def sendBlock (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n)
    (v : L → F) : Equiv.Perm (Pack L n w) where
  toFun m := (m.1 + (fun l => v l • y), m.2 + change C y v m.1)
  invFun m := (m.1 - (fun l => v l • y), m.2 - change C y v (m.1 - fun l => v l • y))
  left_inv m := by simp
  right_inv m := by simp

theorem read_second (φ v : L → F) (a : L → Bits n) (i : Fin n) (b : Bits w) :
    (∑ l, ∑ l', (φ l * φ l') • (v l * a l' i) • b) =
      ((∑ l, φ l * v l) * (∑ l, φ l • a l) i) • b := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, sum_smul, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro l' _
  congr 1
  ring

theorem read_send (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v φ : L → F)
    (m : Pack L n w) :
    readBlock φ (sendBlock C y v m) =
      ((readBlock φ m).1 + (∑ l, φ l * v l) • y,
       fun i => (readBlock φ m).2 i + ((∑ l, φ l * v l) * (readBlock φ m).1 i) • C i y) := by
  change readBlock φ (m.1 + (fun l => v l • y), m.2 + change C y v m.1) = _
  apply Prod.ext
  · simp only [readBlock, Pi.add_apply, smul_add, smul_smul, sum_add_distrib, sum_smul]
  · funext i
    simp only [readBlock, change, Pi.add_apply, smul_add, sum_add_distrib]
    rw [read_second]

theorem read_pass (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v φ : L → F)
    (m : Pack L n w) (h : ∑ l, φ l * v l = 0) :
    readBlock φ (sendBlock C y v m) = readBlock φ m := by
  rw [read_send, h]
  simp

theorem double_zero (x : Bits n) : x + x = 0 := by
  funext i
  exact zadd _

theorem read_stop (C : Fin n → Bits n →ₗ[F] Bits w) (y : Bits n) (v φ : L → F)
    (m : Pack L n w) (h : ∑ l, φ l * v l = 1) :
    visible C y (readBlock φ (sendBlock C y v m)) = visible C 0 (readBlock φ m) := by
  rw [read_send, h, one_smul]
  generalize readBlock φ m = a
  apply Prod.ext
  · simp only [visible, add_assoc, double_zero, add_zero]
  · funext i
    simp only [visible, Pi.add_apply, Pi.zero_apply, add_assoc, zadd, add_zero, one_mul,
      map_add, smul_add]
    rw [add_left_comm (_ • C i y), double_zero, add_zero]

end Disclosure

end

end Part

/- Disclosure.Tape -/
section Part

/-!
# Successive answers on one path

At a stop, the current visible block and all previous raw blocks agree
for every address. This is precisely the information used by a single
answer. A path that continues passes its raw blocks to the next segment.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Mask Tape Chain visible)
open Tree (Branch Node Draw Word)

variable {n m c j : ℕ} {w : ℕ → ℕ} {y y' : Bits n}

def Before (j : ℕ) (ρ ρ' : Tape n w) : Prop := ∀ i < j, ρ i = ρ' i

def ans (a : Chain n m c) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) (j : ℕ) : F :=
  a.A g j (Function.update ρ j (visible (a.C j) y (ρ j)))

def rest (a : Chain n m c) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) (j : ℕ) : F :=
  g y - ∑ i ∈ range j, ans a g y ρ i

def Safe (a : Chain n m c) (y y' : Bits n) (ρ ρ' : Tape n a.w) (j : ℕ) (stop : Prop) : Prop :=
  if stop then visible (a.C j) y (ρ j) = visible (a.C j) y' (ρ' j) else ρ j = ρ' j

variable {a : Chain n m c} {ρ ρ' : Tape n a.w}

theorem ans_eq (g : Bits n → F) (h : Before j ρ ρ')
    (hv : visible (a.C j) y (ρ j) = visible (a.C j) y' (ρ' j)) :
    ans a g y ρ j = ans a g y' ρ' j := by
  apply a.prefix
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · simpa only [Function.update_self]
  rw [Function.update_of_ne hi.ne, Function.update_of_ne hi.ne, h i hi]

theorem rest_eq (g : Bits n → F) (y : Bits n) (h : Before j ρ ρ') :
    rest a g y ρ j = rest a g y ρ' j := by
  unfold rest
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  exact ans_eq g (fun t ht => h t (ht.trans hi')) (by rw [h _ hi'])

theorem rest_cons (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) (j l : ℕ) :
    rest a g y ρ (j+l) =
      rest a g y ρ j - ∑ i : Fin l, ans a g y ρ (j + i.val) := by
  simp only [rest, sum_range_add, sub_sub]
  rw [Fin.sum_univ_eq_sum_range (fun i => ans a g y ρ (j+i)) l]

theorem rest_last (h : m = j + 32) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w) :
    rest a g y ρ j =
      (∑ i : Fin 31, ans a g y ρ (j + i.val)) + ans a g y ρ (j + 31) := by
  subst m
  have hf : rest a g y ρ (j+32) = 0 := sub_eq_zero.mpr (a.sum g y ρ).symm
  rw [rest_cons, Fin.sum_univ_castSucc] at hf
  exact sub_eq_zero.mp hf

abbrev Strip (n : ℕ) (w : ℕ → ℕ) := Fin 32 → Tape n w

def extend (j : ℕ) (ρ : Tape n w) (r : Strip n w) : Tape n w :=
  fun i => if i < j then ρ i else r ⟨(i - j) % 32, Nat.mod_lt _ (by decide)⟩ i

theorem extend_before (j : ℕ) (ρ : Tape n w) (r : Strip n w) :
    Before j (extend j ρ r) ρ := by
  intro i hi
  simp [extend, hi]

theorem extend_at (j : ℕ) (ρ : Tape n w) (r : Strip n w) (i : Fin 32) :
    extend j ρ r (j + i.val) = r i (j + i.val) := by
  simp [extend, Nat.mod_eq_of_lt i.isLt]

def StripSafe (a : Chain n m c) (y y' : Bits n) (j : ℕ) (r r' : Strip n a.w)
    (s : Option (Fin 32)) : Prop :=
  ∀ i, Safe a y y' (r i) (r' i) (j + i.val) (s = some i)

variable {r r' : Strip n a.w} {s : Option (Fin 32)}

theorem before_strip (h : Before j ρ ρ') (hs : StripSafe a y y' j r r' s) {l : ℕ}
    (hl : l ≤ 32) (hp : ∀ i : Fin 32, i.val < l → s ≠ some i) :
    Before (j+l) (extend j ρ r) (extend j ρ' r') := by
  intro i hi
  by_cases hlt : i < j
  · rw [extend_before j ρ r i hlt, extend_before j ρ' r' i hlt, h i hlt]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
  have hu : u < l := by omega
  let t : Fin 32 := ⟨u, hu.trans_le hl⟩
  have he := hs t
  rw [Safe, if_neg (hp t hu)] at he
  rw [extend_at j ρ r t, extend_at j ρ' r' t]
  exact he

theorem stop_strip (g : Bits n → F) (h : Before j ρ ρ') {i : Fin 32}
    (hs : StripSafe a y y' j r r' (some i)) :
    ans a g y (extend j ρ r) (j + i.val) = ans a g y' (extend j ρ' r') (j + i.val) := by
  apply ans_eq g (before_strip h hs i.isLt.le (by
    intro l hl
    exact fun h => (show l ≠ i from Fin.ne_of_lt hl) (Option.some.inj h).symm))
  rw [extend_at, extend_at]
  simpa only [Safe, ite_true] using hs i

end Disclosure

end

end Part

/- Bridge.Path -/
section Part

/-!
# Reading a chain on each path

The first block is shared by every path. Each subsequent role takes
its own mask from the corresponding edge. At the first marked edge
the reader only needs the visible block and the earlier raw blocks.
-/

noncomputable section
namespace Bridge.Layout
open Disclosure Finset
open scoped Classical BigOperators
open Retrieval (Tape Chain visible)

variable {J W : Type} {t m B n c : ℕ} {w : ℕ → ℕ} (L : Layout J W t m B)

/-- Place the edge masks on one tape in path order. Only the block at
the stage of an edge is ever used from that edge's tape. -/
def route (ρ : Tape n w) (r : J × Fin B → Tape n w) (a : L.Path) : Tape n w
  | 0 => ρ 0
  | i + 1 => if h : i < m then r (L.edge a ⟨i,h⟩) (i+1) else ρ (i+1)

theorem route_zero (ρ : Tape n w) (r : J × Fin B → Tape n w) (a : L.Path) :
    L.route ρ r a 0 = ρ 0 := rfl

theorem route_edge (ρ : Tape n w) (r : J × Fin B → Tape n w) (a : L.Path) (i : Fin m) :
    L.route ρ r a (i.val+1) = r (L.edge a i) (i.val+1) := by
  simp [route, i.isLt]

variable (A : Chain n (m+1) c) (g : Bits n → F) (y : Bits n)
  (ρ : Tape n A.w) (r : J × Fin B → Tape n A.w)

def answers (a : L.Path) (i : Fin m) := ans A g y (L.route ρ r a) (i.val + 1)

def shift : Full W := (ans A g y ρ 0, L.make (L.answers A g y ρ r))

theorem consistent : L.Consistent (L.answers A g y ρ r) := by
  intro a b i he
  apply ans_eq
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      let u : Fin m := ⟨j, by omega⟩
      rw [L.route_edge ρ r a u, L.route_edge ρ r b u, he u (by change j ≤ i.val; omega)]
  · rw [L.route_edge, L.route_edge, he i le_rfl]

theorem parity (a : L.Path) : ∑ i, L.answers A g y ρ r a i = g y - ans A g y ρ 0 := by
  have he : ans A g y (L.route ρ r a) 0 = ans A g y ρ 0 :=
    ans_eq g (by intro i hi; omega) rfl
  have h : (∑ j ∈ range (m+1), ans A g y (L.route ρ r a) j) = g y :=
    A.sum g y (L.route ρ r a)
  rw [sum_range_succ', he] at h
  unfold answers
  rw [Fin.sum_univ_eq_sum_range (fun i => ans A g y (L.route ρ r a) (i+1)) m]
  exact eq_sub_of_add_eq h

variable {L A y ρ r} {y' : Bits n} {ρ' : Tape n A.w} {r' : J × Fin B → Tape n A.w}
  {D : Draw J t}

def Good (L : Layout J W t m B) (A : Chain n (m+1) c) (D : Draw J t)
    (y y' : Bits n) (r r' : J × Fin B → Tape n A.w) : Prop :=
  ∀ e : J × Fin B, Safe A y y' (r e) (r' e) (L.stage e.1 e.2)
    (L.mark e.1 e.2 (D e.1))

theorem Good.edge_safe (h : L.Good A D y y' r r') (a : L.Path) (i : Fin m) :
    Safe A y y' (r (L.edge a i)) (r' (L.edge a i)) (i.val+1) (L.marked D a i) := by
  have he := h (L.edge a i)
  rw [L.aligned] at he
  exact he

theorem first_equal (h0 : ρ 0 = ρ' 0) (h : L.Good A D y y' r r')
    (a : L.Path) (i : Fin m) (hi : L.marked D a i)
    (he : ∀ j < i, ¬ L.marked D a j) :
    L.answers A g y ρ r a i = L.answers A g y' ρ' r' a i := by
  apply ans_eq
  · intro j hj
    cases j with
    | zero => exact h0
    | succ j =>
      let u : Fin m := ⟨j, by omega⟩
      rw [L.route_edge ρ r a u, L.route_edge ρ' r' a u]
      simpa only [Safe, if_neg (he u (by change j < i.val; omega))] using h.edge_safe a u
  · rw [L.route_edge, L.route_edge]
    simpa only [Safe, if_pos hi] using h.edge_safe a i

theorem whole_equal [AddCommGroup W] {P : Model J W t} (hl : L.Local P) (flag : Bool)
    (h0 : Safe A y y' ρ ρ' 0 (flag = false)) (h : L.Good A D y y' r r') (z : Full W) :
    P.fixed (g y) D flag (z + L.shift A g y ρ r) =
    P.fixed (g y') D flag (z + L.shift A g y' ρ' r') := by
  cases flag
  · have hh : ans A g y ρ 0 = ans A g y' ρ' 0 :=
      ans_eq g (by intro i hi; omega) (by simpa only [Safe, ite_true] using h0)
    simp only [Model.fixed, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, shift, hh]
  · have hh : ρ 0 = ρ' 0 := by simpa only [Safe, Bool.true_eq_false, ↓reduceIte] using h0
    simp only [Model.fixed, ↓reduceIte, Prod.fst_add, Prod.snd_add, shift]
    rw [add_comm z.1, ← sub_sub, add_comm z.1, ← sub_sub]
    exact hl D _ _ _ _ (L.consistent A g y ρ r) (L.consistent A g y' ρ' r')
      (L.parity A g y ρ r) (L.parity A g y' ρ' r') (first_equal g hh h) z.1 z.2

end Bridge.Layout

end

end Part

/- Disclosure.Paths -/
section Part

/-!
# Linking the path parities to local stops

The sum of all answers on every path is the value of Alice's row at
the chosen address. Only the free answers are used to shift the word.
At a leaf the parity supplies the missing answer. Independence at first
stops therefore suffices for the entire fixed density.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Tape Chain)
open Tree (Branch Node Draw Word Plan Ticket)

variable {n m c j d : ℕ} {w : ℕ → ℕ} {y y' : Bits n}

abbrev Source (d n : ℕ) (w : ℕ → ℕ) := Node d → Branch → Strip n w

def down (R : Source (d+1) n w) (s : Branch) : Source d n w :=
  fun u => R (some (s, u))

def mark (P : Plan) (d t : ℕ) (v : Ticket) (s : Branch) : Option (Fin 32) :=
  if t = d then some (P.leaf v) else (P.branch v s).map (Fin.castLE (by decide))

def Good (P : Plan) (a : Chain n m c) (y y' : Bits n) (j : ℕ) (D : Draw d)
    (R R' : Source d n a.w) : Prop :=
  ∀ u s, StripSafe a y y' (j + 10 * Tree.depth u) (R u s) (R' u s)
    (mark P d (Tree.depth u) (D u) s)

variable {a : Chain n m c} {ρ ρ' : Tape n a.w} {P : Plan}

theorem Good.below {D : Draw (d+1)} {R R' : Source (d+1) n a.w}
    (h : Good P a y y' j D R R') (s : Branch) :
    Good P a y y' (j+10) (Tree.child D s) (down R s) (down R' s) := by
  intro u t
  have hh := h (some (s,u)) t
  have hidx : j + 10 * (Tree.depth u + 1) = j + 10 + 10 * Tree.depth u := by omega
  simpa only [mark, Tree.depth, hidx, Nat.succ.injEq, Tree.child, down] using hh

theorem Good.top {D : Draw (d+1)} {R R' : Source (d+1) n a.w}
    (h : Good P a y y' j D R R') (s : Branch) :
    StripSafe a y y' j (R none s) (R' none s)
      ((P.branch (D none) s).map (Fin.castLE (by decide))) := by
  simpa [mark, Tree.depth] using h none s

noncomputable def compute (a : Chain n m c) (g : Bits n → F) (y : Bits n) :
    {d : ℕ} → ℕ → Tape n a.w → Source d n a.w → Word d
  | 0, j, ρ, R => fun i => ans a g y (extend j ρ (R () 0)) (j+i.val)
  | d+1, j, ρ, R => fun s =>
    let σ := extend j ρ (R none s)
    (fun i => ans a g y σ (j+i.val), compute a g y (d := d) (j+10) σ (down R s))

theorem leaf_answer (h : m = j + 32) (g : Bits n → F) (y : Bits n)
    (jρ : Tape n a.w) (r : Strip n a.w) (z : Tree.Leaf) (b : F) (i : Fin 32) :
    Tree.leafBit (rest a g y jρ j - b)
        (z + fun t => ans a g y (extend j jρ r) (j + t.val)) i =
      Tree.leafBit (-b) z i + ans a g y (extend j jρ r) (j + i.val) := by
  refine Fin.lastCases ?_ (fun t => ?_) i
  · rw [← rest_eq g y (extend_before j jρ r), rest_last h]
    simp only [Tree.leafBit, Fin.lastCases_last, Pi.add_apply, sum_add_distrib, Fin.val_last]
    abel
  · simp [Tree.leafBit]

theorem cut_equal (g : Bits n → F) {D : Draw d} {R R' : Source d n a.w}
    (hm : m = j + 10*d + 32) (h : Before j ρ ρ') (hs : Good P a y y' j D R R')
    (b : F) (z : Word d) :
    Tree.suffix P (rest a g y ρ j - b) D (z + compute a g y j ρ R) =
    Tree.suffix P (rest a g y' ρ' j - b) D (z + compute a g y' j ρ' R') := by
  induction d generalizing j ρ ρ' b with
  | zero =>
    have hv : StripSafe a y y' j (R () 0) (R' () 0) (some (P.leaf (D ()))) := by
      simpa [Tree.depth, mark] using hs () 0
    simp only [Nat.mul_zero, Nat.add_zero] at hm
    rw [Tree.suffix, Tree.suffix, compute, compute]
    apply congrArg Tree.stop
    exact (leaf_answer (a:=a) hm g y ρ (R () 0) z b _).trans
      ((congrArg (_ + ·) (stop_strip g h hv)).trans
       (leaf_answer (a:=a) hm g y' ρ' (R' () 0) z b _).symm)
  | succ d ih =>
    rw [Tree.suffix, Tree.suffix]
    apply prod_congr rfl
    intro s _
    have ht := hs.top s
    cases hq : P.branch (D none) s with
    | some i =>
      rw [hq, Option.map_some] at ht
      change Tree.stop ((z s).1 i + ans a g y (extend j ρ (R none s)) (j+i.val)) =
        Tree.stop ((z s).1 i + ans a g y' (extend j ρ' (R' none s)) (j+i.val))
      exact congrArg (fun x => Tree.stop ((z s).1 i + x)) (stop_strip g h ht)
    | none =>
      rw [hq, Option.map_none] at ht
      have he := before_strip h ht (l := 10) (by decide) (by simp)
      have hh := ih (j := j+10) (by omega) he (hs.below s)
        (b + ∑ i, (z s).1 i) (z s).2
      have step (t : Bits n) (σ : Tape n a.w) (r : Strip n a.w) :
          rest a g t (extend j σ r) (j+10) - (b + ∑ i, (z s).1 i) =
            rest a g t σ j - b -
              ∑ i : Fin 10, ((z s).1 i + ans a g t (extend j σ r) (j+i.val)) := by
        rw [rest_cons, rest_eq g t (extend_before j σ r), sum_add_distrib]
        abel
      rw [step, step] at hh
      exact hh

def fullShift (a : Chain n m c) (g : Bits n → F) (y : Bits n) (ρ : Tape n a.w)
    (R : Source d n a.w) : Tree.Full d :=
  (ans a g y ρ 0, compute a g y 1 ρ R)

theorem whole_equal (g : Bits n → F) {D : Draw d} {R R' : Source d n a.w}
    (hm : m = 33 + 10*d) (e : Bool) (hp : Safe a y y' ρ ρ' 0 (e = false))
    (hs : Good P a y y' 1 D R R') (z : Tree.Full d) :
    fixed P (g y) D e (z + fullShift a g y ρ R) =
      fixed P (g y') D e (z + fullShift a g y' ρ' R') := by
  cases e
  · have hh := ans_eq g (ρ := ρ) (ρ' := ρ') (j:=0) (a:=a) (y:=y) (y':=y')
      (by intro i hi; omega) (by simpa [Safe] using hp)
    simp only [fixed, fullShift, Prod.fst_add, Bool.false_eq_true, ↓reduceIte, hh]
  · have hh : Before 1 ρ ρ' := by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [Safe] using hp
    have hc := cut_equal g (by omega) hh hs z.1 z.2
    have step (t : Bits n) (σ : Tape n a.w) :
        rest a g t σ 1 - z.1 = g t - (z.1 + ans a g t σ 0) := by
      simp only [rest, sum_range_one]
      abel
    rw [step, step] at hc
    exact hc

end Disclosure

end

end Part

/- Disclosure.Masks -/
section Part

/-!
# Bob's entire message

At a given location, branch and role in the chain, only one packed block
per batch is needed. A slot recovers a block by taking linear combinations
with coefficients determined by the public design. The common prefix uses
a separate block in each slot.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Tape Chain Mask)
open Tree (Node Branch Plan)

variable {n m c k d : ℕ} {I L : Type}

def onTape (a : Chain n m c) (j : ℕ) (q : Mask n (a.w j)) : Tape n a.w :=
  Function.update 0 j q

theorem packed_safe [Fintype L] (a : Chain n m c) (j : ℕ) (q : Pack L n (a.w j))
    (y y' : Bits n) (φ v : L → F) (s : Prop)
    (he : ∑ l, φ l * v l = if s then 1 else 0) :
    Safe a y y' (onTape a j (readBlock φ (sendBlock (a.C j) y v q)))
      (onTape a j (readBlock φ (sendBlock (a.C j) y' v q))) j s := by
  simp only [Safe, onTape, Function.update_self]
  by_cases hs : s
  · rw [if_pos hs] at he ⊢
    rw [read_stop _ _ _ _ _ he, read_stop _ _ _ _ _ he]
  · rw [if_neg hs] at he ⊢
    rw [read_pass _ _ _ _ _ he, read_pass _ _ _ _ _ he]

def stage (u : Node d) (i : Fin 32) : ℕ := 1 + 10 * Tree.depth u + i.val

abbrev Message (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :=
  (I → Pack Unit n (a.w 0)) ×
    ((u : Node d) → Branch → (i : Fin 32) → Fin (b.groups u) →
      Pack (Term k 26) n (a.w (stage u i)))

variable (a : Chain n m c) (b : Batches (Node d) I)

def publish (x : Control b k) (y : Bits n) : Equiv.Perm (Message a b k) :=
  Equiv.prodCongr
    (Equiv.piCongrRight (fun i =>
      sendBlock (a.C 0) y (fun _ : Unit => if x.2 i = false then 1 else 0)))
    (Equiv.piCongrRight (fun u => Equiv.piCongrRight (fun _ : Branch =>
      Equiv.piCongrRight (fun i => Equiv.piCongrRight (fun t =>
        sendBlock (a.C (stage u i)) y (coefficient (x.1 u t)))))))

def front (q : Message a b k) (i : I) : Tape n a.w :=
  onTape a 0 (readBlock (fun _ => 1) (q.1 i))

def parts (P : Plan) (p : Design (Node d) I k 26) (q : Message a b k) (i : I) :
    Source d n a.w :=
  fun u s j => onTape a (stage u j)
    (readBlock (feature (p u i) (fun v =>
      if mark P d (Tree.depth u) v s = some j then 1 else 0))
      (q.2 u s j (b.bucket u i)))

theorem front_safe (x : Control b k) (y y' : Bits n) (q : Message a b k) (i : I) :
    Safe a y y' (front a b (publish a b x y q) i) (front a b (publish a b x y' q) i)
      0 (x.2 i = false) :=
  packed_safe a 0 (q.1 i) y y' (fun _ => 1)
    (fun _ => if x.2 i = false then 1 else 0) _ (by simp)

theorem parts_good (P : Plan) (p : Design (Node d) I k 26) (x : Control b k)
    (y y' : Bits n) (q : Message a b k) (i : I) :
    Good P a y y' 1 (b.draw p x.1 i)
      (parts a b P p (publish a b x y q) i) (parts a b P p (publish a b x y' q) i) := by
  intro u s j
  let h (v : Tree.Ticket) : F := if mark P d (Tree.depth u) v s = some j then 1 else 0
  exact packed_safe a (stage u j) (q.2 u s j (b.bucket u i)) y y'
    (feature (p u i) h) (coefficient (x.1 u (b.bucket u i))) _
    (by rw [feature_sum]; unfold h Batches.draw; split <;> simp_all)

def access (hm : m = 33 + 10*d) (P : Plan) (p : Design (Node d) I k 26) :
    Access P b p n (Message a b k) where
  publish := publish a b
  shift g y q i := fullShift a g y (front a b q i) (parts a b P p q i)
  agrees g x q z i y y' := whole_equal g hm (x.2 i) (front_safe a b x y y' q i)
    (parts_good a b P p x y y' q i) (z i)

end Disclosure

end

end Part

/- Bridge.Masks -/
section Part

/-!
# Address masking and the complete readout

Each slot uses a separate prefix mask. At a suffix port all slots in
one batch share a packed mask. The public design determines which linear
combination of its coordinates implements the local stop test.
-/

noncomputable section
namespace Bridge.Layout
open Disclosure Finset
open scoped Classical BigOperators
open Retrieval (Tape Chain)

variable {J W I : Type} {t m B n c k : ℕ} (L : Layout J W t m B)
  (A : Chain n (m+1) c) (b : Batches J I)

abbrev Message (k : ℕ) :=
  (I → Pack Unit n (A.w 0)) ×
    ((u : J) → (i : Fin B) → Fin (b.groups u) → Pack (Term k t) n (A.w (L.stage u i)))

def publish (x : Bridge.Control b k) (y : Bits n) : Equiv.Perm (L.Message A b k) :=
  Equiv.prodCongr
    (Equiv.piCongrRight (fun i =>
      sendBlock (A.C 0) y (fun _ : Unit => if x.2 i = false then 1 else 0)))
    (Equiv.piCongrRight (fun u =>
      Equiv.piCongrRight (fun i => Equiv.piCongrRight (fun a =>
        sendBlock (A.C (L.stage u i)) y (coefficient (x.1 u a))))))

def front (v : L.Message A b k) (i : I) : Tape n A.w :=
  onTape A 0 (readBlock (fun _ => 1) (v.1 i))

def parts (q : Design J I k t) (v : L.Message A b k) (i : I) :
    J × Fin B → Tape n A.w :=
  fun e => onTape A (L.stage e.1 e.2)
    (readBlock (feature (q e.1 i) (fun d => if L.mark e.1 e.2 d then 1 else 0))
      (v.2 e.1 e.2 (b.bucket e.1 i)))

theorem front_safe (x : Bridge.Control b k) (y y' : Bits n) (v : L.Message A b k) (i : I) :
    Safe A y y' (L.front A b (L.publish A b x y v) i) (L.front A b (L.publish A b x y' v) i)
      0 (x.2 i = false) :=
  packed_safe A 0 (v.1 i) y y' (fun _ => 1)
    (fun _ => if x.2 i = false then 1 else 0) _ (by simp)

theorem parts_good (q : Design J I k t) (x : Bridge.Control b k)
    (y y' : Bits n) (v : L.Message A b k) (i : I) :
    L.Good A (b.draw q x.1 i) y y'
      (L.parts A b q (L.publish A b x y v) i) (L.parts A b q (L.publish A b x y' v) i) := by
  intro e
  let h (d : Bits t) : F := if L.mark e.1 e.2 d then 1 else 0
  exact packed_safe A (L.stage e.1 e.2) (v.2 e.1 e.2 (b.bucket e.1 i)) y y'
    (feature (q e.1 i) h) (coefficient (x.1 e.1 (b.bucket e.1 i))) _
    (by rw [feature_sum]; rfl)

def access [AddCommGroup W] {P : Model J W t} (hl : L.Local P) (q : Design J I k t) :
    Bridge.Access P b q n (L.Message A b k) where
  publish := L.publish A b
  shift g y v i := L.shift A g y (L.front A b v i) (L.parts A b q v i)
  agrees g x v z i y y' := whole_equal g hl (x.2 i) (L.front_safe A b x y y' v i)
    (L.parts_good A b q x y y' v i) (z i)

end Bridge.Layout

end

end Part

/- Disclosure.Size -/
section Part

/-!
# Cardinalities and resource bounds

A batch at depth t requires masks whose widths grow as 1024^t.
We keep this weight in the sum until the batch count has been used.
The much larger space of free words enters Alice's width only through
a logarithm of its bit length.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Chain)
open Tree (Node Branch)

variable {n m c d k : ℕ} {I : Type} [Fintype I]

def terms (k : ℕ) := 2^26 * (k+1)^26

def blockWidth (n V w : ℕ) := n * (V + V^2 * w)

def messageBits (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :=
  blockWidth n 1 (a.w 0) * Fintype.card I +
    ∑ u, (∑ i, blockWidth n (terms k) (a.w (stage u i)) * b.groups u) * 5

set_option synthInstance.maxSize 8192 in
instance messageFintype (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :
    Fintype (Message a b k) := by
  unfold Message
  infer_instance

set_option synthInstance.maxSize 8192 in
theorem message_card (a : Chain n m c) (b : Batches (Node d) I) (k : ℕ) :
    Fintype.card (Message a b k) = 2 ^ messageBits a b k := by
  unfold Message messageBits blockWidth terms
  rw [Fintype.card_prod, Fintype.card_fun, card_pack, Fintype.card_unit, Fintype.card_pi,
    ← pow_mul, pow_add, ← prod_pow_eq_pow_sum]
  refine congrArg (Nat.mul _) ?_
  apply prod_congr rfl
  intro u _
  rw [Fintype.card_fun, Fintype.card_pi, pow_mul _ _ 5, ← prod_pow_eq_pow_sum]
  simp only [Branch, Fintype.card_fin, Fintype.card_fun, card_pack, card_term, ← pow_mul]

theorem word_card (d : ℕ) : Fintype.card (Tree.Word d) ≤ 2 ^ (50 * 5^d - 13) := by
  induction d with
  | zero =>
    change Fintype.card Tree.Leaf ≤ _
    rw [card_bits]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ d ih =>
    change Fintype.card (Branch → Tree.Segment × Tree.Word d) ≤ _
    rw [Fintype.card_fun, Fintype.card_prod, show Fintype.card Tree.Segment = _ from card_bits 10]
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ih) _) ?_
    rw [← pow_add, ← pow_mul, pow_succ 5]
    apply Nat.pow_le_pow_right (by decide)
    have : Fintype.card Branch = 5 := Fintype.card_fin _
    rw [this]
    have hp : 0 < 5 ^ d := by positivity
    omega

theorem words_card (S d : ℕ) :
    Fintype.card (Fin S → Tree.Full d) ≤ 2 ^ (64 * 5^d * S) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    show Fintype.card Tree.Bit = _ from ZMod.card 2]
  refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (word_card d)) _) ?_
  rw [← pow_succ', ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by have : 0 < 5^d := by positivity
                                                                     omega))

end Disclosure

end

end Part

/- Disclosure.Budget -/
section Part

/-!
# A bound for the cost of the masks and the controls

A constant number of roles per location and a polynomial in the seed
length suffice to encode the blocks for a batch. We charge every batch
for the largest possible stage in its location.
-/

noncomputable section
namespace Disclosure
open Finset
open scoped Classical BigOperators

open Retrieval (Chain)
open Tree (Node)

variable {n m c d S k K : ℕ}

def levels (n : ℕ) := Nat.log 2 (n+2)

def overhead (c k l : ℕ) := (terms k + 1)^2 * (1 + c * 2^32 * l^4)

theorem width_bound (a : Chain n m c) {t j : ℕ} (hj : j ≤ 32 + 10*t) :
    a.w j ≤ c * 2^32 * (levels n)^4 * 1024^t := by
  refine (a.width j).trans ?_
  calc
    _ ≤ c * 2^(32+10*t) * (levels n)^4 := by unfold levels; gcongr; norm_num
    _ = _ := by
      rw [pow_add, pow_mul 2 10, show (2:ℕ)^10 = 1024 by decide]
      ring

theorem block_bound (a : Chain n m c) {t j V : ℕ} (hv : V ≤ terms k + 1)
    (hj : j ≤ 32 + 10*t) :
    blockWidth n V (a.w j) ≤ n * overhead c k (levels n) * 1024^t := by
  have hh : V ≤ (terms k+1)^2 * 1024^t := by
    refine hv.trans (le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity)))
    nlinarith
  unfold blockWidth overhead
  calc
    _ ≤ n * ((terms k+1)^2 * 1024^t +
          (terms k+1)^2 * (c * 2^32 * levels n ^ 4 * 1024^t)) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hh
        (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) (width_bound a hj)))
    _ = _ := by ring

theorem message_bound (a : Chain n m c) (b : Batches (Node d) (Fin S))
    (hw : (∑ u, b.groups u * 1024 ^ Tree.depth u) ≤ 2*(d+1)*S) (k : ℕ) :
    messageBits a b k ≤ 321 * n * overhead c k (levels n) * (d+1) * S := by
  let L := n * overhead c k (levels n)
  have h0 : blockWidth n 1 (a.w 0) ≤ L := by
    simpa [L] using block_bound (k:=k) (t:=0) (V:=1) (j:=0) a (by omega) (by decide)
  have hu (u : Node d) :
      (∑ i, blockWidth n (terms k) (a.w (stage u i)) * b.groups u) * 5 ≤
        160 * L * (b.groups u * 1024 ^ Tree.depth u) := by
    calc
      _ ≤ (∑ _i : Fin 32, L * 1024 ^ Tree.depth u * b.groups u) * 5 := by
        apply Nat.mul_le_mul_right
        apply sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right _ (block_bound (k:=k) a (by omega) (by unfold stage; omega))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  unfold messageBits
  rw [Fintype.card_fin]
  calc
    _ ≤ L*S + ∑ u, 160 * L * (b.groups u * 1024 ^ Tree.depth u) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h0) (sum_le_sum (fun u _ => hu u))
    _ ≤ L * (d+1) * S + 160 * L * (2*(d+1)*S) := by
      rw [← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
        (Nat.mul_le_mul_left _ hw)
    _ = _ := by unfold L; ring

theorem control_bound (b : Batches (Node d) (Fin S))
    (hw : (∑ u, b.groups u * 1024 ^ Tree.depth u) ≤ 2*(d+1)*S) (k : ℕ) :
    b.controlBits k ≤ 2*(d+1)*S*k + S := by
  unfold Batches.controlBits
  rw [← sum_mul, Fintype.card_fin]
  refine Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_trans ?_ hw)) _
  exact sum_le_sum fun u _ => Nat.le_mul_of_pos_right _ (by positivity)

end Disclosure

end

end Part

/- Bridge.Size -/
section Part

/-!
# Width of the publication mask

A port of stage j has a width proportional to the location's weight,
which dominates 2^j. The bound sums these weights over batches, with
no further dependence on the number of paths.
-/

noncomputable section
namespace Bridge
open Disclosure Finset
open scoped Classical BigOperators
open Retrieval (Chain)

variable {J W I : Type} {t m B n c k : ℕ}

def arity (k t : ℕ) := 2^t * (k+1)^t

def overhead (c k t l : ℕ) := (arity k t + 1)^2 * (1 + c * l^4)

theorem block_bound {j V T : ℕ} (a : Chain n m c) (hv : V ≤ arity k t + 1)
    (hj : 2^j ≤ T) :
    blockWidth n V (a.w j) ≤ n * overhead c k t (levels n) * T := by
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hj
  have hh : V ≤ (arity k t+1)^2 * T := by
    refine hv.trans (le_trans ?_ (Nat.le_mul_of_pos_right _ ht))
    nlinarith
  have hw : a.w j ≤ c * levels n ^ 4 * T := by
    refine (a.width j).trans ?_
    unfold levels
    rw [mul_right_comm _ _ T]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
  unfold blockWidth overhead
  calc
    _ ≤ n * ((arity k t+1)^2 * T +
          (arity k t+1)^2 * (c * levels n ^ 4 * T)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hh
        (Nat.mul_le_mul (Nat.pow_le_pow_left hv _) hw))
    _ = _ := by ring

namespace Layout

variable [Fintype I] [Fintype J] [DecidableEq J] (L : Layout J W t m B)
  (a : Chain n (m+1) c) (b : Batches J I)

def messageBits (k : ℕ) :=
  blockWidth n 1 (a.w 0) * Fintype.card I +
    ∑ u, ∑ i, blockWidth n (arity k t) (a.w (L.stage u i)) * b.groups u

set_option synthInstance.maxSize 8192 in
instance messageFintype (k : ℕ) : Fintype (L.Message a b k) := by
  unfold Message
  infer_instance

set_option synthInstance.maxSize 8192 in
theorem message_card (k : ℕ) :
    Fintype.card (L.Message a b k) = 2 ^ L.messageBits a b k := by
  unfold Message messageBits blockWidth arity
  rw [Fintype.card_prod, Fintype.card_fun, card_pack, Fintype.card_unit, Fintype.card_pi,
    ← pow_mul, pow_add, ← prod_pow_eq_pow_sum]
  refine congrArg (Nat.mul _) ?_
  apply prod_congr rfl
  intro u _
  rw [Fintype.card_pi, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fin, Fintype.card_fun, card_pack, card_term, ← pow_mul]

omit [DecidableEq J] in
theorem message_bound (T : J → ℕ) (hw : ∀ u i, 2 ^ L.stage u i ≤ T u) (k : ℕ) :
    L.messageBits a b k ≤
      n * overhead c k t (levels n) * (Fintype.card I + B * ∑ u, b.groups u * T u) := by
  let R := n * overhead c k t (levels n)
  have h0 : blockWidth n 1 (a.w 0) ≤ R := by
    simpa [R] using block_bound (k:=k) (t:=t) (V:=1) (j:=0) (T:=1) a (by omega) (by decide)
  have hu (u : J) :
      (∑ i, blockWidth n (arity k t) (a.w (L.stage u i)) * b.groups u) ≤
        B * R * (b.groups u * T u) := by
    calc
      _ ≤ ∑ _i : Fin B, R * T u * b.groups u := by
        apply sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right _ (block_bound (k:=k) (t:=t) a (by omega) (hw u i))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  unfold messageBits
  calc
    _ ≤ R * Fintype.card I + ∑ u, B * R * (b.groups u * T u) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h0) (sum_le_sum (fun u _ => hu u))
    _ = _ := by rw [← mul_sum]; unfold R; ring

end Layout

theorem control_bound [Fintype I] [Fintype J] (b : Batches J I)
    (T : J → ℕ) (ht : ∀ u, 1 ≤ T u) (k : ℕ) :
    controlBits b k ≤ (∑ u, b.groups u * T u) * k + Fintype.card I := by
  unfold controlBits
  rw [← sum_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (sum_le_sum fun u _ => Nat.le_mul_of_pos_right _ (ht u))) _

end Bridge

end

end Part

/- Bridge.Cost -/
section Part

/-!
# Resource estimates

The weighted number of groups is at most K times L times S, where
L is the address logarithm and S the number of slots. Alice's list
index depends logarithmically on the alphabet bit counts, while the
publication uses a polynomial in L for each weighted batch.
-/

noncomputable section
namespace Bridge.Cost
open Disclosure Finset
open scoped Classical BigOperators

variable {K D B t n L S u : ℕ}

def control (K D : ℕ) := K*D + 1

theorem control_le (hL : 1 ≤ L) (hu : u ≤ K*L*S*(D*L) + S) :
    u ≤ control K D * L^2 * S := by
  refine hu.trans ?_
  calc
    _ ≤ K*L*S*(D*L) + L^2*S := Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ = _ := by unfold control; ring

theorem alphabet_log (B : ℕ) (hL : 1 ≤ L) (hs : L ≤ S) (hu : u ≤ K*L*S*(D*L) + S) :
    Nat.log 2 (u + (B+1)*S*S + 11) ≤ control K D + B + 12 + 3*S := by
  have hS : 1 ≤ S := hL.trans hs
  have h3 : S^3 ≤ 2^(3*S) := by
    refine (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2) : S < 2^S).le _).trans ?_
    rw [← pow_mul, mul_comm]
  have h2 : S^2 ≤ 2^(3*S) :=
    (Nat.pow_le_pow_right hS (by decide : 2 ≤ 3)).trans h3
  have hc : u ≤ control K D * 2^(3*S) := by
    refine (control_le hL hu).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
      (by rw [← pow_succ]; exact h3))
  have hw : (B+1)*S*S ≤ (B+1)*2^(3*S) := by
    rw [mul_assoc, ← sq]
    exact Nat.mul_le_mul_left _ h2
  have h : u + (B+1)*S*S + 11 ≤ 2^(control K D + B + 12 + 3*S) := by
    rw [pow_add]
    refine le_trans (b := (control K D + B + 12)*2^(3*S)) ?_
      (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide)).le)
    have hpos : 0 < 2^(3*S) := by positivity
    simp only [add_mul, one_mul] at hw ⊢
    omega
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _)

def alice (C : ℝ) (B K D : ℕ) := 20000 * (⌈C⌉₊+1) + control K D + B + 58

theorem alice_le (C : ℝ) (B : ℕ) (hL : 1 ≤ L) (hs : L ≤ S) (hu : u ≤ K*L*S*(D*L) + S) :
    CDS.baseWidth u ((B+1)*S*S) (Model.limit C S) ≤ alice C B K D * S := by
  have h := alphabet_log B hL hs hu
  have ht := Nat.le_mul_of_pos_right (control K D + B + 55) (hL.trans hs)
  unfold CDS.baseWidth Model.limit alice
  simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc] at *
  omega

theorem overhead_le (c D t : ℕ) (hL : 1 ≤ L) :
    Bridge.overhead c (D*L) t L ≤ Bridge.overhead c D t 1 * L^(2*t+4) := by
  have ht : arity (D*L) t + 1 ≤ (arity D t + 1)*L^t := by
    unfold arity
    rw [add_mul, mul_assoc, ← mul_pow (D+1) L, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show D*L+1 ≤ (D+1)*L by rw [add_mul, one_mul]; omega) _)) (one_le_pow₀ hL)
  have hw : 1 + c * L^4 ≤ (1+c*1^4)*L^4 := by
    rw [one_pow, mul_one, add_mul, one_mul]
    exact Nat.add_le_add_right (one_le_pow₀ hL) _
  unfold Bridge.overhead
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) hw).trans_eq ?_
  rw [mul_pow _ _ 2, ← pow_mul L, mul_comm t 2, pow_add L, mul_mul_mul_comm]

def bob (B K D c t : ℕ) := Bridge.overhead c D t 1 * (1+B*K)

theorem bob_le {b V c : ℕ} (hL : 1 ≤ L) (hv : V ≤ K*L*S)
    (hb : b ≤ n * Bridge.overhead c (D*L) t L * (S + B * V)) :
    b ≤ bob B K D c t * (n+1)*L^(2*t+5)*S := by
  have hh : S + B*V ≤ (1+B*K)*L*S := by
    refine (Nat.add_le_add (Nat.le_mul_of_pos_left S hL) (Nat.mul_le_mul_left B hv)).trans_eq ?_
    ring
  refine hb.trans ?_
  calc
    _ ≤ (n+1) * (Bridge.overhead c D t 1 * L^(2*t+4)) * ((1+B*K)*L*S) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (overhead_le c D t hL)) hh
    _ = _ := by unfold bob; rw [show 2*t+5 = 2*t+4+1 by omega, pow_succ L]; ring

def combined (C : ℝ) (B K D c t : ℕ) :=
  2*alice C B K D + 2*bob B K D c t + control K D + 40

theorem total {C : ℝ} {a b c : ℕ} (hL : 1 ≤ L) (hs : L ≤ S)
    (hu : u ≤ K*L*S*(D*L) + S)
    (ha : a ≤ alice C B K D * S)
    (hb : b ≤ bob B K D c t * (n+1)*L^(2*t+5)*S) :
    a ≤ combined C B K D c t * S ∧
    a + b + (b + u + a + 40) ≤ combined C B K D c t * (n+1)*L^(2*t+5)*S := by
  let T := (n+1)*L^(2*t+5)*S
  have ht : S ≤ T := Nat.le_mul_of_pos_left _ (by positivity)
  have h1 : a ≤ alice C B K D * T := ha.trans (Nat.mul_le_mul_left _ ht)
  have h2 : b ≤ bob B K D c t * T := by simpa only [T, mul_assoc] using hb
  have h3 : u ≤ control K D * T := by
    refine (control_le hL hu).trans ?_
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hL (by omega : 2 ≤ 2*t+5)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have ht' : 1 ≤ T := hL.trans (hs.trans ht)
  constructor
  · exact ha.trans (Nat.mul_le_mul_right _ (by unfold combined; omega))
  · rw [mul_assoc (combined _ _ _ _ _ _) _ (L^(2*t+5)), mul_assoc]
    change _ ≤ combined C B K D c t * T
    unfold combined
    simp only [add_mul, mul_assoc] at h2 h3 ⊢
    omega

end Bridge.Cost

end

end Part

/- Exact.Tails -/
section Part

/-!
# Products of independent tapes

Each coordinate may have its own finite tape space. We use this freedom to
condition each copy on a different message. The exponential moment bound
requires only the same upper bound on the error probability in every copy.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

theorem avg_coord_product {I : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    (f : ∀ i, K i → ℝ) :
    𝔼 t : (i : I) → K i, ∏ i, f i (t i) = ∏ i, 𝔼 x, f i x := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod, prod_div_distrib,
    Fintype.prod_sum]

theorem mass_pi {I O : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    (W : ∀ i, K i → O) (z : I → O) :
    mass (fun t : (i : I) → K i => fun i => W i (t i)) z = ∏ i, mass (W i) (z i) := by
  let e : {t : (i : I) → K i // (fun i => W i (t i)) = z} ≃
      ((i : I) → {k : K i // W i k = z i}) := {
    toFun := fun t i => ⟨t.val i, congrFun t.property i⟩
    invFun := fun a => ⟨fun i => (a i).val, funext (fun i => (a i).property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold mass
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]

/-- The probability of an event is the average of its indicator. -/
theorem mass_decide {R : Type} [Fintype R] (E : R → Prop) {hE : DecidablePred E} :
    mass (fun r => decide (E r)) true = 𝔼 r, if E r then (1:ℝ) else 0 := by
  rw [mass_eq_avg]
  apply Finset.expect_congr rfl
  intro r _
  by_cases h : E r <;> simp [h]

theorem avg_ite {R : Type} [Fintype R] [Nonempty R] (E : R → Prop) {hE : DecidablePred E}
    (a b : ℝ) :
    𝔼 r, (if E r then a else b) = b + (a - b) * 𝔼 r, (if E r then (1:ℝ) else 0) := by
  calc 𝔼 r, (if E r then a else b)
      = 𝔼 r, (b + (a - b) * (if E r then (1:ℝ) else 0)) := by
        apply Finset.expect_congr rfl
        intro r _
        by_cases h : E r <;> simp [h]
    _ = 𝔼 _r : R, b + 𝔼 r, (a - b) * (if E r then (1:ℝ) else 0) :=
        Finset.expect_add_distrib _ _ _
    _ = b + (a - b) * 𝔼 r, (if E r then (1:ℝ) else 0) := by
        rw [Fintype.expect_const, Finset.mul_expect]

/-- A bound that holds for every value of the first part of the tape holds
on average. -/
theorem mass_prod_le {U T : Type} [Fintype U] [Nonempty U] [Fintype T] (P : U → T → Prop)
    {hP : ∀ u, DecidablePred (P u)} (b : ℝ)
    (h : ∀ u, mass (fun t => decide (P u t)) true ≤ b) :
    mass (fun t : U × T => decide (P t.1 t.2)) true ≤ b := by
  rw [mass_eq_avg, avg_prod]
  calc _ ≤ 𝔼 _u : U, b := by
        apply Finset.expect_le_expect
        intro u _
        have hu := h u
        rw [mass_eq_avg] at hu
        exact hu
    _ = b := Fintype.expect_const b

/-- The law of a function of both parts of the tape is the average over the
first part. -/
theorem mass_fst {U T O : Type} [Fintype U] [Fintype T] (F : U → T → O) (z : O) :
    mass (fun t : U × T => F t.1 t.2) z = 𝔼 u, mass (F u) z := by
  rw [mass_eq_avg, avg_prod]
  apply Finset.expect_congr rfl
  intro u _
  rw [mass_eq_avg]

/-- The tail bound. If each of the independent events `E i` has probability
at most `ε`, then at least `τ` of them occur with probability at most
`(1 + (λ - 1) ε) ^ |I| / λ ^ τ`, for every `λ ≥ 1`. -/
theorem tail_bound {I : Type} {R : I → Type} [Fintype I] [∀ i, Fintype (R i)]
    [∀ i, Nonempty (R i)] (E : ∀ i, R i → Prop)
    {hE : ∀ i, DecidablePred (E i)} (ε lam : ℝ) (hlam : 1 ≤ lam) (τ : ℕ)
    (h : ∀ i, mass (fun r => decide (E i r)) true ≤ ε) :
    mass (fun ρ : (i : I) → R i => decide (τ ≤ (univ.filter fun i => E i (ρ i)).card)) true ≤
      (1 + (lam - 1) * ε) ^ Fintype.card I / lam ^ τ := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  rw [mass_decide]
  have hprod : ∀ ρ : (i : I) → R i, ∏ i, (if E i (ρ i) then lam else 1) =
      lam ^ (univ.filter fun i => E i (ρ i)).card := by
    intro ρ
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  calc 𝔼 ρ : (i : I) → R i, (if τ ≤ (univ.filter fun i => E i (ρ i)).card then (1:ℝ) else 0)
      ≤ 𝔼 ρ : (i : I) → R i, (∏ i, (if E i (ρ i) then lam else 1)) / lam ^ τ := by
        apply Finset.expect_le_expect
        intro ρ _
        rw [hprod]
        split_ifs with hτ
        · rw [one_le_div (by positivity)]
          exact pow_le_pow_right₀ hlam hτ
        · positivity
    _ = (∏ i, 𝔼 r, (if E i r then lam else 1)) / lam ^ τ := by
        rw [← Finset.expect_div, avg_coord_product (K := R) (fun i r => if E i r then lam else 1)]
    _ ≤ (∏ _i : I, (1 + (lam - 1) * ε)) / lam ^ τ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.prod_le_prod
        · intro i _
          apply Finset.expect_nonneg
          intro r _
          split_ifs <;> positivity
        · intro i _
          rw [avg_ite]
          have hi := h i
          rw [mass_decide] at hi
          have := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hlam)
          linarith
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end CDS.Compiler

end

end Part

/- Exact.Empirical -/
section Part

/-!
# A finite list for many bounded tests

Use both signs of each centered test. On a uniform random list the expected
sum of the exponential moments is at most the number of signed tests.
Choose a list whose sum is at most this bound. Each individual moment then
bounds the discrepancy of its test.
-/

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

private theorem exp_linear {x a : ℝ} (hx : |x| ≤ 1 / 2) (ha : 2 * x ^ 2 ≤ a) :
    Real.exp (x - a) ≤ 1 + x := by
  have hp : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  apply (Real.le_log_iff_exp_le hp).mp
  calc x - a ≤ x / (1 + x) := by
        rw [le_div_iff₀ hp]
        have ha0 : 0 ≤ a := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha0]
    _ = 1 - (1 + x)⁻¹ := by field_simp; ring
    _ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hp

variable {T Z I : Type} [Fintype T] [Fintype Z] [Nonempty Z] [Fintype I]

private theorem exp_mean {W t a : ℝ} (ht : 0 < t) (hW : t * W ≤ 1 / 2)
    (ha : 2 * (t * W) ^ 2 ≤ a) (g : Z → ℝ) (hg : ∀ z, |g z| ≤ W)
    (hmean : (𝔼 z, g z) = 0) :
    (𝔼 L : I → Z, ∏ i, Real.exp (t * g (L i) - a)) ≤ 1 := by
  rw [avg_coord_product (K := fun _ : I => Z) (fun _ z => Real.exp (t * g z - a))]
  apply prod_le_one
  · intro i _
    exact expect_nonneg fun _ _ => (Real.exp_pos _).le
  intro i _
  calc (𝔼 z, Real.exp (t * g z - a)) ≤ 𝔼 z, (1 + t * g z) := by
        apply expect_le_expect
        intro z _
        have hb : |t * g z| ≤ t * W := by
          rw [abs_mul, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left (hg z) ht.le
        apply exp_linear (hb.trans hW)
        refine le_trans ?_ ha
        rw [← sq_abs (t * g z)]
        gcongr
    _ = 1 := by
        rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, hmean, mul_zero, add_zero]

private theorem signed_list [Nonempty I] {d : ℕ} (hT : Fintype.card T ≤ 2 ^ d)
    {W t a ε : ℝ} (ht : 0 < t) (hW : t * W ≤ 1 / 2) (ha : 2 * (t * W) ^ 2 ≤ a)
    (hε : t * ε = 2 * a) (hsize : (d : ℝ) ≤ Fintype.card I * a) (g : T → Z → ℝ)
    (hg : ∀ j z, |g j z| ≤ W) (hmean : ∀ j, (𝔼 z, g j z) = 0) :
    ∃ L : I → Z, ∀ j, (𝔼 i, g j (L i)) ≤ ε := by
  let P (L : I → Z) (j : T) := ∏ i, Real.exp (t * g j (L i) - a)
  have hall : (𝔼 L, ∑ j, P L j) ≤ Fintype.card T := by
    rw [expect_sum_comm]
    calc (∑ j, 𝔼 L, P L j) ≤ ∑ _j : T, (1 : ℝ) :=
          sum_le_sum fun j _ => exp_mean ht hW ha (g j) (hg j) (hmean j)
      _ = Fintype.card T := by simp
  obtain ⟨L, _, hL⟩ := exists_le_of_expect_le univ_nonempty hall
  refine ⟨L, fun j => ?_⟩
  have hsum : ∑ i, (t * g j (L i) - a) ≤ (d : ℝ) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_sum]
    calc P L j ≤ ∑ j', P L j' :=
          single_le_sum (f := P L) (fun j' _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
            (mem_univ j)
      _ ≤ Fintype.card T := hL
      _ ≤ (2 : ℝ) ^ d := by exact_mod_cast hT
      _ ≤ Real.exp 1 ^ d := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) d
      _ = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_left _ ht
  rw [hε, Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  rw [div_le_iff₀ hi]
  linarith

private theorem sample_size (d k : ℕ) :
    (d + 1) * (80000000000 * (2 ^ k) ^ 2) ≤ 2 ^ (2 * k + Nat.log 2 (d + 1) + 40) := by
  have h := (Nat.lt_pow_succ_log_self (b := 2) (by decide) (d + 1)).le
  calc (d + 1) * (80000000000 * (2 ^ k) ^ 2)
      ≤ (2 ^ (Nat.log 2 (d + 1) + 1)) * (2 ^ 39 * (2 ^ k) ^ 2) := by
        gcongr
        norm_num
    _ = 2 ^ (2 * k + Nat.log 2 (d + 1) + 40) := by ring

/-- A list with uniformly small error for all the tests. An index into the
list uses twice the logarithm of the range bound, plus the logarithm of
one more than the test description length and a constant. -/
theorem empirical {d k : ℕ} (hT : Fintype.card T ≤ 2 ^ d) (F : T → Z → ℝ)
    (hF : ∀ j z, 0 ≤ F j z ∧ F j z ≤ 2 ^ k) :
    ∃ L : Input (2 * k + Nat.log 2 (d + 1) + 40) → Z,
      ∀ j, |(𝔼 i, F j (L i)) - 𝔼 z, F j z| ≤ 1 / 100000 := by
  let W : ℝ := 2 ^ k
  let t := 1 / (400000 * W ^ 2)
  let a := 1 / (80000000000 * W ^ 2)
  let I := Input (2 * k + Nat.log 2 (d + 1) + 40)
  have hW : 1 ≤ W := one_le_pow₀ (by norm_num)
  have hW0 : 0 < W := by linarith
  have ht : 0 < t := by unfold t; positivity
  have htW : t * W ≤ 1 / 2 := by
    unfold t
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have ha : 2 * (t * W) ^ 2 ≤ a := by
    unfold t a
    refine le_of_eq ?_
    field_simp
    ring
  have hε : t * (1 / 100000) = 2 * a := by unfold t a; ring
  have hsize : ((d + 1 : ℕ) : ℝ) ≤ Fintype.card I * a := by
    unfold I a W
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_one_div,
      le_div_iff₀ (by positivity)]
    exact_mod_cast sample_size d k
  have hcount : Fintype.card (T × Bool) ≤ 2 ^ (d + 1) := by
    rw [Fintype.card_prod, Fintype.card_bool, pow_succ]
    exact Nat.mul_le_mul_right _ hT
  let avg (j : T) := 𝔼 z, F j z
  let g (j : T × Bool) (z : Z) := if j.2 then F j.1 z - avg j.1 else avg j.1 - F j.1 z
  have hg : ∀ j z, |g j z| ≤ W := by
    rintro ⟨j,b⟩ z
    have hl : 0 ≤ avg j := expect_nonneg fun w _ => (hF j w).1
    have hu : avg j ≤ W := by
      exact (expect_le_expect (g := fun _ => W) (s := univ)
        (fun w _ => (hF j w).2)).trans (Fintype.expect_const W).le
    have hz : F j z ≤ W := (hF j z).2
    cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte] <;> rw [abs_le] <;>
      constructor <;> linarith [(hF j z).1]
  have hmean : ∀ j, (𝔼 z, g j z) = 0 := by
    rintro ⟨j,b⟩
    cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte, expect_sub_distrib,
      Fintype.expect_const, avg, sub_self]
  obtain ⟨L, hL⟩ := signed_list hcount ht htW ha hε hsize g hg hmean
  refine ⟨L, fun j => abs_le.mpr ?_⟩
  have lo := hL (j,false)
  have hi := hL (j,true)
  simp only [g, Bool.false_eq_true, ↓reduceIte, expect_sub_distrib,
    Fintype.expect_const, avg] at lo hi
  exact ⟨by linarith, hi⟩

end CDS.Compiler

end Part

/- Exact.Observables -/
section Part

/-!
# Tests taking values in the unit interval

A bound on the change of expectation of every such test implies a total
variation bound. We use tests to measure the errors from rounding the
control probabilities and sampling on a public list.
-/

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

variable {T A I : Type} [Fintype T] [Fintype A] [Fintype I]

def UnitTest {S : Type} (h : S → ℝ) : Prop := ∀ s, 0 ≤ h s ∧ h s ≤ 1

theorem mean_bound [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    (𝔼 a, f a) ≤ c := by
  exact (expect_le_expect (g := fun _ => c) (fun a _ => h a)).trans (Fintype.expect_const c).le

theorem mean_map (u : T → A) (h : A → ℝ) :
    (𝔼 t, h (u t)) = ∑ a, mass u a * h a := by
  simp_rw [mass_eq_avg, expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro t _
  simp [ite_mul]

omit [Fintype A] in
theorem test_mean [Nonempty T] (u : T → A) {h : A → ℝ} (hh : UnitTest h) :
    0 ≤ (𝔼 t, h (u t)) ∧ (𝔼 t, h (u t)) ≤ 1 :=
  ⟨expect_nonneg fun _ _ => (hh _).1, mean_bound fun _ => (hh _).2⟩

theorem distance_of_tests (u v : T → A) {δ : ℝ}
    (h : ∀ g : A → ℝ, UnitTest g → (𝔼 t, g (u t)) - (𝔼 t, g (v t)) ≤ δ) :
    distance u v ≤ δ := by
  let g (a : A) : ℝ := if count v a ≤ count u a then 1 else 0
  have hg : UnitTest g := by intro a; unfold g; split <;> norm_num
  have eq (a : A) : (mass u a - mass v a) * g a =
      ((count u a - count v a : ℕ) : ℝ) / Nat.card T := by
    change ((count u a : ℝ) / Nat.card T - (count v a : ℝ) / Nat.card T) * _ = _
    by_cases ha : count v a ≤ count u a
    · simp [g, ha, Nat.cast_sub ha, sub_div]
    · simp [g, ha, Nat.sub_eq_zero_of_le (le_of_not_ge ha)]
  have he := h g hg
  rw [mean_map, mean_map, ← sum_sub_distrib] at he
  simp_rw [← sub_mul, eq] at he
  rw [← sum_div, ← Nat.cast_sum] at he
  rw [distance_eq_excess]
  exact he

theorem weighted_bound {p h : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hh : UnitTest h) : 0 ≤ ∑ a, p a * h a ∧ ∑ a, p a * h a ≤ 1 := by
  constructor
  · exact sum_nonneg fun a _ => mul_nonneg (hp a) (hh a).1
  · exact (sum_le_sum (fun a _ => mul_le_of_le_one_right (hp a) (hh a).2)).trans hp1.le

theorem weighted_change {p q h : A → ℝ} (hh : UnitTest h) :
    |(∑ a, p a * h a) - ∑ a, q a * h a| ≤ ∑ a, |p a - q a| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hh a).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh a).2

/-- A sampler whose law has small total absolute error. -/
def Samples (u : T → A) (p : A → ℝ) (δ : ℝ) : Prop :=
  ∑ a, |mass u a - p a| ≤ δ

/-- A sampler that approximates the expectations against a density.
The density may be slightly unnormalized on the chosen list. -/
def Tests (u : T → A) (q : A → ℝ) (δ : ℝ) : Prop :=
  ∀ h : A → ℝ, UnitTest h → |(𝔼 t, h (u t)) - 𝔼 a, q a * h a| ≤ δ

/-- Two sampling errors add when the outer law is measured by total
absolute error and the inner sampler is measured by unit tests. -/
theorem mixture [Nonempty I] {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {u : T → A} {δ ε : ℝ} (hu : Samples u p δ) {Z : Type} [Fintype Z]
    {v : A → I → Z} {q : A → Z → ℝ} (hv : ∀ a, Tests (v a) (q a) ε)
    (h : A → Z → ℝ) (hh : ∀ a, UnitTest (h a)) :
    |(𝔼 t : T × I, h (u t.1) (v (u t.1) t.2)) -
      ∑ a, p a * (𝔼 z, q a z * h a z)| ≤ δ + ε := by
  let w (a : A) := 𝔼 i, h a (v a i)
  have hw : UnitTest w := fun a => test_mean (v a) (hh a)
  rw [avg_prod, mean_map u w]
  refine (abs_sub_le _ (∑ a, p a * w a) _).trans (add_le_add
    ((weighted_change hw).trans hu) ?_)
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ a, p a * ε := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp a)]
        exact mul_le_mul_of_nonneg_left (hv a (h a) (hh a)) (hp a)
    _ = ε := by rw [← sum_mul, hp1, one_mul]

end CDS.Compiler

end Part

/- Exact.Rounding -/
section Part

/-!
# Sampling with fair bits

Give every atom the integer part of its desired number of tickets. Any
remaining tickets can go to one fixed atom. The total deficit before
filling is at most the number of atoms. This also handles sampling from
a density whose average differs slightly from one.
-/

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

abbrev Tickets (n : ℕ) := Input n

theorem card_tickets (n : ℕ) : Fintype.card (Tickets n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

variable {T A : Type} [Fintype T] [Nonempty T] [Fintype A]

private theorem round_law (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    ∃ u : T → A, Samples u p (2 * Fintype.card A / Nat.card T) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp at hp1
  let a₀ := Classical.choice hA
  let N := Nat.card T
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.card_pos (α := T))
  let m (a : A) := ⌊p a * N⌋₊
  have hm : ∑ a, m a ≤ N := by
    have hc : ∑ a, (m a : ℝ) ≤ N := by
      calc _ ≤ ∑ a, p a * N := sum_le_sum fun a _ => Nat.floor_le (mul_nonneg (hp a) hN.le)
        _ = N := by rw [← sum_mul, hp1, one_mul]
    exact_mod_cast hc
  let w (a : A) := m a + if a = a₀ then N - ∑ b, m b else 0
  have hw : ∑ a, w a = Nat.card T := by
    simpa [w, sum_add_distrib, N] using Nat.add_sub_of_le hm
  obtain ⟨u, hu⟩ := sample_counts (R := T) w hw
  have lower (a : A) : p a - 1 / N ≤ mass u a := by
    change p a - 1 / N ≤ (count u a : ℝ) / N
    rw [hu, le_div_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne']
    have hfloor : p a * N < (m a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hf : (m a : ℝ) ≤ w a := by exact_mod_cast (Nat.le_add_right (m a) _)
    linarith
  refine ⟨u, ?_⟩
  unfold Samples
  calc _ ≤ ∑ a, (mass u a - p a + 2 / N) := by
        apply sum_le_sum
        intro a _
        have hn : (0 : ℝ) ≤ 2 / N := by positivity
        have htwo : (2 : ℝ) / N = 2 * (1 / N) := by ring
        rw [abs_le]
        constructor <;> linarith [lower a]
    _ = 2 * Fintype.card A / Nat.card T := by
        rw [sum_add_distrib, sum_sub_distrib, sum_mass, hp1, sum_const, card_univ, nsmul_eq_mul]
        unfold N
        ring

/-- Twenty extra bits suffice for error at most `1 / 100000`. -/
theorem fair_sample {a : ℕ} (hA : Fintype.card A ≤ 2 ^ a) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    ∃ u : Tickets (a + 20) → A, Samples u p (1 / 100000) := by
  obtain ⟨u, hu⟩ := round_law (T := Tickets (a + 20)) p hp hp1
  unfold Samples at hu
  refine ⟨u, hu.trans ?_⟩
  have hc : (Fintype.card A : ℝ) ≤ 2 ^ a := by exact_mod_cast hA
  rw [Nat.card_eq_fintype_card, card_tickets, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]

/-- On a nearly normalized list, normalization and rounding cost at most
`2 / 100000` against any test in the unit interval. -/
theorem fair_density {a : ℕ} (q : Tickets a → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hmean : |(𝔼 i, q i) - 1| ≤ 1 / 100000) :
    ∃ u : Tickets (a + 20) → Tickets a, Tests u q (2 / 100000) := by
  let S := ∑ i, q i
  have hS : 0 < S := by
    have hm : 0 < 𝔼 i, q i := by linarith [(abs_le.mp hmean).1]
    rw [Fintype.expect_eq_sum_div_card] at hm
    by_contra! hle
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hle (by positivity))) hm
  let p (i : Tickets a) := q i / S
  have hp (i : Tickets a) : 0 ≤ p i := div_nonneg (hq i) hS.le
  have hp1 : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div]
    exact div_self hS.ne'
  obtain ⟨u,hu⟩ := fair_sample (a := a) (card_tickets _).le p hp hp1
  refine ⟨u, ?_⟩
  intro h hh
  have hv := weighted_bound hp hp1 hh
  have hmul : (𝔼 i, q i * h i) = (𝔼 i, q i) * (∑ i, p i * h i) := by
    simp only [p, div_mul_eq_mul_div, Fintype.expect_eq_sum_div_card]
    rw [← sum_div]
    change _ = S * _ / _
    field_simp
  have hnorm : |(∑ i, p i * h i) - 𝔼 i, q i * h i| ≤ 1 / 100000 := by
    rw [hmul, ← one_sub_mul, abs_mul, abs_of_nonneg hv.1, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hmean
  rw [mean_map]
  refine (abs_sub_le _ (∑ i, p i * h i) _).trans ?_
  exact (add_le_add ((weighted_change hh).trans hu) hnorm).trans (by norm_num)

end CDS.Compiler

end Part

/- Exact.Truncate -/
section Part

/-!
# Discarding rare controls

On the exceptional controls replace both densities by the uniform law. The
cost in the absolute difference of the two laws is at most twice the
discarded probability. The cost in correctness is at most that probability.
Locality survives because the discarded controls are independent of the
address, the mask and the secret.
-/

noncomputable section

namespace CDS.BaseData
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  (d : BaseData f K Z M b u D k)

def trunc (s : Bit) (θ : Bool) (i : K) (z : Z) :=
  if d.Tall i then 1 else d.E s θ i z

def loss (s : Bit) (z : Z) : ℝ := if d.h z = s then 0 else 1

def gap (z : Z) : ℝ :=
  ∑ i, d.p i * (d.trunc 0 false i z - d.trunc 1 false i z)

theorem loss_unit (s : Bit) : UnitTest (d.loss s) := by
  intro z
  unfold loss
  split <;> norm_num

theorem trunc_range (s : Bit) (θ : Bool) (i : K) (z : Z) :
    0 ≤ d.trunc s θ i z ∧ d.trunc s θ i z ≤ 2 ^ k := by
  unfold trunc
  split_ifs with h
  · exact ⟨zero_le_one, one_le_pow₀ (by norm_num)⟩
  · exact ⟨d.E_nonneg s θ i z, d.bounded s θ i h z⟩

theorem trunc_mean (s : Bit) (θ : Bool) (i : K) : (𝔼 z, d.trunc s θ i z) = 1 := by
  by_cases ht : d.Tall i
  · simp [trunc, ht]
  · simp only [trunc, ht, ↓reduceIte, d.E_mean]

theorem trunc_locality (x : X) (s : Bit) (i : K) (r : M) (z : Z) (y y' : Input n) :
    d.trunc s (f x y) i (z + d.shift x y (d.publish i y r)) =
      d.trunc s (f x y') i (z + d.shift x y' (d.publish i y' r)) := by
  unfold trunc
  rw [d.locality x s i r z y y']

theorem gap_bound (z : Z) : |d.gap z| ≤ (2 : ℝ) ^ k := by
  let w (s : Bit) := ∑ i, d.p i * d.trunc s false i z
  have hw (s : Bit) : 0 ≤ w s ∧ w s ≤ 2 ^ k := by
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (d.p_nonneg i) (d.trunc_range s false i z).1
    calc w s ≤ ∑ i, d.p i * 2 ^ k :=
          sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (d.trunc_range s false i z).2 (d.p_nonneg i)
      _ = 2 ^ k := by rw [← sum_mul, d.p_sum, one_mul]
  unfold gap
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  change |w 0 - w 1| ≤ _
  rw [abs_le]
  constructor <;> linarith [(hw 0).1, (hw 1).1, (hw 0).2, (hw 1).2]

theorem trunc_private : (𝔼 z, |d.gap z|) ≤ 12 / 10000 := by
  let g (z : Z) := ∑ i, d.p i * (d.E 0 false i z - d.E 1 false i z)
  let e (i : K) (z : Z) :=
    if d.Tall i then d.p i * (d.E 0 false i z + d.E 1 false i z) else 0
  have he (z : Z) : |d.gap z - g z| ≤ ∑ i, e i z := by
    unfold gap g
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases ht : d.Tall i
    · simp only [trunc, e, ht, ↓reduceIte, sub_self, mul_zero, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (d.p_nonneg i)]
      apply mul_le_mul_of_nonneg_left _ (d.p_nonneg i)
      rw [abs_le]
      constructor <;> linarith [d.E_nonneg 0 false i z, d.E_nonneg 1 false i z]
    · simp [trunc, e, ht]
  have hm (i : K) : (𝔼 z, e i z) = 2 * (if d.Tall i then d.p i else 0) := by
    by_cases ht : d.Tall i
    · simp only [e, ht, ↓reduceIte, ← mul_expect, expect_add_distrib, d.E_mean]
      ring
    · simp [e, ht]
  calc (𝔼 z, |d.gap z|) ≤ 𝔼 z, ((∑ i, e i z) + |g z|) := by
        apply expect_le_expect
        intro z _
        calc |d.gap z| = |d.gap z - g z + g z| := by rw [sub_add_cancel]
          _ ≤ |d.gap z - g z| + |g z| := abs_add_le _ _
          _ ≤ _ := add_le_add_left (he z) _
    _ = 2 * (∑ i, if d.Tall i then d.p i else 0) + 𝔼 z, |g z| := by
        rw [expect_add_distrib, expect_sum_comm]
        simp_rw [hm, ← mul_sum]
    _ ≤ 12 / 10000 := by
        have hp : (𝔼 z, |g z|) ≤ 1 / 1000 := d.privacy
        linarith [d.tall_mass]

theorem trunc_correct (s : Bit) :
    (∑ i, d.p i * (𝔼 z, d.trunc s true i z * d.loss s z)) ≤ 11 / 10000 := by
  have hcorrect : (∑ i, d.p i * (𝔼 z, d.E s true i z * d.loss s z)) ≤ 1 / 1000 :=
    d.correctness s
  calc _ ≤ ∑ i, (d.p i * (𝔼 z, d.E s true i z * d.loss s z) +
          (if d.Tall i then d.p i else 0)) := by
        apply sum_le_sum
        intro i _
        by_cases ht : d.Tall i
        · simp only [trunc, ht, ↓reduceIte, one_mul]
          have he : 0 ≤ 𝔼 z, d.E s true i z * d.loss s z :=
            expect_nonneg fun z _ => mul_nonneg (d.E_nonneg s true i z) (d.loss_unit s z).1
          have hl : (𝔼 z, d.loss s z) ≤ 1 := mean_bound fun z => (d.loss_unit s z).2
          exact (mul_le_of_le_one_right (d.p_nonneg i) hl).trans
            (le_add_of_nonneg_left (mul_nonneg (d.p_nonneg i) he))
        · simp [trunc, ht]
    _ ≤ 11 / 10000 := by
        rw [sum_add_distrib]
        linarith [d.tall_mass]

end CDS.BaseData

end

end Part

/- Exact.Tests -/
section Part

/-!
# The public list

The tests use only a control, a group shift and a constant number of bits.
The privacy test approximates the mean absolute difference of the two
densities after mixing over controls. The number of tests is independent of
the size of Alice's input space.
-/

noncomputable section

namespace CDS.BaseData
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  (d : BaseData f K Z M b u D k)

abbrev Label (u D k : ℕ) := Tickets (baseWidth u D k)

/-- Uniform estimates for every shift, including shifts determined by
different addresses and controls. -/
structure GoodList (L : Label u D k → Z) : Prop where
  normalized : ∀ s θ i v, |(𝔼 j, d.trunc s θ i (L j + v)) - 1| ≤ 1 / 100000
  correct : ∀ s i v,
    (𝔼 j, d.trunc s true i (L j + v) * d.loss s (L j + v)) ≤
      (𝔼 z, d.trunc s true i z * d.loss s z) + 1 / 100000
  private_bound : ∀ v, (𝔼 j, |d.gap (L j + v)|) ≤ 121 / 100000

private abbrev Test (K Z : Type) := (Bit × Bool × K × Z × Bool) ⊕ Z

private def observe (t : Test K Z) (z : Z) : ℝ :=
  match t with
  | .inl (s, θ, i, v, a) => d.trunc s θ i (z + v) * (if a then d.loss s (z + v) else 1)
  | .inr v => |d.gap (z + v)|

include d in
private theorem test_count : Fintype.card (Test K Z) ≤ 2 ^ (u + D + 10) := by
  simp only [Test, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  have hK := d.cardK
  have hZ := d.cardZ
  calc _ ≤ 2 * (2 * (2 ^ u * (2 ^ D * 2))) + 2 ^ D := by gcongr
    _ ≤ 2 ^ (u + D + 10) := by
        have h1 : 1 ≤ (2 : ℕ) ^ u := one_le_pow₀ (by decide)
        have h2 := Nat.mul_le_mul_right (2 ^ D) h1
        rw [pow_add, pow_add]
        norm_num
        nlinarith

private theorem test_range (t : Test K Z) (z : Z) :
    0 ≤ d.observe t z ∧ d.observe t z ≤ 2 ^ k := by
  rcases t with ⟨s, θ, i, v, a⟩ | v
  · have hb := d.trunc_range s θ i (z + v)
    cases a
    · simpa only [observe, Bool.false_eq_true, ↓reduceIte, mul_one] using hb
    · have hl := d.loss_unit s (z + v)
      exact ⟨mul_nonneg hb.1 hl.1, (mul_le_of_le_one_right hb.1 hl.2).trans hb.2⟩
  · exact ⟨abs_nonneg _, d.gap_bound (z + v)⟩

private theorem shift_mean (v : Z) (g : Z → ℝ) :
    (𝔼 z, g (z + v)) = 𝔼 z, g z :=
  Fintype.expect_equiv (Equiv.addRight v) _ _ fun _ => rfl

theorem good_list : ∃ L, d.GoodList L := by
  obtain ⟨L, hL⟩ := empirical d.test_count d.observe d.test_range
  refine ⟨L, ?_, ?_, ?_⟩
  · intro s θ i v
    have h := hL (.inl (s, θ, i, v, false))
    simp only [observe, Bool.false_eq_true, ↓reduceIte, mul_one] at h
    rw [shift_mean v (d.trunc s θ i), d.trunc_mean] at h
    exact h
  · intro s i v
    have h := (abs_le.mp (hL (.inl (s, true, i, v, true)))).2
    simp only [observe, ↓reduceIte] at h
    rw [shift_mean v (fun z => d.trunc s true i z * d.loss s z)] at h
    exact sub_le_iff_le_add'.mp h
  · intro v
    have h := (abs_le.mp (hL (.inr v))).2
    simp only [observe] at h
    rw [shift_mean v (fun z => |d.gap z|)] at h
    exact (sub_le_iff_le_add'.mp h).trans
      ((add_le_add_left d.trunc_private _).trans (by norm_num))

end CDS.BaseData

end

end Part

/- Exact.Sampler -/
section Part

/-!
# Sending an index into the public list

A fixed reference address suffices to define Alice's sampler. Locality
gives the same density at all other addresses. Fixing Bob's publication
determines the mask once the control is known and leaves both blocks
of fair sampling bits unchanged.
-/

noncomputable section

namespace CDS.BaseData
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  (d : BaseData f K Z M b u D k)

abbrev Coins (u D k : ℕ) := Tickets (u + 20) × Tickets (baseWidth u D k + 20)

/-- The list and the two deterministic samplers. -/
structure Plan where
  L : Label u D k → Z
  good : d.GoodList L
  control : Tickets (u + 20) → K
  control_close : Samples control d.p (1 / 100000)
  encode : X → Bit → K → M → Tickets (baseWidth u D k + 20) → Label u D k
  encode_close : ∀ x s i r y, Tests (encode x s i r)
    (fun j => d.trunc s (f x y) i (L j + d.shift x y (d.publish i y r))) (2 / 100000)

theorem plan_exists : Nonempty d.Plan := by
  obtain ⟨L, hL⟩ := d.good_list
  obtain ⟨control, hc⟩ := fair_sample d.cardK d.p d.p_nonneg d.p_sum
  let y₀ : Input n := fun _ => false
  have hex (x : X) (s : Bit) (i : K) (r : M) := fair_density
    (fun j => d.trunc s (f x y₀) i (L j + d.shift x y₀ (d.publish i y₀ r)))
    (fun _ => (d.trunc_range _ _ _ _).1)
    (hL.normalized s (f x y₀) i (d.shift x y₀ (d.publish i y₀ r)))
  choose encode he using hex
  refine ⟨⟨L, hL, control, hc, encode, ?_⟩⟩
  intro x s i r y
  simp_rw [d.trunc_locality x s i r _ y y₀]
  exact he x s i r

namespace Plan
variable {d} (P : d.Plan)

def protocol : Protocol X (Input n) (Coins u D k × M) (Label u D k) M where
  alice x s t := P.encode x s (P.control t.1.1) t.2 t.1.2
  bob y t := d.publish (P.control t.1.1) y t.2
  decode x y j m := d.h (P.L j + d.shift x y m)

/-- The two blocks of sampling bits remain uniform on every fiber. -/
def fiber (y : Input n) (m : M) : Coins u D k ≃ P.protocol.Fiber y m where
  toFun t := ⟨(t, (d.publish (P.control t.1) y).symm m), Equiv.apply_symm_apply _ _⟩
  invFun t := t.val.1
  left_inv := fun _ => rfl
  right_inv t := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (Equiv.symm_apply_eq _).mpr t.property.symm

def selected (x : X) (s : Bit) (y : Input n) (m : M) (i : K) :=
  P.encode x s i ((d.publish i y).symm m)

/-- The shift used to decode at `y'` after conditioning at `y`.
It can depend on the control. -/
def offset (d : BaseData f K Z M b u D k) (x : X) (y : Input n) (m : M)
    (y' : Input n) (i : K) : Z :=
  d.shift x y' (d.publish i y' ((d.publish i y).symm m))

theorem test (x : X) (s : Bit) (y : Input n) (m : M) (y' : Input n)
    (g : K → Label u D k → ℝ) (hg : ∀ i, UnitTest (g i)) :
    |(𝔼 t : Coins u D k, g (P.control t.1) (P.selected x s y m (P.control t.1) t.2)) -
      ∑ i, d.p i * (𝔼 j, d.trunc s (f x y') i (P.L j + offset d x y m y' i) * g i j)| ≤
        3 / 100000 := by
  refine (mixture d.p_nonneg d.p_sum P.control_close
    (v := P.selected x s y m)
    (fun i => P.encode_close x s i ((d.publish i y).symm m) y') g hg).trans ?_
  norm_num

end Plan
end CDS.BaseData

end

end Part

/- Exact.Accuracy -/
section Part

/-!
# Error bounds for the index into the public list

On a true address we apply the empirical test at a shift that can vary
with the control. On a false address, conditioning fixes the shift. We
then bound the expectation of any test on Alice's index by the empirical
mean of the absolute difference of the two mixed densities.
-/

namespace CDS.BaseData.Plan
open scoped BigOperators Classical
open Finset Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
  {d : BaseData f K Z M b u D k} (P : d.Plan)

private theorem list_correct (s : Bit) (v : K → Z) :
    (∑ i, d.p i * (𝔼 j, d.trunc s true i (P.L j + v i) * d.loss s (P.L j + v i))) ≤
      111 / 100000 := by
  calc _ ≤ ∑ i, d.p i * ((𝔼 z, d.trunc s true i z * d.loss s z) + 1 / 100000) :=
          sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (P.good.correct s i (v i)) (d.p_nonneg i)
    _ ≤ 111 / 100000 := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, d.p_sum]
        linarith [d.trunc_correct s]

private theorem list_private (v : Z) (g : Label u D k → ℝ) (hg : UnitTest g) :
    (∑ i, d.p i * (𝔼 j, d.trunc 0 false i (P.L j + v) * g j)) -
      (∑ i, d.p i * (𝔼 j, d.trunc 1 false i (P.L j + v) * g j)) ≤ 121 / 100000 := by
  simp_rw [mul_expect]
  rw [← expect_sum_comm, ← expect_sum_comm, ← expect_sub_distrib]
  refine le_trans (expect_le_expect ?_) (P.good.private_bound v)
  intro j _
  rw [← sum_sub_distrib]
  calc _ = d.gap (P.L j + v) * g j := by
        unfold gap
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        ring
    _ ≤ |d.gap (P.L j + v)| * g j :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hg j).1
    _ ≤ |d.gap (P.L j + v)| := mul_le_of_le_one_right (abs_nonneg _) (hg j).2

/-- The referee decodes at `y'`, even though the fiber is taken at `y`. -/
theorem correct (x : X) (y : Input n) (m : M) (y' : Input n) (hxy : f x y' = true) (s : Bit) :
    mass (fun r : P.protocol.Fiber y m =>
      decide (P.protocol.decode x y' (P.protocol.alice x s r.val)
        (P.protocol.bob y' r.val) ≠ s)) true ≤ 1 / 100 := by
  let v := offset d x y m y'
  let g (i : K) (j : Label u D k) := d.loss s (P.L j + v i)
  have hg (i : K) : UnitTest (g i) := fun j => d.loss_unit s _
  have ht := (abs_le.mp (P.test x s y m y' g hg)).2
  rw [hxy] at ht
  rw [← mass_reindex (P.fiber y m), mass_decide]
  calc _ = 𝔼 t : Coins u D k, g (P.control t.1) (P.selected x s y m (P.control t.1) t.2) := by
        apply expect_congr rfl
        intro t _
        let a := d.h (P.L (P.selected x s y m (P.control t.1) t.2) + v (P.control t.1))
        change (if a ≠ s then (1 : ℝ) else 0) = (if a = s then 0 else 1)
        by_cases ha : a = s <;> simp [ha]
    _ ≤ 1 / 100 := by
        have h := P.list_correct s v
        unfold g v at ht
        unfold v at h
        linarith only [ht, h]

/-- At the address defining the fiber all controls give the same shift. -/
theorem private_cell (x : X) (y : Input n) (m : M) (hxy : f x y = false) :
    distance (fun r : P.protocol.Fiber y m => P.protocol.alice x 0 r.val)
      (fun r : P.protocol.Fiber y m => P.protocol.alice x 1 r.val) ≤ 1 / 100 := by
  rw [← distance_reindex (P.fiber y m)]
  apply distance_of_tests
  intro g hg
  have ht (s : Bit) := P.test x s y m y (fun _ => g) (fun _ => hg)
  simp only [offset, Equiv.apply_symm_apply, hxy] at ht
  change (𝔼 t : Coins u D k, g (P.selected x 0 y m (P.control t.1) t.2)) -
    (𝔼 t : Coins u D k, g (P.selected x 1 y m (P.control t.1) t.2)) ≤ _
  linarith only [(abs_le.mp (ht 0)).2, (abs_le.mp (ht 1)).1, P.list_private (d.shift x y m) g hg]

theorem errors : P.protocol.ConditionalErrors f (1 / 100) :=
  ⟨P.correct, P.private_cell⟩

end CDS.BaseData.Plan

end Part

/- Exact.Base -/
section Part

/-!
# Bounded-error disclosure from the finite data

Alice sends an index into a fixed list. Bob sends a permuted mask.
The random tape consists of the mask, a block for sampling a control
and a block for sampling the index.
-/

namespace CDS.BaseData
open Compiler

variable {n b u D k : ℕ} {X K Z M : Type} {f : X → Input n → Bool}
  [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]

theorem Plan.bits {d : BaseData f K Z M b u D k} (P : d.Plan) :
    P.protocol.Bits (b + u + baseWidth u D k + 40) (baseWidth u D k) b := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    simp only [Coins, Fintype.card_prod, card_tickets, d.cardM]
    ring
  · rw [Nat.card_eq_fintype_card]
    exact (card_tickets _).le
  · rw [Nat.card_eq_fintype_card]
    exact d.cardM.le

/-- The construction has both conditional errors at most `1 / 100`.
Alice uses `2 k + ⌊log₂(u + D + 11)⌋ + 40` bits. -/
theorem build (d : BaseData f K Z M b u D k) :
    ∃ (R A B : Type) (_ : Fintype A) (_ : Fintype B)
      (p : Protocol X (Input n) R A B),
      p.ConditionalErrors f (1 / 100) ∧
        p.Bits (b + u + baseWidth u D k + 40) (baseWidth u D k) b := by
  obtain ⟨P⟩ := d.plan_exists
  exact ⟨_, _, _, inferInstance, inferInstance, P.protocol, P.errors, P.bits⟩

end CDS.BaseData

end Part

/- Bridge.Encode -/
section Part

/-!
# Encoding conditional protocols on bit strings

For a valid Bob label the tape bijection restricts to a bijection of
fibers. Alice's labels are postprocessed by an injection. Invalid labels
have empty fibers, for which both conditional errors are zero.
-/

noncomputable section
namespace Bridge
open CDS CDS.Compiler
open scoped Classical

variable {X R A B : Type} {n r a b : ℕ} (e : Encoding R A B r a b)
  (p : Protocol X (Input n) R A B)

def encodeFiber (y : Input n) (w : B) : (e.encode p).Fiber y (e.right w) ≃ p.Fiber y w :=
  e.tape.subtypeEquiv (fun _ => e.right.injective.eq_iff)

theorem emptyFiber (y : Input n) {w : Input b} (hw : ¬∃ v, e.right v = w) :
    IsEmpty ((e.encode p).Fiber y w) :=
  ⟨fun u => hw ⟨p.bob y (e.tape u.val),u.property⟩⟩

private theorem reindex {R T O : Type} (a : T ≃ R) (g : R → O) (v : O) :
    mass (fun u => g (a u)) v = mass g v := by
  unfold mass
  rw [Nat.card_congr a, Nat.card_congr (a.subtypeEquiv (p := fun u => g (a u) = v)
    (q := fun w => g w = v) (fun _ => Iff.rfl))]

variable {p} {f : X → Input n → Bool}

theorem encoding_conditional [Fintype A] {ε : ℝ} (he : 0 ≤ ε)
    (h : p.ConditionalErrors f ε) : (e.encode p).ConditionalErrors f ε := by
  constructor
  · intro x y w y' hxy s
    by_cases hw : ∃ v, e.right v = w
    · obtain ⟨v,rfl⟩ := hw
      simp only [Encoding.decode]
      exact (reindex (encodeFiber e p y v) (fun u =>
        decide (p.decode x y' (p.alice x s u.val) (p.bob y' u.val) ≠ s)) true).trans_le
        (h.1 x y v y' hxy s)
    · have := emptyFiber e p y hw
      simpa [mass, Nat.card] using he
  intro x y w hxy
  by_cases hw : ∃ v, e.right v = w
  · obtain ⟨v,rfl⟩ := hw
    let a := encodeFiber e p y v
    let g (s : ZMod 2) (u : p.Fiber y v) := p.alice x s u.val
    refine le_trans (distance_map e.left (fun u => g 0 (a u)) (fun u => g 1 (a u))) ?_
    simp only [distance, reindex]
    exact h.2 x y v hxy
  · have := emptyFiber e p y hw
    simpa [distance, mass, Nat.card] using he

theorem bit_protocol {K Z M : Type} [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
    {u D k : ℕ} (data : BaseData f K Z M b u D k) :
    ∃ p : BitProtocol X n (b + u + baseWidth u D k + 40) (baseWidth u D k) b,
      p.ConditionalErrors f (1 / 100) := by
  obtain ⟨R,A,B,hA,hB,q,hq,hw⟩ := data.build
  obtain ⟨e⟩ := hw.encoding
  exact ⟨e.encode q, encoding_conditional e (by norm_num) hq⟩

end Bridge

end

end Part

/- Retrieval.Atoms -/
section Part

/-! # Products using each row at most once

Each row holds a vector over a field of characteristic two. Its elementary observations are
Frobenius powers of individual entries. They are additive and squaring one of them gives
another elementary observation. We keep track of the permitted observations at each row to
control overlapping products.
-/

namespace Retrieval

open Finset

theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

abbrev Grid (J I K : Type) := J → I → K
abbrev Atom (I : Type) (l : ℕ) := I × Fin l

variable {J I K : Type} {l : ℕ} [Field K]

def readAtom (a : Atom I l) (x : I → K) : K := x a.1 ^ (2 ^ a.2.val)

theorem readAtom_add [CharP K 2] (a : Atom I l) (x y : I → K) :
    readAtom a (x + y) = readAtom a x + readAtom a y :=
  add_pow_expChar_pow _ _ 2 _

@[simp] theorem readAtom_zero (a : Atom I l) : readAtom a (0 : I → K) = 0 :=
  zero_pow (by positivity)

def half (h : Fin l) : Fin l :=
  if hp : h.val = 0 then ⟨l - 1, by have := h.isLt; omega⟩ else ⟨h.val - 1, by omega⟩

def twice (h : Fin l) : Fin l :=
  if hp : h.val + 1 < l then ⟨h.val + 1, hp⟩ else ⟨0, by have := h.isLt; omega⟩

@[simp] theorem twice_half (h : Fin l) : twice (half h) = h := by
  apply Fin.ext
  by_cases hh : h.val = 0
  · have hs : ¬ l - 1 + 1 < l := by omega
    simp [half, twice, hh, hs]
  · have hs : h.val - 1 + 1 < l := by omega
    simp only [twice, half, dif_neg hh, dif_pos hs]
    omega

def rootAtom (a : Atom I l) : Atom I l := (a.1, half a.2)

theorem readAtom_sq (cycle : ∀ x : K, x ^ (2 ^ l) = x) (a : Atom I l) (x : I → K) :
    readAtom a x * readAtom a x = readAtom (a.1, twice a.2) x := by
  unfold readAtom
  rw [← sq, ← pow_mul, ← pow_succ]
  by_cases h : a.2.val + 1 < l
  · simp [twice, h]
  · have h' : a.2.val + 1 = l := by omega
    rw [h', cycle]
    simp [twice, h]

theorem readAtom_root_sq (cycle : ∀ x : K, x ^ (2 ^ l) = x) (a : Atom I l) (x : I → K) :
    readAtom (rootAtom a) x * readAtom (rootAtom a) x = readAtom a x := by
  rw [readAtom_sq cycle]
  simp [rootAtom]

def rowMon (U : Finset J) (a : J → Atom I l) (X : Grid J I K) : K :=
  ∏ j ∈ U, readAtom (a j) (X j)

/-- An allowed polynomial is a linear combination of products of permitted observations,
using each row at most once. -/
def Rows (K : Type) [Field K] (S : Finset J) (allow : J → Atom I l → Prop) :
    Submodule K (Grid J I K → K) :=
  Submodule.span K {f | ∃ U ⊆ S, ∃ a : J → Atom I l,
    (∀ j ∈ U, allow j (a j)) ∧ f = rowMon U a}

abbrev Free (K I : Type) [Field K] (l : ℕ) (S : Finset J) :=
  Rows K S (fun _ (_ : Atom I l) => True)

def pins [DecidableEq J] (D : Finset J) (a : J → Atom I l) (j : J) (b : Atom I l) :
    Prop := j ∈ D → b = a j

theorem rowMon_mem {S U : Finset J} {allow : J → Atom I l → Prop} (hu : U ⊆ S)
    (a : J → Atom I l) (ha : ∀ j ∈ U, allow j (a j)) :
    rowMon U a ∈ Rows K S allow :=
  Submodule.subset_span ⟨U, hu, a, ha, rfl⟩

theorem Rows.weaken {S T : Finset J} {p q : J → Atom I l → Prop}
    (hst : S ⊆ T) (hp : ∀ j ∈ S, ∀ b, p j b → q j b) :
    Rows K S p ≤ Rows K T q := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨U, hu, a, ha, rfl⟩
  exact rowMon_mem (hu.trans hst) a fun j hj => hp j (hu hj) _ (ha j hj)

theorem Free.mono {S T : Finset J} (hst : S ⊆ T) :
    Free K I l S ≤ Free K I l T :=
  Rows.weaken hst fun _ _ _ _ => trivial

theorem Rows.const [Nonempty I] [NeZero l] {S : Finset J} {allow : J → Atom I l → Prop}
    (c : K) : (fun _ => c) ∈ Rows K S allow := by
  let a : J → Atom I l := fun _ => (Classical.arbitrary I, 0)
  have h := (Rows K S allow).smul_mem c (rowMon_mem (empty_subset S) a (by simp))
  simpa [rowMon, Pi.smul_def] using h

theorem Rows.atom {S : Finset J} {allow : J → Atom I l → Prop}
    {j : J} (hj : j ∈ S) (b : Atom I l) (hb : allow j b) :
    (fun X => readAtom b (X j)) ∈ Rows K S allow := by
  have h : (fun X : Grid J I K => readAtom b (X j)) = rowMon {j} (fun _ => b) := by
    funext X
    simp [rowMon]
  rw [h]
  exact rowMon_mem (singleton_subset_iff.mpr hj) _ (by simpa using hb)

theorem Free.entry [NeZero l] {S : Finset J} {j : J} (hj : j ∈ S) (i : I) :
    (fun X => X j i) ∈ Free K I l S := by
  simpa [readAtom] using (Rows.atom (K := K) (allow := fun _ _ => True) hj
    (i, (0 : Fin l)) trivial)

variable [DecidableEq J]

/-- At each row common to two monomials the factors must coincide. Their product is
a single Frobenius power again. -/
theorem rowMon_mul {U V : Finset J} (a b : J → Atom I l)
    (h : ∀ j ∈ U, j ∈ V → (∀ x : K, x ^ (2 ^ l) = x) ∧ a j = b j) :
    (rowMon U a * rowMon V b : Grid J I K → K) =
      rowMon (U ∪ V) (fun j => if j ∈ U then
        if j ∈ V then ((a j).1, twice (a j).2) else a j else b j) := by
  funext X
  have extprod (s t : Finset J) (hs : s ⊆ t) (f : J → K) :
      ∏ j ∈ s, f j = ∏ j ∈ t, if j ∈ s then f j else 1 := by
    rw [← prod_filter]
    congr 1
    ext j
    simp only [mem_filter]
    exact ⟨fun hj => ⟨hs hj, hj⟩, And.right⟩
  rw [Pi.mul_apply, rowMon, rowMon, rowMon,
    extprod U (U ∪ V) subset_union_left, extprod V (U ∪ V) subset_union_right,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  by_cases hu : j ∈ U
  · by_cases hv : j ∈ V
    · obtain ⟨cycle, he⟩ := h j hu hv
      simp [hu, hv, ← he, readAtom_sq cycle]
    · simp [hu, hv]
  · have hv := (mem_union.mp hj).resolve_left hu
    simp [hu, hv]

theorem Rows.mul {S T : Finset J} {p q r : J → Atom I l → Prop}
    {P Q : Grid J I K → K} (hP : P ∈ Rows K S p) (hQ : Q ∈ Rows K T q)
    (hp : ∀ j ∈ S, ∀ b, p j b → r j b)
    (hq : ∀ j ∈ T, ∀ b, q j b → r j b)
    (hc : ∀ j ∈ S, j ∈ T → ∀ a b, p j a → q j b →
      (∀ x : K, x ^ (2 ^ l) = x) ∧ a = b ∧ r j (a.1, twice a.2)) :
    P * Q ∈ Rows K (S ∪ T) r := by
  induction hP, hQ using Submodule.span_induction₂ with
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ =>
      rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ =>
      rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left c _ _ _ _ h =>
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | smul_right c _ _ _ _ h =>
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | mem_mem P Q hP hQ =>
      obtain ⟨U, hu, a, ha, rfl⟩ := hP
      obtain ⟨V, hv, b, hb, rfl⟩ := hQ
      have cc := fun j hj hj' => hc j (hu (x := j) hj) (hv hj') _ _ (ha j hj) (hb j hj')
      rw [rowMon_mul _ _ (fun j hj hj' => ⟨(cc j hj hj').1, (cc j hj hj').2.1⟩)]
      refine rowMon_mem (union_subset_union hu hv) _ fun j hj => ?_
      by_cases hju : j ∈ U
      · by_cases hjv : j ∈ V
        · simpa [hju, hjv] using (cc j hju hjv).2.2
        · simpa [hju, hjv] using hp j (hu hju) _ (ha j hju)
      · have hjv := (mem_union.mp hj).resolve_left hju
        simpa [hju] using hq j (hv hjv) _ (hb j hjv)

theorem Rows.disjoint_mul {S T : Finset J} {r : J → Atom I l → Prop}
    {P Q : Grid J I K → K} (hP : P ∈ Rows K S r) (hQ : Q ∈ Rows K T r)
    (h : Disjoint S T) : P * Q ∈ Rows K (S ∪ T) r :=
  Rows.mul hP hQ (fun _ _ _ hb => hb) (fun _ _ _ hb => hb)
    fun _ hj hj' => (disjoint_left.mp h hj hj').elim

end Retrieval

end Part

/- Retrieval.Difference -/
section Part

/-! # Finite differences on sets of rows

Alternating signs disappear in characteristic two. The difference on a set of rows of a
product using each row at most once factors into the designated error entries and a function
of the clean word.
-/

namespace Retrieval

open Finset

variable {J I K : Type} {l : ℕ} [Field K] [DecidableEq J]

def keep (E : Grid J I K) (U : Finset J) : Grid J I K :=
  fun j => if j ∈ U then E j else 0

def diff (P : Grid J I K → K) (D : Finset J) (X E : Grid J I K) : K :=
  ∑ U ∈ D.powerset, P (X + keep E U)

@[simp] theorem keep_empty (E : Grid J I K) : keep E ∅ = 0 := by
  ext j
  simp [keep]

@[simp] theorem diff_empty (P : Grid J I K → K) (X E : Grid J I K) :
    diff P ∅ X E = P X := by
  simp [diff]

theorem diff_add (P Q : Grid J I K → K) (D : Finset J) (X E : Grid J I K) :
    diff (P + Q) D X E = diff P D X E + diff Q D X E := by
  simp [diff, sum_add_distrib]

theorem diff_smul (c : K) (P : Grid J I K → K) (D : Finset J) (X E : Grid J I K) :
    diff (c • P) D X E = c * diff P D X E := by
  simp [diff, mul_sum]

omit [DecidableEq J] in
theorem Rows.depends {S : Finset J} {p : J → Atom I l → Prop}
    {P : Grid J I K → K} (hP : P ∈ Rows K S p)
    {X Y : Grid J I K} (h : ∀ j ∈ S, X j = Y j) : P X = P Y := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨U, hu, a, _, rfl⟩ := hf
      exact prod_congr rfl fun j hj => by rw [h j (hu hj)]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

theorem rowMon_mul_prod [CharP K 2] (U : Finset J) (a : J → Atom I l) (X E : Grid J I K) :
    rowMon U a (E + X) =
      ∑ D ∈ U.powerset, rowMon D a E * rowMon (U \ D) a X := by
  simp only [rowMon, Pi.add_apply, readAtom_add, prod_add]

variable [CharP K 2]

theorem sum_powerset_twice (g : Finset J → K) (D : Finset J) :
    ∑ S ∈ D.powerset, ∑ T ∈ S.powerset, g T = g D := by
  induction D using Finset.induction_on generalizing g with
  | empty => simp
  | insert j D hj ih =>
    have h : ∀ S ∈ D.powerset,
        ∑ T ∈ (insert j S).powerset, g T =
        ∑ T ∈ S.powerset, g T + ∑ T ∈ S.powerset, g (insert j T) :=
      fun S hs => sum_powerset_insert (fun h => hj (mem_powerset.mp hs h)) g
    rw [sum_powerset_insert hj, sum_congr rfl h, sum_add_distrib, ih g,
      ih (fun T => g (insert j T)), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem diff_rowMon (U : Finset J) (a : J → Atom I l) (D : Finset J)
    (X E : Grid J I K) :
    diff (rowMon U a) D X E =
      if D ⊆ U then rowMon D a E * rowMon (U \ D) a X else 0 := by
  let g (L : Finset J) := if L ⊆ U then rowMon L a E * rowMon (U \ L) a X else 0
  have he (S : Finset J) :
      rowMon U a (X + keep E S) = ∑ L ∈ S.powerset, g L := by
    rw [add_comm, rowMon_mul_prod]
    let q (L : Finset J) := rowMon L a (keep E S) * rowMon (U \ L) a X
    have hg : ∑ L ∈ (S ∩ U).powerset, g L = ∑ L ∈ S.powerset, g L := by
      refine sum_subset (powerset_mono.mpr inter_subset_left) fun L hL h' => ?_
      have hn : ¬ L ⊆ U := fun h =>
        h' (mem_powerset.mpr (subset_inter (mem_powerset.mp hL) h))
      simp [g, hn]
    have hq : ∑ L ∈ (S ∩ U).powerset, q L = ∑ L ∈ U.powerset, q L := by
      refine sum_subset (powerset_mono.mpr inter_subset_right) fun L hL h' => ?_
      have hn : ¬ L ⊆ S := fun h =>
        h' (mem_powerset.mpr (subset_inter h (mem_powerset.mp hL)))
      obtain ⟨i, hi, hi'⟩ := not_subset.mp hn
      unfold q rowMon
      rw [prod_eq_zero hi (by simp [keep, hi']), zero_mul]
    refine hq.symm.trans (Eq.trans ?_ hg)
    refine sum_congr rfl fun L hL => ?_
    have hs := mem_powerset.mp hL
    unfold q g
    rw [if_pos (hs.trans inter_subset_right)]
    congr 1
    exact prod_congr rfl fun i hi => by simp [keep, (hs.trans inter_subset_left) hi]
  exact (sum_congr rfl (fun S _ => he S)).trans (sum_powerset_twice g D)

theorem sum_powerset_const_zero {D : Finset J} (hD : D.Nonempty) (x : K) :
    ∑ _ ∈ D.powerset, x = 0 := by
  obtain ⟨j, hj⟩ := hD
  rw [← insert_erase hj, sum_powerset_insert (notMem_erase j D), CharTwo.add_self_eq_zero]

theorem diff_of_agreement (P : Grid J I K → K) (X E : Grid J I K)
    {D : Finset J} (hD : D.Nonempty) (c : K)
    (h : ∀ L ⊂ D, P (X + keep E L) = c) :
    diff P D X E = P (X + keep E D) + c := by
  let f (L : Finset J) := P (X + keep E L)
  have he : ∑ L ∈ D.powerset, f L + ∑ _ ∈ D.powerset, c =
      P (X + keep E D) + c := by
    rw [← sum_add_distrib, sum_eq_single_of_mem D (mem_powerset.mpr (Subset.refl D))]
    · intro L hL hne
      unfold f
      rw [h L (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hL, hne⟩),
        CharTwo.add_self_eq_zero]
  rw [sum_powerset_const_zero hD, add_zero] at he
  exact he

end Retrieval

end Part

/- Retrieval.Agreement -/
section Part

/-! # Clean recovery and error detection

A linear combination of row products can recover a function of the hidden coefficients in
the presence of errors. The two ingredients are recovery without errors and a detector for
a prescribed set of erroneous rows.
-/

namespace Retrieval

open Finset

variable {Γ J I K : Type} {l : ℕ} [Field K] [DecidableEq J]

/-- At most k of the available rows may have errors. -/
def Agrees (C : Γ → Grid J I K) (S : Finset J) (k : ℕ)
    (g : Γ → K) (P : Grid J I K → K) : Prop :=
  ∀ γ E L, L ⊆ S → L.card ≤ k → P (C γ + keep E L) = g γ

/-- All functions with a single interpolant that works at every error pattern of size at
most k. -/
def Recover (l : ℕ) (C : Γ → Grid J I K) (S : Finset J) (k : ℕ) :
    Submodule K (Γ → K) where
  carrier := {g | ∃ P ∈ Free K I l S, Agrees C S k g P}
  zero_mem' := ⟨0, Submodule.zero_mem _, by intro _ _ _ _ _; rfl⟩
  add_mem' := by
    rintro g h ⟨P, hp, hp'⟩ ⟨Q, hq, hq'⟩
    exact ⟨P + Q, Submodule.add_mem _ hp hq, fun γ E L hL hk => by
      simp only [Pi.add_apply, hp' γ E L hL hk, hq' γ E L hL hk]⟩
  smul_mem' := by
    rintro c g ⟨P, hp, hp'⟩
    exact ⟨c • P, Submodule.smul_mem _ c hp, fun γ E L hL hk => by
      simp only [Pi.smul_apply, hp' γ E L hL hk]⟩

/-- Every function of the hidden data can be read from d clean rows. -/
def Clean (l : ℕ) (C : Γ → Grid J I K) (d : ℕ) : Prop :=
  ∀ (T : Finset J), d ≤ T.card → ∀ g : Γ → K,
    ∃ P ∈ Free K I l T, ∀ γ, P (C γ) = g γ

/-- A detector for D uses rows in U. It reads a prescribed product of errors on D,
requires at least that many errors on U to be nonzero, and respects the atom restriction
on D when expanded in the observed entries. -/
structure Detector (C : Γ → Grid J I K) (D U : Finset J) (a : J → Atom I l)
    (P : Grid J I K → K) : Prop where
  sub : D ⊆ U
  mem : P ∈ Rows K U (pins D a)
  exactOn : ∀ γ E, P (C γ + keep E D) = rowMon D a E
  weight : ∀ γ E L, P (C γ + keep E L) ≠ 0 → D.card ≤ (L ∩ U).card

/-- The extra cost of a detector beyond two positions per prescribed error is at most b. -/
def Detects (l : ℕ) (C : Γ → Grid J I K) (b : ℕ) : Prop :=
  ∀ (S D : Finset J), D ⊆ S → 2 * D.card + b ≤ S.card → ∀ a : J → Atom I l,
    ∃ U ⊆ S, U.card ≤ 2 * D.card + b ∧ ∃ P, Detector C D U a P

namespace Detector

theorem empty (C : Γ → Grid J I K) (a : J → Atom I l) :
    Detector C ∅ ∅ a (rowMon ∅ a) := by
  refine ⟨Subset.refl _, rowMon_mem (Subset.refl _) a ?_, ?_, ?_⟩
  · simp
  · simp [rowMon]
  · simp

theorem restrict {C : Γ → Grid J I K} {D U : Finset J} {a : J → Atom I l}
    {P : Grid J I K → K} (hP : Detector C D U a P)
    (γ : Γ) (E : Grid J I K) {L : Finset J} (h : L ∩ U = D) :
    P (C γ + keep E L) = rowMon D a E := by
  rw [← hP.exactOn γ E]
  refine Rows.depends hP.mem fun j hj => ?_
  have he : j ∈ L ↔ j ∈ D := by rw [← h]; simp [hj]
  simp [keep, he]

theorem union {C : Γ → Grid J I K} {D D' U U' : Finset J} {a : J → Atom I l}
    {P Q : Grid J I K → K} (hP : Detector C D U a P) (hQ : Detector C D' U' a Q)
    (h : Disjoint U U') : Detector C (D ∪ D') (U ∪ U') a (P * Q) := by
  have hd := h.mono hP.sub hQ.sub
  refine ⟨union_subset_union hP.sub hQ.sub, ?_, ?_, ?_⟩
  · refine Rows.disjoint_mul ?_ ?_ h
    · refine Rows.weaken (Subset.refl _) ?_ hP.mem
      intro j hj b hb ht
      exact hb ((mem_union.mp ht).resolve_right (fun hj' =>
        disjoint_left.mp h hj (hQ.sub hj')))
    · refine Rows.weaken (Subset.refl _) ?_ hQ.mem
      intro j hj b hb ht
      exact hb ((mem_union.mp ht).resolve_left (fun hj' =>
        disjoint_left.mp h (hP.sub hj') hj))
  · intro γ E
    have hu : (D ∪ D') ∩ U = D := by
      ext j
      simp only [mem_inter, mem_union]
      exact ⟨fun h₀ => h₀.1.resolve_right (fun hj' =>
        disjoint_left.mp h h₀.2 (hQ.sub hj')), fun hj => ⟨Or.inl hj, hP.sub hj⟩⟩
    have hu' : (D ∪ D') ∩ U' = D' := by
      ext j
      simp only [mem_inter, mem_union]
      exact ⟨fun h₀ => h₀.1.resolve_left (fun hj' =>
        disjoint_left.mp h (hP.sub hj') h₀.2), fun hj => ⟨Or.inr hj, hQ.sub hj⟩⟩
    rw [Pi.mul_apply, hP.restrict γ E hu, hQ.restrict γ E hu', rowMon, rowMon, rowMon,
      prod_union hd]
  · intro γ E L hn
    simp only [Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at hn
    rw [card_union_of_disjoint hd, inter_union_distrib_left,
      card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)]
    exact Nat.add_le_add (hP.weight γ E L hn.1) (hQ.weight γ E L hn.2)

end Detector

end Retrieval

end Part

/- Retrieval.Clean -/
section Part

/-! # Clean interpolation

Assume a binary coordinate description of the hidden data. If each coordinate can be read
as a sum over any sufficiently large set of clean rows, we can read products by removing
one chosen row in each term. Products of affine factors include all point indicators.
-/

namespace Retrieval

open Finset

variable {Γ B J I K : Type} {l T : ℕ} [Field K] [DecidableEq J]
  {C : Γ → Grid J I K} {β : Γ → B → K}

def Readable (l T : ℕ) (C : Γ → Grid J I K) (β : Γ → B → K) : Prop :=
  ∀ (b : B) (S : Finset J), T < S.card →
    ∃ V : J → Grid J I K → K, (∀ j ∈ S, V j ∈ Free K I l {j}) ∧
      ∀ γ, β γ b = ∑ j ∈ S, V j (C γ)

theorem clean_product [Nonempty I] [NeZero l] (r : Readable l T C β)
    (c : B → K) (D : Finset B) (S : Finset J) (hs : D.card + T ≤ S.card) :
    ∃ P ∈ Free K I l S, ∀ γ, P (C γ) = ∏ b ∈ D, (c b + β γ b) := by
  classical
  induction D using Finset.induction_on generalizing S with
  | empty => exact ⟨_, Rows.const 1, by simp⟩
  | insert b D hb ih =>
    rw [card_insert_of_notMem hb] at hs
    obtain ⟨V, hv, he⟩ := r b S (by omega)
    obtain ⟨P, hp, hp'⟩ := ih S (by omega)
    choose Q hq hq' using fun j : J =>
      ih (S.erase j) (by rw [card_erase_eq_ite]; split <;> omega)
    refine ⟨c b • P + ∑ j ∈ S, V j * Q j, ?_, ?_⟩
    · refine Submodule.add_mem _ (Submodule.smul_mem _ _ hp)
        (Submodule.sum_mem _ fun j hj => ?_)
      exact Free.mono (union_subset (singleton_subset_iff.mpr hj) (erase_subset _ _))
        (Rows.disjoint_mul (hv j hj) (hq j) (by simp))
    · intro γ
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, prod_insert hb, he, add_mul,
        sum_mul, hp']
      simp only [Pi.mul_apply, hq']

variable [CharP K 2]

theorem clean_from_bits [Nonempty I] [NeZero l] [Fintype Γ] [Fintype B]
    (hinj : Function.Injective β) (hbit : ∀ γ b, β γ b = 0 ∨ β γ b = 1)
    (h : Readable l T C β) :
    Clean l C (Fintype.card B + T) := by
  classical
  intro S hs G
  choose P hp he using fun γ =>
    clean_product h (fun b => 1 + β γ b) univ S (by simpa using hs)
  refine ⟨∑ γ, G γ • P γ, Submodule.sum_mem _ (fun γ _ => Submodule.smul_mem _ _ (hp γ)),
    fun γ => ?_⟩
  rw [Finset.sum_apply, sum_eq_single_of_mem γ (mem_univ _)]
  · simp [he, add_assoc, CharTwo.add_self_eq_zero]
  · intro δ _ hd
    have hn : ∃ b, β δ b ≠ β γ b := by
      by_contra! h
      exact hd (hinj (funext h))
    obtain ⟨b, hb⟩ := hn
    have hz : 1 + β δ b + β γ b = 0 := by
      rcases hbit δ b with h | h <;> rcases hbit γ b with h' | h' <;>
        simp_all only [add_zero, CharTwo.add_self_eq_zero, ne_eq, not_true_eq_false]
    rw [Pi.smul_apply, he, prod_eq_zero (mem_univ b) hz, smul_zero]

end Retrieval

end Part

/- Retrieval.Correct -/
section Part

/-! # Correction by increasing the error support

To correct one further support D, split each desired error factor into two equal factors
using a square root in the Frobenius cycle. A detector supplies the first factor at each
position. If it is nonzero, the reserve rows are clean. The reserve then supplies clean
values to subtract from the observations at D. The two factors can use the same row
because their product there is a square.
-/

namespace Retrieval

open Finset

variable {Γ J I K : Type} {l d b : ℕ} [Field K] [CharP K 2] [DecidableEq J]
  {C : Γ → Grid J I K} {S D : Finset J}

omit [CharP K 2] [DecidableEq J] in
theorem square_rowMon (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (a : J → Atom I l) (E : Grid J I K) :
    rowMon D (rootAtom ∘ a) E * rowMon D (rootAtom ∘ a) E = rowMon D a E := by
  simp only [rowMon, ← prod_mul_distrib, Function.comp_apply, readAtom_root_sq cycle]

/-- Recover a clean coefficient times one prescribed product of errors. The result vanishes
on every competing support of the same or smaller size. -/
theorem correct_product (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (clean : Clean l C d) (det : Detects l C b) (hD : D ⊆ S)
    (hS : 2 * D.card + b + d ≤ S.card) (a : J → Atom I l) (G : Γ → K) :
    ∃ Q ∈ Free K I l S, ∀ γ E L, L.card ≤ D.card →
      Q (C γ + keep E L) = if L = D then rowMon D a E * G γ else 0 := by
  let r := rootAtom ∘ a
  obtain ⟨U, hu, hcard, P, hp⟩ := det S D hD (by omega) r
  let T := S \ U
  have ht : d ≤ T.card := by
    unfold T
    rw [card_sdiff_of_subset hu]; omega
  choose H hH hval using fun A : Finset J =>
    clean T ht (fun γ => rowMon (D \ A) r (C γ) * G γ)
  let W : Grid J I K → K := ∑ A ∈ D.powerset, rowMon A r * H A
  have hw : W ∈ Rows K (D ∪ T) (pins D r) := by
    refine Submodule.sum_mem _ fun A ha => ?_
    have h1 : rowMon A r ∈ Rows K D (pins D r) :=
      rowMon_mem (mem_powerset.mp ha) _ fun _ _ _ => rfl
    have h2 : H A ∈ Rows K T (pins D r) := by
      refine Rows.weaken (Subset.refl _) ?_ (hH A)
      intro j hj _ _ hj'
      exact ((mem_sdiff.mp hj).2 (hp.sub hj')).elim
    have hdis : Disjoint D T := disjoint_left.mpr fun _ hj hj' =>
      (mem_sdiff.mp hj').2 (hp.sub hj)
    exact Rows.disjoint_mul h1 h2 hdis
  refine ⟨P * W, ?_, ?_⟩
  · have hm : P * W ∈ Free K I l (U ∪ (D ∪ T)) := by
      refine Rows.mul hp.mem hw (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_
      intro j hjU hjS i i' hi hi'
      by_cases hjD : j ∈ D
      · exact ⟨cycle, (hi hjD).trans (hi' hjD).symm, trivial⟩
      · exact False.elim ((mem_sdiff.mp ((mem_union.mp hjS).resolve_left hjD)).2 hjU)
    exact Free.mono (union_subset hu (union_subset hD sdiff_subset)) hm
  · intro γ E L hl
    have he : L = D → P (C γ + keep E L) = rowMon D r E := by
      rintro rfl
      exact hp.exactOn _ _
    rw [Pi.mul_apply]
    by_cases hn : P (C γ + keep E L) = 0
    · rw [hn, zero_mul]
      split
      · rename_i h
        have h0 := (he h).symm.trans hn
        rw [← square_rowMon cycle, show rowMon D (rootAtom ∘ a) E = 0 from h0,
          zero_mul, zero_mul]
      · rfl
    · have hL : L ⊆ U := by
        have hn' := hp.weight γ E L hn
        have heq : L ∩ U = L :=
          eq_of_subset_of_card_le inter_subset_left (hl.trans hn')
        exact (Finset.inter_eq_left.mp heq)
      have hr : ∀ A, H A (C γ + keep E L) = rowMon (D \ A) r (C γ) * G γ := by
        intro A
        rw [← hval A γ]
        exact Rows.depends (hH A) fun j hj => by
          have hj' : j ∉ L := fun h => (mem_sdiff.mp hj).2 (hL h)
          simp [keep, hj']
      have hW : W (C γ + keep E L) = rowMon D r (keep E L) * G γ := by
        unfold W
        rw [Finset.sum_apply]
        simp only [Pi.mul_apply, hr, ← mul_assoc, ← Finset.sum_mul, ← rowMon_mul_prod]
        have hcancel : (C γ + keep E L) + C γ = keep E L := by
          rw [add_comm (C γ), add_assoc]
          have hc : C γ + C γ = 0 := by ext; simp [CharTwo.add_self_eq_zero]
          rw [hc, add_zero]
        rw [hcancel]
      rw [hW]
      by_cases h : L = D
      · have hk : rowMon D r (keep E L) = rowMon D r E :=
          prod_congr rfl fun j hj => by simp [keep, h, hj]
        rw [if_pos h, he h, hk, ← mul_assoc]
        exact congrArg (· * G γ) (square_rowMon cycle a E)
      · have hnot : ¬ D ⊆ L := fun hh => h (eq_of_subset_of_card_le hh hl).symm
        obtain ⟨j, hj, hj'⟩ := not_subset.mp hnot
        have hz : rowMon D r (keep E L) = 0 :=
          prod_eq_zero hj (by simp [keep, hj'])
        rw [if_neg h, hz, zero_mul, mul_zero]

/-- Correct one support. All terms with a missing designated factor give zero difference. -/
theorem correct_difference (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (clean : Clean l C d) (det : Detects l C b) (hD : D ⊆ S)
    (hS : 2 * D.card + b + d ≤ S.card)
    {P : Grid J I K → K} (hP : P ∈ Free K I l S) :
    ∃ Q ∈ Free K I l S, ∀ γ E L, L.card ≤ D.card →
      Q (C γ + keep E L) = if L = D then diff P D (C γ) E else 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
      obtain ⟨U, _, a, _, rfl⟩ := hP
      by_cases h : D ⊆ U
      · simp only [diff_rowMon, if_pos h]
        exact correct_product cycle clean det hD hS a (fun γ => rowMon (U \ D) a (C γ))
      · exact ⟨0, Submodule.zero_mem _, by simp [diff_rowMon, h]⟩
  | zero =>
      exact ⟨0, Submodule.zero_mem _, by simp [diff]⟩
  | add P Q _ _ hp hq =>
      obtain ⟨P', hP', hp'⟩ := hp
      obtain ⟨Q', hQ', hq'⟩ := hq
      refine ⟨P' + Q', Submodule.add_mem _ hP' hQ', fun γ E L hl => ?_⟩
      rw [Pi.add_apply, hp' γ E L hl, hq' γ E L hl, diff_add]
      split <;> simp
  | smul c P _ hp =>
      obtain ⟨P', hP', hp'⟩ := hp
      refine ⟨c • P', Submodule.smul_mem _ c hP', fun γ E L hl => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, hp' γ E L hl, diff_smul]
      split <;> simp

/-- Add all corrections of the next support size. At most one contributes. -/
theorem robust (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (clean : Clean l C d) (det : Detects l C b)
    {k : ℕ} (hS : 2 * k + b + d ≤ S.card) (g : Γ → K) :
    g ∈ Recover l C S k := by
  induction k with
  | zero =>
      obtain ⟨P, hp, hp'⟩ := clean S (by omega) g
      refine ⟨P, hp, fun γ E L _ hl => ?_⟩
      have : L = ∅ := card_eq_zero.mp (by omega)
      simp [this, hp']
  | succ k ih =>
      obtain ⟨P, hp, hp'⟩ := ih (by omega)
      let F := S.powersetCard (k + 1)
      have spec : ∀ D ∈ F, ∃ Q ∈ Free K I l S, ∀ γ E L, L.card ≤ k + 1 →
          Q (C γ + keep E L) = if L = D then diff P D (C γ) E else 0 := by
        intro D hD
        obtain ⟨hd, hk⟩ := mem_powersetCard.mp hD
        simpa [hk] using correct_difference cycle clean det hd (by omega) hp
      choose! Q hQ he using spec
      refine ⟨P + ∑ D ∈ F, Q D, Submodule.add_mem _ hp (Submodule.sum_mem _ hQ), ?_⟩
      intro γ E L hL hl
      rw [Pi.add_apply, Finset.sum_apply, sum_congr rfl fun D hD => he D hD γ E L hl,
        sum_ite_eq]
      by_cases h : L ∈ F
      · have hk := (mem_powersetCard.mp h).2
        have hn : L.Nonempty := card_pos.mp (by omega)
        have hδ := diff_of_agreement P (C γ) E hn (g γ) fun D hD =>
          hp' γ E D ((Finset.ssubset_iff_subset_ne.mp hD).1.trans hL)
            (by have := card_lt_card hD; omega)
        rw [if_pos h, hδ, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · have hk : L.card ≤ k := by
          by_contra ht
          exact h (mem_powersetCard.mpr ⟨hL, by omega⟩)
        rw [if_neg h, add_zero, hp' γ E L hL hk]

end Retrieval

end Part

/- Retrieval.Determinant -/
section Part

/-! # A detector built from a determinant

Each observed position contributes a rank-one matrix. Thus a surviving determinant term
uses distinct positions. At the prescribed positions the matrices are diagonal, and clean
codewords contribute zero to the matrix.
-/

namespace Retrieval

open Finset Matrix

namespace CheckMatrix

variable {Γ J I K : Type} {l : ℕ} [Field K] [DecidableEq J]
  {D : Finset J} (U : Finset J) (a : J → Atom I l) (w : D → J → K) (u : J → D → K)

noncomputable def mat (X : Grid J I K) (d : D) : D → K :=
  ∑ j ∈ U, (w d j * readAtom (a d) (X j)) • u j

noncomputable def test (X : Grid J I K) : K :=
  Matrix.detRowAlternating (mat U a w u X)

noncomputable def coef (f : D → J) : K :=
  Matrix.detRowAlternating (u ∘ f) * ∏ d, w d (f d)

theorem expand (X : Grid J I K) :
    test U a w u X =
      ∑ f ∈ Fintype.piFinset (fun _ : D => U),
        coef w u f * ∏ d : D, readAtom (a d) (X (f d)) := by
  let A : (↥D → K) [⋀^↥D]→ₗ[K] K := Matrix.detRowAlternating
  let V (d : D) (j : J) : D → K := (w d j * readAtom (a d) (X j)) • u j
  change A.toMultilinearMap (fun d => ∑ j ∈ U, V d j) = _
  rw [A.toMultilinearMap.map_sum_finset V (fun _ => U)]
  refine sum_congr rfl fun f _ => ?_
  change A (fun d => (w d (f d) * readAtom (a d) (X (f d))) • (u ∘ f) d) =
    (A (u ∘ f) * ∏ d, w d (f d)) * ∏ d : D, readAtom (a d) (X (f d))
  rw [A.map_smul_univ, smul_eq_mul, prod_mul_distrib]
  ring

theorem inj {f : D → J} (hf : coef w u f ≠ 0) : Function.Injective f := by
  intro i j he
  by_contra hn
  have hz : Matrix.detRowAlternating (u ∘ f) = 0 :=
    Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [he]) hn
  exact (mul_ne_zero_iff.mp hf).1 hz

theorem member (hw : ∀ (d : D) (j : J), j ∈ D → d.val ≠ j → w d j = 0) :
    test U a w u ∈ Rows K U (pins D a) := by
  have ht : test U a w u =
      ∑ f ∈ Fintype.piFinset (fun _ : D => U), coef w u f •
        (fun X : Grid J I K => ∏ d : D, readAtom (a d) (X (f d))) := by
    funext X
    rw [expand, Finset.sum_apply]
    rfl
  rw [ht]
  refine Submodule.sum_mem _ fun f hf => ?_
  by_cases hn : coef w u f = 0
  · rw [hn, zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have hi := inj w u hn
  let b := Function.extend f (fun d : D => a d) a
  have hb (d : D) : b (f d) = a d := hi.extend_apply _ _ d
  have he : (fun X : Grid J I K => ∏ d : D, readAtom (a d) (X (f d))) =
      rowMon (univ.image f) b := by
    funext X
    rw [rowMon, prod_image hi.injOn]
    simp [hb]
  rw [he]
  refine rowMon_mem (image_subset_iff.mpr (fun d _ => Fintype.mem_piFinset.mp hf d)) b ?_
  intro j hj hjD
  obtain ⟨d, _, rfl⟩ := mem_image.mp hj
  rw [hb]
  congr 1
  by_contra hne
  exact prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2 d (mem_univ _) (hw d _ hjD hne)

/-- The normalized weights reduce a designated error to the corresponding diagonal entry. -/
theorem diag (hdu : D ⊆ U) (hw : ∀ (d : D) (j : J), j ∈ D →
    w d j = if d.val = j then 1 else 0)
    (hu : ∀ d e : D, u d e = if d = e then 1 else 0)
    (E : Grid J I K) : test U a w u (keep E D) = rowMon D a E := by
  let v (d : D) := readAtom (a d) (E d)
  have he : mat U a w u (keep E D) = diagonal v := by
    funext d e
    unfold mat
    rw [sum_eq_single_of_mem d.val (hdu d.property)]
    · simp [hw d _ d.property, keep, d.property, hu d e, diagonal_apply, v]
    · intro j _ hj
      by_cases h : j ∈ D
      · simp [hw d j h, Ne.symm hj]
      · simp [keep, h]
  rw [test, he]
  change Matrix.det (diagonal v) = _
  rw [Matrix.det_diagonal]
  exact prod_coe_sort D (fun j => readAtom (a j) (E j))

theorem count (E : Grid J I K) (L : Finset J) (hn : test U a w u (keep E L) ≠ 0) :
    D.card ≤ (L ∩ U).card := by
  rw [expand] at hn
  obtain ⟨f, hf, he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h := mul_ne_zero_iff.mp he
  have sub : univ.image f ⊆ L ∩ U := by
    refine image_subset_iff.mpr fun d hd => mem_inter.mpr ⟨?_, Fintype.mem_piFinset.mp hf d⟩
    by_contra ht
    exact prod_ne_zero_iff.mp h.2 d hd (by simp [keep, ht])
  simpa only [card_image_of_injective _ (inj w u h.1), card_univ, Fintype.card_coe] using
    card_le_card sub

theorem detects [CharP K 2] (C : Γ → Grid J I K) (hdu : D ⊆ U)
    (hw : ∀ (d : D) (j : J), j ∈ D → w d j = if d.val = j then 1 else 0)
    (hu : ∀ d e : D, u d e = if d = e then 1 else 0)
    (hclean : ∀ γ, mat U a w u (C γ) = 0) :
    Detector C D U a (test U a w u) := by
  have hz (γ) (X : Grid J I K) : test U a w u (C γ + X) = test U a w u X := by
    have he : mat U a w u (C γ + X) = mat U a w u (C γ) + mat U a w u X := by
      funext d
      simp only [mat, Pi.add_apply, readAtom_add, mul_add, add_smul, sum_add_distrib]
    rw [test, he, hclean, zero_add]
    rfl
  refine ⟨hdu, member U a w u ?_, fun γ E => (hz _ _).trans (diag U a w u hdu hw hu E),
    fun γ E L hn => count U a w u E L (by simpa only [hz] using hn)⟩
  exact fun d j hj hn => (hw d j hj).trans (if_neg hn)

end CheckMatrix

end Retrieval

end Part

/- Retrieval.Groups -/
section Part

/-! # Allocate disjoint sets of auxiliary rows by color

A detector on a single color class is enough. Each class gets its own auxiliary rows
outside all the prescribed errors.
-/

namespace Retrieval

open Finset

variable {Γ J I K L : Type} {l : ℕ} [Field K] [DecidableEq J] {C : Γ → Grid J I K}

theorem detectors_by_color [Fintype L] (b : ℕ) (color : J → Atom I l → L)
    (single : ∀ (D U : Finset J), D ⊆ U → U.card = 2 * D.card + b →
      ∀ a : J → Atom I l, ∀ c : L, (∀ j ∈ D, color j (a j) = c) →
      ∃ P, Detector C D U a P) :
    Detects l C (Fintype.card L * b) := by
  classical
  intro S D hD hS a
  suffices h : ∀ (R : Finset L) (S D : Finset J), D ⊆ S →
      2 * D.card + R.card * b ≤ S.card → (∀ j ∈ D, color j (a j) ∈ R) →
      ∃ U ⊆ S, U.card ≤ 2 * D.card + R.card * b ∧ ∃ P, Detector C D U a P by
    simpa using h univ S D hD (by simpa using hS) (by simp)
  intro R
  induction R using Finset.induction_on with
  | empty =>
      intro S D _ _ hc
      have hd : D = ∅ := eq_empty_of_forall_notMem fun j hj => notMem_empty _ (hc j hj)
      subst D
      exact ⟨∅, empty_subset _, Nat.zero_le _, _, Detector.empty C a⟩
  | insert c R hc ih =>
      intro S D hd hs ha
      rw [card_insert_of_notMem hc, add_mul, one_mul] at hs ⊢
      let F := D.filter (fun j => color j (a j) = c)
      have hf : F ⊆ D := filter_subset _ _
      have hfc := card_le_card hf
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq
        (show F.card + b ≤ (S \ D).card by rw [card_sdiff_of_subset hd]; omega)
      have had : Disjoint D A := disjoint_left.mpr fun _ hj hj' =>
        (mem_sdiff.mp (hA hj')).2 hj
      let U := F ∪ A
      have hu : U ⊆ S := union_subset (hf.trans hd) (hA.trans sdiff_subset)
      have huc : U.card = 2 * F.card + b := by
        rw [show U = F ∪ A from rfl, card_union_of_disjoint (had.mono_left hf), hAc]; omega
      obtain ⟨P, hp⟩ := single F U subset_union_left huc a c
        (fun _ hj => (mem_filter.mp hj).2)
      have hds : D \ F ⊆ S \ U := by
        intro j hj
        obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
        exact mem_sdiff.mpr ⟨hd hj, fun h => disjoint_left.mp had hj
          ((mem_union.mp h).resolve_left hj')⟩
      have hdc := card_sdiff_of_subset hf
      obtain ⟨V, hv, hvc, Q, hq⟩ := ih (S \ U) (D \ F) hds
        (by rw [card_sdiff_of_subset hu]; omega)
        (fun j hj => (mem_insert.mp (ha j (mem_sdiff.mp hj).1)).resolve_left
          fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, h⟩))
      have hdv : Disjoint U V := disjoint_left.mpr fun _ hj hj' =>
        (mem_sdiff.mp (hv hj')).2 hj
      refine ⟨U ∪ V, union_subset hu (hv.trans sdiff_subset), ?_, P * Q, ?_⟩
      · rw [card_union_of_disjoint hdv]; omega
      · have hh := hp.union hq hdv
        rwa [union_sdiff_of_subset hf] at hh

end Retrieval

end Part

/- Retrieval.PolynomialCode -/
section Part

/-! # Evaluation codes

We use several polynomials evaluated at the same distinct points. Lagrange interpolation
provides detector weights. A product of two Lagrange basis polynomials times a clean word
has degree below the leading coefficient that the weights extract.
-/

namespace Retrieval

open Finset Polynomial

variable {Γ J I K : Type} {T l : ℕ} [Field K] [DecidableEq J]

noncomputable def encode (p : Γ → I → K[X]) (z : J → K) (γ : Γ) : Grid J I K :=
  fun j i => (p γ i).eval (z j)

theorem deg_lt_of_nat_lt {f : K[X]} {n : ℕ} (h : f.natDegree < n) :
    f.degree < n := by
  refine degree_le_natDegree.trans_lt ?_
  exact_mod_cast h

namespace PolynomialCode

variable {z : J → K} {D U : Finset J}

theorem check_eq_zero (hz : Function.Injective z) {P : K[X]}
    (hp : P.natDegree < U.card - 1) :
    ∑ j ∈ U, P.eval (z j) * Lagrange.nodalWeight U z j = 0 := by
  have he := Lagrange.coeff_eq_sum (s := U) hz.injOn
    (deg_lt_of_nat_lt (f := P) (by omega))
  rw [coeff_eq_zero_of_natDegree_lt hp] at he
  simpa only [div_eq_mul_inv, Lagrange.nodalWeight, prod_inv_distrib] using he.symm

theorem basis_val (hz : Function.Injective z) (d : D) (j : J) (hj : j ∈ D) :
    (Lagrange.basis D z d).eval (z j) = if d.val = j then 1 else 0 := by
  split
  · next h => subst j; exact Lagrange.eval_basis_self hz.injOn d.property
  · next h => exact Lagrange.eval_basis_of_ne h hj

theorem clean_sum (hz : Function.Injective z) (hu : U.card = 2 * D.card + T)
    {P : K[X]} (hp : P.natDegree < T) (d e : D) :
    ∑ j ∈ U, ((Lagrange.basis D z d).eval (z j) * P.eval (z j)) *
        ((Lagrange.basis D z e).eval (z j) * Lagrange.nodalWeight U z j /
          Lagrange.nodalWeight U z e) = 0 := by
  have hd : 0 < D.card := card_pos.mpr ⟨_, d.property⟩
  have hdeg : ((Lagrange.basis D z d * P) * Lagrange.basis D z e).natDegree <
      U.card - 1 := by
    refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_right
      natDegree_mul_le _) ?_)
    rw [Lagrange.natDegree_basis hz.injOn d.property,
      Lagrange.natDegree_basis hz.injOn e.property]
    omega
  have hh := check_eq_zero hz hdeg
  calc _ = (∑ j ∈ U, ((Lagrange.basis D z d * P) * Lagrange.basis D z e).eval (z j) *
              Lagrange.nodalWeight U z j) / Lagrange.nodalWeight U z e := by
            rw [sum_div]
            refine sum_congr rfl fun j _ => ?_
            simp only [eval_mul]
            ring
    _ = 0 := by rw [hh, zero_div]

theorem detects [CharP K 2] (hz : Function.Injective z) (p : Γ → I → K[X])
    (hp : ∀ γ i, (p γ i).natDegree < T) :
    Detects l (encode p z) (l * T) := by
  rw [show l * T = Fintype.card (Fin l) * T by simp]
  apply detectors_by_color (L := Fin l) T (fun _ a => a.2)
  intro D U hd hu a h ha
  let φ := iterateFrobenius K 2 h.val
  let w (d : D) (j : J) := φ ((Lagrange.basis D z d).eval (z j))
  let u (j : J) (e : D) :=
    φ ((Lagrange.basis D z e).eval (z j) * Lagrange.nodalWeight U z j /
      Lagrange.nodalWeight U z e)
  refine ⟨_, CheckMatrix.detects U a w u (encode p z) hd ?_ ?_ ?_⟩
  · intro d j hj
    unfold w
    rw [basis_val hz d j hj]
    split <;> simp
  · intro d e
    unfold u
    rw [basis_val hz e _ d.property]
    by_cases hde : d = e
    · subst e
      simp [div_self (Lagrange.nodalWeight_ne_zero hz.injOn (hd d.property))]
    · have hne : e.val ≠ d.val := fun h => hde (Subtype.ext h.symm)
      simp [hne, hde]
  · intro γ
    funext d e
    have hc := clean_sum hz hu (hp γ (a d).1) d e
    have hh := congrArg φ hc
    rw [map_sum, map_zero] at hh
    simp only [CheckMatrix.mat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) hh
    have hpow : readAtom (a d) (encode p z γ j) =
        φ ((p γ (a d).1).eval (z j)) := by
      unfold readAtom encode
      rw [ha _ d.property]
      rfl
    rw [hpow]
    simp only [w, u, map_mul]

end PolynomialCode

end Retrieval

end Part

/- Retrieval.Evaluation -/
section Part

/-! # Reading arbitrary functions of binary coefficient vectors

We project to several polynomials with binary coefficients. The evaluation symbols lie in
a larger field. A product of projected coefficient bits requires one clean position per bit,
plus only the length of one polynomial for interpolation.
-/

namespace Retrieval

open Finset Polynomial

/-- A tuple of binary polynomials with a common length bound. -/
abbrev Words (K I : Type) [Field K] (T : ℕ) :=
  {p : I → K[X] // ∀ i, (p i).natDegree < T ∧
    ∀ r, (p i).coeff r = 0 ∨ (p i).coeff r = 1}

namespace Words

variable {J I K : Type} {T l : ℕ} [Field K]

noncomputable def bits (p : Words K I T) (b : I × Fin T) : K :=
  (p.val b.1).coeff b.2.val

theorem inj : Function.Injective (bits (K := K) (I := I) (T := T)) := by
  intro p q he
  apply Subtype.ext
  funext i
  ext r
  by_cases hr : r < T
  · exact congrFun he (i, ⟨r, hr⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((p.property i).1.trans_le (le_of_not_gt hr)),
      coeff_eq_zero_of_natDegree_lt ((q.property i).1.trans_le (le_of_not_gt hr))]

variable [DecidableEq J] {z : J → K} [NeZero l]

theorem readable (hz : Function.Injective z) :
    Readable l T (encode (fun p : Words K I T => p.val) z) bits := by
  intro b S hs
  let w (j : J) := (Lagrange.basis S z j).coeff b.2.val
  refine ⟨fun j => w j • fun X => X j b.1,
    fun j _ => Submodule.smul_mem _ _ (Free.entry (mem_singleton_self j) _), fun p => ?_⟩
  have he := Lagrange.eq_interpolate (s := S) hz.injOn
    (deg_lt_of_nat_lt ((p.property b.1).1.trans hs))
  have hc := congrArg (fun P : K[X] => P.coeff b.2.val) he
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hc
  change _ = ∑ j ∈ S, w j * (p.val b.1).eval (z j)
  exact hc.trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem clean [Fintype K] [CharP K 2] [Fintype I] [Nonempty I]
    (hz : Function.Injective z) :
    Clean l (encode (fun p : Words K I T => p.val) z) (Fintype.card I * T + T) := by
  classical
  let _ : Fintype (Words K I T) := Fintype.ofInjective bits inj
  simpa using clean_from_bits inj
    (fun p b => (p.property b.1).2 b.2.val) (readable (l := l) (T := T) (I := I) hz)

theorem recovery [Fintype K] [CharP K 2] [Fintype I] [Nonempty I]
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    {k : ℕ} {S : Finset J} (hs : 2 * k + l * T + (Fintype.card I * T + T) ≤ S.card)
    (G : Words K I T → K) :
    G ∈ Recover l (encode (fun p : Words K I T => p.val) z) S k :=
  robust cycle (clean hz)
    (PolynomialCode.detects hz _ (fun p i => (p.property i).1)) hs G

end Words

end Retrieval

end Part

/- Retrieval.Mix -/
section Part

/-! # Rowwise linear projection

An interpolant for projected rows gives an interpolant for the original rows. Applying
a linear map separately to every observed row preserves the restriction on products and
cannot introduce errors at new positions.
-/

namespace Retrieval

open Finset

variable {Γ Γ' J I I' B K : Type} {l : ℕ} [Field K] [DecidableEq J]

def mix (A : Finset B) (w : J → I' → B → K) (f : B → I)
    (X : Grid J I K) : Grid J I' K :=
  fun j i => ∑ b ∈ A, w j i b * X j (f b)

theorem mix_add_keep (A : Finset B) (w : J → I' → B → K) (f : B → I)
    (X E : Grid J I K) (D : Finset J) :
    mix A w f (X + keep E D) = mix A w f X + keep (mix A w f E) D := by
  funext j i
  by_cases hj : j ∈ D <;> simp [mix, keep, hj, mul_add, sum_add_distrib]

theorem Free.prod_single [Nonempty I] [NeZero l] {U : Finset J}
    {V : J → Grid J I K → K} (hv : ∀ j ∈ U, V j ∈ Free K I l {j}) :
    ∏ j ∈ U, V j ∈ Free K I l U := by
  induction U using Finset.induction_on with
  | empty => rw [prod_empty]; exact Rows.const 1
  | insert j U hj ih =>
    rw [prod_insert hj]
    simpa using Rows.disjoint_mul (hv j (mem_insert_self _ _))
      (ih (fun _ hi => hv _ (mem_insert_of_mem hi))) (by simp [hj])

variable [CharP K 2] [Nonempty I] [NeZero l]

theorem Free.mix {S : Finset J} {P : Grid J I' K → K} (hP : P ∈ Free K I' l S)
    (A : Finset B) (w : J → I' → B → K) (f : B → I) :
    (P ∘ mix A w f) ∈ Free K I l S := by
  induction hP using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h
  | mem P hP =>
      obtain ⟨U, hu, a, _, rfl⟩ := hP
      let V (j : J) (X : Grid J I K) := readAtom (a j) (Retrieval.mix A w f X j)
      have hv : ∀ j ∈ U, V j ∈ Free K I l {j} := by
        intro j _
        let φ := iterateFrobenius K 2 (a j).2.val
        have he : V j = ∑ b ∈ A, φ (w j (a j).1 b) • (fun X : Grid J I K =>
            readAtom (f b, (a j).2) (X j)) := by
          funext X
          change φ (∑ b ∈ A, w j (a j).1 b * X j (f b)) = _
          rw [map_sum, Finset.sum_apply]
          exact sum_congr rfl fun b _ => map_mul φ _ _
        rw [he]
        exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _
          (Rows.atom (mem_singleton_self j) _ trivial))
      have he : rowMon U a ∘ Retrieval.mix A w f = ∏ j ∈ U, V j := by
        funext X
        rw [Finset.prod_apply]
        rfl
      rw [he]
      exact Free.mono hu (Free.prod_single hv)

theorem Recover.mix {S : Finset J} {k : ℕ} {C : Γ → Grid J I K}
    {C' : Γ' → Grid J I' K} {g : Γ' → K}
    (hg : g ∈ Recover l C' S k) (p : Γ → Γ') (A : Finset B)
    (w : J → I' → B → K) (f : B → I)
    (h : ∀ γ, C' (p γ) = mix A w f (C γ)) :
    g ∘ p ∈ Recover l C S k := by
  obtain ⟨P, hp, hp'⟩ := hg
  refine ⟨_, Free.mix hp A w f, fun γ E L hs hk => ?_⟩
  rw [Function.comp_apply, mix_add_keep, ← h]
  exact hp' _ _ _ hs hk

end Retrieval

end Part

/- Retrieval.Polarization -/
section Part

/-! # Binary polarization and the ordering of coefficient shifts

Summing a product of row sums over every subset of the columns leaves just the permutations.
We assign distinct slots to the factors so that every contributing permutation except the
identity strictly increases the sum of squares of the coefficient indices.
-/

namespace Retrieval

open Finset

namespace Polarization

variable {B Γ K : Type} [Fintype B] [DecidableEq B] [Field K] [CharP K 2]

theorem subset_sum (D : Finset B) (v : K) :
    ∑ S : Finset B, (if D ⊆ S then v else 0) = if D = univ then v else 0 := by
  let g (U : Finset B) := if D = U then v else 0
  have he (S : Finset B) : ∑ U ∈ S.powerset, g U = if D ⊆ S then v else 0 := by
    simp [g, mem_powerset]
  simpa only [he, powerset_univ] using sum_powerset_twice g univ

omit [CharP K 2] in
theorem product (M : B → B → K) (S : Finset B) :
    ∏ i, ∑ j ∈ S, M i j =
      ∑ f : B → B, if univ.image f ⊆ S then ∏ i, M i (f i) else 0 := by
  have he (i : B) : ∑ j ∈ S, M i j = ∑ j, if j ∈ S then M i j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [Fintype.prod_sum (κ := fun _ : B => B)]
  refine sum_congr rfl fun f _ => ?_
  split
  · next h => exact prod_congr rfl fun i hi => if_pos (h (mem_image_of_mem f hi))
  · next h =>
      obtain ⟨j, hj, hj'⟩ := not_subset.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact prod_eq_zero hi (if_neg hj')

/-- Extract the diagonal product from the subset evaluations and the off-diagonal
permutation products. No assumption on the size of the field is needed. -/
theorem diagonal (V : Submodule K (Γ → K)) (M : B → B → Γ → K)
    (hp : ∀ S : Finset B, (fun γ => ∏ i, ∑ j ∈ S, M i j γ) ∈ V)
    (ho : ∀ f : B → B, Function.Bijective f → f ≠ id →
      (fun γ => ∏ i, M i (f i) γ) ∈ V) :
    (fun γ => ∏ i, M i i γ) ∈ V := by
  let v (f : B → B) (γ : Γ) :=
    if univ.image f = univ then ∏ i, M i (f i) γ else 0
  have he : ∑ f : B → B, v f =
      ∑ S : Finset B, (fun γ => ∏ i, ∑ j ∈ S, M i j γ) := by
    funext γ
    simp only [Finset.sum_apply]
    have h := fun S => product (fun i j => M i j γ) S
    rw [sum_congr rfl (fun S _ => h S), sum_comm (s := (univ : Finset (Finset B)))]
    exact sum_congr rfl fun f _ => (subset_sum (univ.image f) _).symm
  have hall : ∑ f : B → B, v f ∈ V := by
    rw [he]
    exact Submodule.sum_mem _ (fun S _ => hp S)
  have hrest : ∑ f ∈ univ.erase (id : B → B), v f ∈ V := by
    refine Submodule.sum_mem _ fun f hf => ?_
    by_cases h : univ.image f = univ
    · have hsur : Function.Surjective f := by
        intro j
        have hj : j ∈ univ.image f := by rw [h]; simp
        obtain ⟨i, _, hi⟩ := mem_image.mp hj
        exact ⟨i, hi⟩
      simpa only [v, h, ↓reduceIte] using ho f
        (Finite.surjective_iff_bijective.mp hsur) (mem_erase.mp hf).1
    · have hz : v f = 0 := by funext γ; simp [v, h]
      rw [hz]; exact Submodule.zero_mem _
  rw [← add_sum_erase _ v (mem_univ id)] at hall
  have hdiag : v id ∈ V := by simpa using V.sub_mem hall hrest
  simpa [v] using hdiag

omit [DecidableEq B] in
theorem shifts {G : Type} [Fintype G] {w : ℕ} (r : B → ℕ)
    (h : Fintype.card B ≤ Fintype.card G * w) :
    ∃ (g : B → G) (s : B → ℕ), (∀ j, s j < w) ∧
      ∀ f : B → B, Function.Bijective f → f ≠ id → (∀ j, g j = g (f j)) →
      ∀ r' : B → ℕ, (∀ j, r' j + s (f j) = r j + s j) →
        ∑ j, r j ^ 2 < ∑ j, r' j ^ 2 := by
  classical
  let score (e : B ↪ G × Fin w) := ∑ j, r j * (e j).2.val
  have hne : Nonempty (B ↪ G × Fin w) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e, _, he⟩ := exists_max_image univ score univ_nonempty
  let s (j : B) := (e j).2.val
  refine ⟨fun j => (e j).1, s, fun j => (e j).2.isLt, ?_⟩
  intro f hf hne hg r' hr
  let f' : B ↪ B := ⟨f, hf.1⟩
  have hscore : ∑ j, r j * s (f j) ≤ ∑ j, r j * s j :=
    he (f'.trans e) (mem_univ _)
  have hh (j : B) : r j ^ 2 + 2 * (r j * s j) ≤ r' j ^ 2 + 2 * (r j * s (f j)) := by
    have heq := congrArg (fun x => 2 * r j * x) (hr j)
    rcases le_total (r j) (r' j) with h | h <;> nlinarith
  have hstrict : ∃ j ∈ univ, r j ^ 2 + 2 * (r j * s j) <
      r' j ^ 2 + 2 * (r j * s (f j)) := by
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ j := by
      by_contra! h
      exact hne (funext h)
    have hdiff : r j ≠ r' j := by
      intro h
      have hs : s j = s (f j) := by have := hr j; omega
      exact hj (e.injective (Prod.ext (hg j).symm (Fin.ext hs.symm)))
    refine ⟨j, mem_univ _, ?_⟩
    have heq := congrArg (fun x => 2 * r j * x) (hr j)
    rcases lt_or_gt_of_ne hdiff with h | h <;> nlinarith
  have he := sum_lt_sum (fun j _ => hh j) hstrict
  simp only [sum_add_distrib, ← mul_sum] at he
  omega

end Polarization

end Retrieval

end Part

/- Retrieval.Projection -/
section Part

/-! # Projecting a large set of binary polynomials

For each selected factor, assign a projected channel and a shift. A subset of the factors
specifies which shifted polynomials to add to each channel. These sums still have binary
coefficients. Polarization and descending induction on the sum of squares isolate the
desired product. The assignments and subsets affect only the interpolant.
-/

namespace Retrieval

open Finset Polynomial

theorem binary_sum {B K : Type} [Field K] [CharP K 2] (A : Finset B) (f : B → K)
    (h : ∀ i ∈ A, f i = 0 ∨ f i = 1) :
    ∑ i ∈ A, f i = 0 ∨ ∑ i ∈ A, f i = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [sum_insert hj]
    rcases h j (mem_insert_self _ _) with he | he <;>
      rcases ih (fun i hi => h i (mem_insert_of_mem hi)) with hh | hh <;>
      simp [he, hh, CharTwo.add_self_eq_zero]

namespace Projection

variable {Γ B J I G K : Type} {t w l k : ℕ} [Field K] [CharP K 2]
  [DecidableEq G] {p : Γ → I → K[X]} {z : J → K} {S : Finset J}

noncomputable def channel (p : Γ → I → K[X]) (A : Finset B)
    (i : B → I) (g : B → G) (s : B → ℕ) (γ : Γ) (u : G) : K[X] :=
  ∑ j ∈ A, if u = g j then X ^ s j * p γ (i j) else 0

theorem channel_word (ht : 0 < t) (hd : ∀ γ i, (p γ i).natDegree < t)
    (hb : ∀ γ i r, (p γ i).coeff r = 0 ∨ (p γ i).coeff r = 1)
    (A : Finset B) (i : B → I) (g : B → G) {s : B → ℕ} (hs : ∀ j, s j < w)
    (γ : Γ) (u : G) :
    (channel p A i g s γ u).natDegree < t + w ∧
      ∀ r, (channel p A i g s γ u).coeff r = 0 ∨
        (channel p A i g s γ u).coeff r = 1 := by
  unfold channel
  constructor
  · have hh (j : B) : (if u = g j then X ^ s j * p γ (i j) else 0).natDegree ≤ t + w - 1 := by
      split
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        have := hd γ (i j)
        have := hs j
        omega
      · simp
    exact (natDegree_sum_le_of_forall_le A _ (fun j _ => hh j)).trans_lt (by omega)
  · intro r
    rw [finsetSum_coeff]
    refine binary_sum _ _ fun j _ => ?_
    by_cases h : u = g j
    · rw [if_pos h, coeff_X_pow_mul']
      split
      · exact hb _ _ _
      · exact Or.inl rfl
    · simp [h]

omit [CharP K 2] in
theorem channel_eval (A : Finset B) (i : B → I) (g : B → G) (s : B → ℕ)
    (γ : Γ) :
    encode (channel p A i g s) z γ =
      mix A (fun j u b => if u = g b then z j ^ s b else 0) i (encode p z γ) := by
  funext j u
  unfold encode channel mix
  rw [eval_finsetSum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : u = g b <;> simp [h]

noncomputable def entry (p : Γ → I → K[X]) (i : B → I) (r : B → ℕ) (g : B → G)
    (s : B → ℕ) (u j : B) (γ : Γ) : K :=
  (if g u = g j then X ^ s j * p γ (i j) else 0).coeff (r u + s u)

variable [Fintype K] [NeZero l] [DecidableEq J] [Nonempty I]
  [Fintype G] [Nonempty G] [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
theorem subset_product (ht : 0 < t) (hd : ∀ γ i, (p γ i).natDegree < t)
    (hb : ∀ γ i r, (p γ i).coeff r = 0 ∨ (p γ i).coeff r = 1)
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (hc : 2 * k + l * (t + w) + (Fintype.card G * (t + w) + (t + w)) ≤ S.card)
    (A : Finset B) (i : B → I) (r : B → ℕ) (g : B → G)
    {s : B → ℕ} (hs : ∀ j, s j < w) :
    (fun γ => ∏ u, ∑ j ∈ A, entry p i r g s u j γ) ∈ Recover l (encode p z) S k := by
  let q (γ : Γ) : Words K G (t + w) :=
    ⟨channel p A i g s γ, channel_word ht hd hb A i g hs γ⟩
  let H (F : Words K G (t + w)) := ∏ u, (F.val (g u)).coeff (r u + s u)
  have he : (fun γ => ∏ u, ∑ j ∈ A, entry p i r g s u j γ) = H ∘ q := by
    funext γ
    simp [H, q, entry, channel]
  rw [he]
  exact Recover.mix (Words.recovery hz cycle hc H) q A
    (fun j u b => if u = g b then z j ^ s b else 0) i
    (fun γ => channel_eval A i g s γ)

omit [CharP K 2] [Fintype K] [DecidableEq G] [Fintype G] [Nonempty G] [DecidableEq B] in
theorem square_bound {r : B → ℕ} (hr : ∀ j, r j < t) :
    ∑ j, r j ^ 2 ≤ Fintype.card B * t ^ 2 := by
  calc _ ≤ ∑ _j : B, t ^ 2 := sum_le_sum fun j _ =>
              Nat.pow_le_pow_left (hr j).le _
    _ = _ := by simp

/-- Descending induction on the sum of squares. A surviving nonidentity permutation
increases this sum strictly. The indices of its factors need not be distinct. -/
theorem project (ht : 0 < t) (hd : ∀ γ i, (p γ i).natDegree < t)
    (hb : ∀ γ i r, (p γ i).coeff r = 0 ∨ (p γ i).coeff r = 1)
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    (hc : 2 * k + l * (t + w) + (Fintype.card G * (t + w) + (t + w)) ≤ S.card)
    (hslots : Fintype.card B ≤ Fintype.card G * w)
    (i : B → I) (r : B → ℕ) (hr : ∀ j, r j < t) :
    (fun γ => ∏ j, (p γ (i j)).coeff (r j)) ∈ Recover l (encode p z) S k := by
  suffices hh : ∀ n : ℕ, ∀ (i : B → I) (r : B → ℕ), (∀ j, r j < t) →
      Fintype.card B * t ^ 2 - ∑ j, r j ^ 2 = n →
      (fun γ => ∏ j, (p γ (i j)).coeff (r j)) ∈ Recover l (encode p z) S k from
    hh _ i r hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i r hr hn
    obtain ⟨g, s, hs, hinc⟩ := Polarization.shifts r hslots
    have he : (fun γ => ∏ j, (p γ (i j)).coeff (r j)) =
        (fun γ => ∏ j, entry p i r g s j j γ) := by
      funext γ
      simp only [entry, ↓reduceIte, coeff_X_pow_mul]
    rw [he]
    refine Polarization.diagonal _ (entry p i r g s)
      (fun A => subset_product ht hd hb hz cycle hc A i r g hs) ?_
    intro f hf hne
    by_cases hzero : (fun γ => ∏ j, entry p i r g s j (f j) γ) = 0
    · rw [hzero]; exact Submodule.zero_mem _
    obtain ⟨γ, hv⟩ : ∃ γ, ∏ j, entry p i r g s j (f j) γ ≠ 0 := by
      by_contra! h
      exact hzero (funext h)
    let r' (j : B) := r j + s j - s (f j)
    have hvalid (j : B) : g j = g (f j) ∧ s (f j) ≤ r j + s j ∧ r' j < t := by
      have h := prod_ne_zero_iff.mp hv j (mem_univ _)
      unfold entry at h
      by_cases hg : g j = g (f j)
      · rw [if_pos hg, coeff_X_pow_mul'] at h
        by_cases hs : s (f j) ≤ r j + s j
        · refine ⟨hg, hs, ?_⟩
          by_contra! h'
          rw [if_pos hs] at h
          exact h (coeff_eq_zero_of_natDegree_lt ((hd _ _).trans_le h'))
        · simp [hs] at h
      · simp [hg] at h
    have hi := hinc f hf hne (fun j => (hvalid j).1) r'
      (fun j => Nat.sub_add_cancel (hvalid j).2.1)
    have hr' := fun j => (hvalid j).2.2
    have he' : (fun γ => ∏ j, entry p i r g s j (f j) γ) =
        (fun γ => ∏ j, (p γ (i (f j))).coeff (r' j)) := by
      funext γ
      refine prod_congr rfl fun j _ => ?_
      unfold entry
      rw [if_pos (hvalid j).1, coeff_X_pow_mul', if_pos (hvalid j).2.1]
    rw [he']
    exact ih _ (by have := square_bound hr'; omega) (i ∘ f) r' hr' rfl

end Projection

end Retrieval

end Part

/- Retrieval.Raw -/
section Part

/-! # The common linear measurements

Pack the binary input into rows of length t and view each row as the coefficients of a
polynomial. All products use this same raw code, irrespective of how their coefficients
are projected in the interpolant.
-/

namespace Retrieval

open Finset Polynomial

namespace Raw

variable {n t l k : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]

def padded (x : Bits n) (i : ℕ) : ZMod 2 :=
  if h : i < n then x ⟨i, h⟩ else 0

noncomputable def poly (K : Type) [Field K] [Algebra (ZMod 2) K]
    (t : ℕ) (x : Bits n) (i : Fin (n / t + 1)) : K[X] :=
  ∑ r ∈ range t, C (algebraMap (ZMod 2) K (padded x (t * i.val + r))) * X ^ r

theorem degree (ht : 0 < t) (x : Bits n) (i : Fin (n / t + 1)) :
    (poly K t x i).natDegree < t := by
  refine (natDegree_sum_le_of_forall_le (range t) _ (n := t - 1) ?_).trans_lt (by omega)
  intro r hr
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, natDegree_X_pow]
  have := mem_range.mp hr
  omega

theorem coeff (x : Bits n) (i : Fin (n / t + 1)) (r : ℕ) :
    (poly K t x i).coeff r =
      if r < t then algebraMap (ZMod 2) K (padded x (t * i.val + r)) else 0 := by
  unfold poly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]

theorem coeff_bit (x : Bits n) (i : Fin (n / t + 1)) (r : ℕ) :
    (poly K t x i).coeff r = 0 ∨ (poly K t x i).coeff r = 1 := by
  rw [coeff]
  rcases bit_cases (padded x (t * i.val + r)) with h | h <;> simp [h]
  omega

noncomputable def measure (t : ℕ) (z : Fin n → K) (j : Fin n) :
    Bits n →ₗ[ZMod 2] (Fin (n / t + 1) → K) where
  toFun x := encode (poly K t) z x j
  map_add' x y := by
    funext i
    have hh (r : ℕ) : padded (x + y) r = padded x r + padded y r := by
      unfold padded; split <;> simp
    simp [encode, poly, eval_finsetSum, hh, add_mul, sum_add_distrib]
  map_smul' c x := by
    funext i
    have hh (r : ℕ) : padded (c • x) r = c * padded x r := by
      unfold padded; split <;> simp
    simp only [encode, poly, eval_finsetSum, hh, Pi.smul_apply, RingHom.id_apply,
      eval_mul, eval_C, eval_pow, eval_X, map_mul]
    simp only [Algebra.smul_def, mul_sum, mul_assoc]

def block (t : ℕ) (j : Fin n) : Fin (n / t + 1) :=
  ⟨j.val / t, Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)⟩

theorem read (ht : 0 < t) (x : Bits n) (j : Fin n) :
    (poly K t x (block t j)).coeff (j.val % t) = algebraMap (ZMod 2) K (x j) := by
  rw [coeff, if_pos (Nat.mod_lt _ ht)]
  simp [block, Nat.div_add_mod, padded]

theorem budget {d c : ℕ} (hl : 1 ≤ l) (hd : l ^ 3 ≤ d) (hc : c ≤ d) :
    let t := d / l ^ 3
    let u := t + (c / l ^ 2 + 1)
    l * u + (l ^ 2 * u + u) ≤ c + 8 * (d / l) := by
  intro t u
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd)
  have ha : l ^ 2 * t ≤ d / l := by
    rw [Nat.le_div_iff_mul_le hl]
    rw [mul_right_comm, ← pow_succ]
    exact Nat.mul_div_le _ _
  have hb : l * t ≤ d / l :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)) ha
  have hu : u ≤ t + c / l ^ 2 + t := by unfold u; omega
  have h₁ : l ^ 2 * u ≤ c + 2 * (d / l) := by
    refine le_trans (Nat.mul_le_mul_left _ hu) ?_
    rw [mul_add, mul_add]
    have := Nat.mul_div_le c (l ^ 2)
    omega
  have h₂ : l * u ≤ 3 * (d / l) := by
    refine le_trans (Nat.mul_le_mul_left _ hu) ?_
    rw [mul_add, mul_add]
    have hq : l * (c / l ^ 2) ≤ d / l := by
      rw [Nat.le_div_iff_mul_le hl, mul_right_comm, ← sq]
      exact (Nat.mul_div_le _ _).trans hc
    omega
  have h₃ : u ≤ l * u := Nat.le_mul_of_pos_left _ hl
  omega

theorem recover [Fintype K] [CharP K 2] [NeZero l] {z : Fin n → K}
    (hz : Function.Injective z) (cycle : ∀ x : K, x ^ (2 ^ l) = x)
    {d : ℕ} (hd : l ^ 3 ≤ d) (S D : Finset (Fin n)) (hc : D.card ≤ d)
    (hs : 2 * k + D.card + 8 * (d / l) ≤ S.card) :
    (fun x : Bits n => algebraMap (ZMod 2) K (∏ j ∈ D, x j)) ∈
      Recover l (encode (poly K (d / l ^ 3)) z) S k := by
  let t := d / l ^ 3
  let w := D.card / l ^ 2 + 1
  have hl := NeZero.pos l
  have ht : 0 < t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd)
  have hw : Fintype.card D ≤ Fintype.card (Fin (l ^ 2)) * w := by
    rw [Fintype.card_coe, Fintype.card_fin, mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < l ^ 2)).mp (Nat.lt_succ_self _)).le
  have ha : 2 * k + l * (t + w) + (Fintype.card (Fin (l ^ 2)) * (t + w) + (t + w)) ≤
      S.card := by
    rw [Fintype.card_fin]
    have := budget hl hd hc
    unfold t w
    omega
  have h := Projection.project ht (degree ht) (coeff_bit (K := K)) hz cycle ha hw
    (fun j : D => block t j.val) (fun j => j.val.val % t) (fun _ => Nat.mod_lt _ ht)
  have he : (fun x : Bits n => algebraMap (ZMod 2) K (∏ j ∈ D, x j)) =
      (fun x => ∏ j : D, (poly K t x (block t j.val)).coeff (j.val.val % t)) := by
    funext x
    simp only [read ht, map_prod]
    exact (prod_coe_sort D (fun j => algebraMap (ZMod 2) K (x j))).symm
  rw [he]
  exact h

end Raw

end Retrieval

end Part

/- Retrieval.Visible -/
section Part

/-! # From a row polynomial to a visible answer

Replace the entry from each used row by the observed entry, and multiply by the masked
address bit for each unused row. The resulting answer expands as a sum over error sets.
Agreement on small error sets makes their corresponding coefficients vanish.
-/

namespace Retrieval

open Finset

variable {J I K : Type} {l n w k : ℕ} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

def gated (u : J → ZMod 2) (X B : Grid J I K) : Grid J I K :=
  fun j => B j + u j • X j

omit [CharP K 2] in
theorem rowMon_gate (u : J → ZMod 2) (X : Grid J I K) (U : Finset J)
    (a : J → Atom I l) :
    rowMon U a (fun j => u j • X j) = (∏ j ∈ U, u j) • rowMon U a X := by
  unfold rowMon
  rw [← prod_smul]
  refine prod_congr rfl fun j _ => ?_
  rcases bit_cases (u j) with h | h <;> simp [h]

section
variable [DecidableEq J]

theorem visible_monomial {S U : Finset J} (hu : U ⊆ S)
    (a : J → Atom I l) (u : J → ZMod 2) (X B : Grid J I K) :
    (∏ j ∈ S \ U, u j) • rowMon U a (gated u X B) =
      ∑ D ∈ S.powerset, (∏ j ∈ S \ D, u j) • diff (rowMon U a) D X B := by
  have he : gated u X B = B + (fun j => u j • X j) := rfl
  rw [he, rowMon_mul_prod, Finset.smul_sum]
  refine Eq.trans ?_ (sum_subset (powerset_mono.mpr hu) ?_)
  · refine sum_congr rfl fun D hD => ?_
    have hd := mem_powerset.mp hD
    have hdis : Disjoint (S \ U) (U \ D) :=
      disjoint_left.mpr fun _ hj hj' => (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').1
    have heq : S \ D = S \ U ∪ U \ D := by
      ext j
      simp only [mem_sdiff, mem_union]
      by_cases hj : j ∈ U
      · simp [hj, hu hj]
      · simp [hj, show j ∉ D from fun h => hj (hd h)]
    rw [rowMon_gate, diff_rowMon, if_pos hd, mul_smul_comm, smul_smul, heq,
      prod_union hdis]
  · intro D _ hD
    rw [diff_rowMon, if_neg (fun h => hD (mem_powerset.mpr h)), smul_zero]

theorem visible_expansion {S : Finset J}
    {P : Grid J I K → K} (hp : P ∈ Free K I l S) :
    ∃ V : (J → ZMod 2) → Grid J I K → K, ∀ u X B,
      V u (gated u X B) =
        ∑ D ∈ S.powerset, (∏ j ∈ S \ D, u j) • diff P D X B := by
  induction hp using Submodule.span_induction with
  | mem P hP =>
      obtain ⟨U, hu, a, _, rfl⟩ := hP
      exact ⟨fun u V => (∏ j ∈ S \ U, u j) • rowMon U a V, visible_monomial hu a⟩
  | zero => exact ⟨fun _ _ => 0, by simp [diff]⟩
  | add P Q _ _ hp hq =>
      obtain ⟨V, hv⟩ := hp
      obtain ⟨W, hw⟩ := hq
      exact ⟨fun u X => V u X + W u X, by
        intro u X B
        simp only [hv, hw, diff_add, smul_add, sum_add_distrib]⟩
  | smul c P _ hp =>
      obtain ⟨V, hv⟩ := hp
      refine ⟨fun u X => c * V u X, fun u X B => ?_⟩
      dsimp only
      rw [hv, Finset.mul_sum]
      exact sum_congr rfl fun D _ => by rw [diff_smul, mul_smul_comm]

end

/-- All error coefficients on nonempty supports of size at most k vanish. -/
def Cancels (C : Fin n → Bits n →ₗ[ZMod 2] Bits w) (S D : Finset (Fin n)) (k : ℕ) :
    Prop :=
  ∃ V : Mask n w → ZMod 2, ∀ ρ : Mask n w, ∃ d : Finset (Fin n) → ZMod 2,
    d ∅ = ∏ j ∈ D, ρ.1 j ∧
    (∀ L ⊆ S, L.Nonempty → L.card ≤ k → d L = 0) ∧
    ∀ y, V (visible C y ρ) =
      ∑ L ∈ S.powerset, (∏ j ∈ S \ L, (ρ.1 j + y j)) * d L

theorem cancels_of_recover (C : Fin n → Bits n →ₗ[ZMod 2] Bits w)
    (F : Bits n → Grid (Fin n) I K) (e : (I → K) ≃ₗ[ZMod 2] Bits w)
    (he : ∀ x j, C j x = e (F x j)) (S D : Finset (Fin n))
    (hr : (fun x : Bits n => algebraMap (ZMod 2) K (∏ j ∈ D, x j)) ∈ Recover l F S k) :
    Cancels C S D k := by
  have hinj : Function.Injective (Algebra.linearMap (ZMod 2) K) :=
    (algebraMap (ZMod 2) K).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hinj)
  have left (a : ZMod 2) : π (algebraMap (ZMod 2) K a) = a :=
    DFunLike.congr_fun hπ a
  obtain ⟨P, hp, ha⟩ := hr
  obtain ⟨V, hv⟩ := visible_expansion hp
  refine ⟨fun τ => π (V τ.1 (fun j => e.symm (τ.2 j))), fun ρ => ?_⟩
  let B (j : Fin n) := e.symm (ρ.2 j)
  let c := algebraMap (ZMod 2) K (∏ j ∈ D, ρ.1 j)
  have he₀ : P (F ρ.1) = c := by
    simpa [c] using ha ρ.1 B ∅ (empty_subset _) (by simp)
  refine ⟨fun L => π (diff P L (F ρ.1) B), ?_, ?_, ?_⟩
  · dsimp only
    rw [diff_empty, he₀]; exact left _
  · intro L hl hn hk
    have hd := diff_of_agreement P (F ρ.1) B hn c fun U hu =>
      ha ρ.1 B U ((Finset.ssubset_iff_subset_ne.mp hu).1.trans hl)
        (le_trans (card_lt_card hu).le hk)
    dsimp only
    rw [hd, ha ρ.1 B L hl hk]
    exact (congrArg π (CharTwo.add_self_eq_zero c)).trans (map_zero π)
  · intro y
    have hgate : (fun j => e.symm ((visible C y ρ).2 j)) = gated (ρ.1 + y) (F ρ.1) B := by
      funext j
      simp [visible, gated, B, he]
    dsimp only
    rw [hgate]
    change π (V (ρ.1 + y) (gated (ρ.1 + y) (F ρ.1) B)) = _
    rw [hv, map_sum]
    exact sum_congr rfl fun L _ => by simp only [Pi.add_apply, map_smul, smul_eq_mul]

end Retrieval

end Part

/- Retrieval.Degree -/
section Part

/-! # Binary degree and a single reduction step

We use the span of square-free monomials as the degree filtration. After replacing the
input by its masked version plus its mask, we express the high-degree terms using visible data.
Only the coefficients of sufficiently large error supports remain.
-/

namespace Retrieval

open Finset

abbrev Row (n : ℕ) := Bits n → ZMod 2
abbrev Measurements (n w : ℕ) := Fin n → Bits n →ₗ[ZMod 2] Bits w

def degree (n d : ℕ) : Submodule (ZMod 2) (Row n) :=
  Submodule.span (ZMod 2) {f | ∃ S : Finset (Fin n),
    S.card ≤ d ∧ f = fun y => ∏ i ∈ S, y i}

variable {n d b w : ℕ} {C : Measurements n w}

theorem degree_monomial (S : Finset (Fin n)) (h : S.card ≤ d) (c : ZMod 2) :
    (fun y : Bits n => (∏ i ∈ S, y i) * c) ∈ degree n d := by
  have hm : (fun y : Bits n => ∏ i ∈ S, y i) ∈ degree n d :=
    Submodule.subset_span ⟨S, h, rfl⟩
  have he : (fun y : Bits n => (∏ i ∈ S, y i) * c) =
      c • fun y : Bits n => ∏ i ∈ S, y i := by
    funext y
    exact mul_comm _ _
  rw [he]
  exact Submodule.smul_mem _ _ hm

theorem degree_masked (S : Finset (Fin n)) (h : S.card ≤ d) (x : Bits n) (c : ZMod 2) :
    (fun y => (∏ i ∈ S, (x i + y i)) * c) ∈ degree n d := by
  have he : (fun y : Bits n => (∏ i ∈ S, (x i + y i)) * c) =
      ∑ D ∈ S.powerset, (fun y : Bits n => (∏ i ∈ D, y i) * ((∏ i ∈ S \ D, x i) * c)) := by
    funext y
    rw [Finset.sum_apply]
    have hprod : ∏ i ∈ S, (x i + y i) = ∏ i ∈ S, (y i + x i) :=
      prod_congr rfl fun _ _ => add_comm _ _
    rw [hprod, prod_add, sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [he]
  exact Submodule.sum_mem _ (fun D hd =>
    degree_monomial D ((card_le_card (mem_powerset.mp hd)).trans h) _)

theorem degree_self (f : Row n) : f ∈ degree n n := by
  let c (x : Bits n) (i : Fin n) : ZMod 2 := 1 + x i
  have he : f = ∑ x, (fun y : Bits n => (∏ i, (c x i + y i)) * f x) := by
    funext y
    rw [Finset.sum_apply, sum_eq_single_of_mem y (mem_univ _)]
    · simp [c, add_assoc, CharTwo.add_self_eq_zero]
    · intro x _ hne
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra! h
        exact hne (funext h)
      have h : ∀ a b : ZMod 2, a ≠ b → 1 + a + b = 0 := by decide
      rw [prod_eq_zero (mem_univ i) (h _ _ hi), zero_mul]
  exact he.symm ▸ Submodule.sum_mem _ (fun x _ => degree_masked univ (by simp) (c x) (f x))

theorem degree_zero {f : Row n} (h : f ∈ degree n 0) (x y : Bits n) : f x = f y := by
  induction h using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨S, hs, rfl⟩ := hf
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
      simp
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

/-- A function of the masks and address can be removed up to degree b if there is a
function of the visible pair that cancels all higher-degree terms. -/
def Removable (C : Measurements n w) (b : ℕ) :
    Submodule (ZMod 2) (Mask n w → Row n) where
  carrier := {g | ∃ V : Mask n w → ZMod 2, ∀ ρ,
    (fun y => g ρ y + V (visible C y ρ)) ∈ degree n b}
  zero_mem' := ⟨0, fun _ => by
    simp only [Pi.zero_apply, add_zero]
    exact (degree n b).zero_mem⟩
  add_mem' := by
    rintro g h ⟨V, hv⟩ ⟨W, hw⟩
    refine ⟨V + W, fun ρ => ?_⟩
    have he : (fun y => (g + h) ρ y + (V + W) (visible C y ρ)) =
        (fun y => g ρ y + V (visible C y ρ)) + (fun y => h ρ y + W (visible C y ρ)) := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [he]
    exact Submodule.add_mem _ (hv _) (hw _)
  smul_mem' := by
    rintro c g ⟨V, hv⟩
    refine ⟨c • V, fun ρ => ?_⟩
    have he : (fun y => (c • g) ρ y + (c • V) (visible C y ρ)) =
        c • fun y => g ρ y + V (visible C y ρ) := by
      funext y
      simp [mul_add]
    rw [he]
    exact Submodule.smul_mem _ _ (hv _)

theorem removable_high {S D : Finset (Fin n)} (h : Cancels C S D (S.card - b - 1)) :
    (fun ρ : Mask n w => fun y : Bits n => (∏ j ∈ S, (ρ.1 j + y j)) * ∏ j ∈ D, ρ.1 j) ∈
      Removable C b := by
  obtain ⟨V, hv⟩ := h
  refine ⟨V, fun ρ => ?_⟩
  obtain ⟨δ, h₀, hδ, he⟩ := hv ρ
  let F (L : Finset (Fin n)) (y : Bits n) := (∏ j ∈ S \ L, (ρ.1 j + y j)) * δ L
  have hsum : (fun y : Bits n => (∏ j ∈ S, (ρ.1 j + y j)) * (∏ j ∈ D, ρ.1 j) +
      V (visible C y ρ)) = ∑ L ∈ S.powerset.erase ∅, F L := by
    funext y
    rw [Finset.sum_apply, he, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset S)),
      h₀, sdiff_empty, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [hsum]
  refine Submodule.sum_mem _ fun L hl => ?_
  obtain ⟨hne, hl⟩ := mem_erase.mp hl
  have hs := mem_powerset.mp hl
  by_cases hk : L.card ≤ S.card - b - 1
  · have hz : F L = 0 := by
      funext y; simp [F, hδ L hs (nonempty_iff_ne_empty.mpr hne) hk]
    rw [hz]; exact Submodule.zero_mem _
  · exact degree_masked _ (by rw [card_sdiff_of_subset hs]; omega) _ _

def Supports (C : Measurements n w) (d b : ℕ) : Prop :=
  ∀ S D : Finset (Fin n), S.card + D.card ≤ d → b < S.card → Cancels C S D (S.card - b - 1)

theorem removable_monomial (hs : Supports C d b) (M : Finset (Fin n)) (hm : M.card ≤ d) :
    (fun _ : Mask n w => fun y : Bits n => ∏ i ∈ M, y i) ∈ Removable C b := by
  let term (S : Finset (Fin n)) (ρ : Mask n w) (y : Bits n) :=
    (∏ j ∈ S, (ρ.1 j + y j)) * ∏ j ∈ M \ S, ρ.1 j
  have he : (fun _ : Mask n w => fun y : Bits n => ∏ i ∈ M, y i) =
      ∑ S ∈ M.powerset, term S := by
    funext ρ y
    rw [Finset.sum_apply, Finset.sum_apply]
    unfold term
    rw [← prod_add]
    exact prod_congr rfl fun j _ => by
      rw [add_comm (ρ.1 j), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [he]
  refine Submodule.sum_mem _ fun S hS => ?_
  by_cases hb : b < S.card
  · have hs' := mem_powerset.mp hS
    exact removable_high (hs S (M \ S) (by
      have := card_le_card hs'; rw [card_sdiff_of_subset hs']; omega) hb)
  · refine ⟨0, fun ρ => ?_⟩
    simp only [Pi.zero_apply, add_zero]
    exact degree_masked _ (le_of_not_gt hb) _ _

theorem step (hs : Supports C d b) {g : Row n} (hg : g ∈ degree n d) :
    ∃ V : Mask n w → ZMod 2, ∀ ρ,
      (fun y => g y + V (visible C y ρ)) ∈ degree n b := by
  suffices hh : (fun _ : Mask n w => g) ∈ Removable C b from hh
  induction hg using Submodule.span_induction with
  | mem g h =>
      obtain ⟨M, hm, rfl⟩ := h
      exact removable_monomial hs M hm
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => exact Submodule.smul_mem _ c ha

end Retrieval

end Part

/- Retrieval.Repeated -/
section Part

/-! # Repeating the uncompressed mask at small degrees

When the degree cap is small, every row may hold all the bits. In this case a detector
uses one auxiliary row per prescribed error, and no overhead is needed for interpolation.
-/

namespace Retrieval

open Finset

def repetition (J I : Type) (x : I → ZMod 2) : Grid J I (ZMod 2) := fun _ => x

namespace Repeated

variable {J I : Type} [DecidableEq J]

theorem clean [Fintype I] [Nonempty I] :
    Clean 1 (repetition J I) (Fintype.card I) := by
  classical
  have hr : Readable 1 0 (repetition J I) id := by
    intro i S hs
    obtain ⟨j, hj⟩ := card_pos.mp hs
    refine ⟨fun r X => if r = j then X r i else 0, ?_, ?_⟩
    · intro r _
      by_cases h : r = j
      · subst r
        simp only [↓reduceIte]
        exact Free.entry (mem_singleton_self j) _
      · simp [h]; exact Submodule.zero_mem _
    · intro x
      simp [repetition, hj]
  simpa using clean_from_bits Function.injective_id (fun x i => bit_cases (x i)) hr

theorem single {D U : Finset J} (hd : D ⊆ U) (hu : U.card = 2 * D.card)
    (a : J → Atom I 1) (c : J) (hc : ∀ j ∈ D, j = c) :
    ∃ P, Detector (repetition J I) D U a P := by
  rcases D.eq_empty_or_nonempty with hD | ⟨j, hj⟩
  · subst D
    have := card_eq_zero.mp (show U.card = 0 by simpa using hu)
    subst U
    exact ⟨_, Detector.empty _ _⟩
  have he : D = {c} := by
    ext i
    rw [mem_singleton]
    exact ⟨hc i, fun hi => by rw [hi, ← hc j hj]; exact hj⟩
  subst D
  simp only [card_singleton, mul_one] at hu
  have hcu := hd (mem_singleton_self _)
  have he' : (U.erase c).card = 1 := by rw [card_erase_of_mem hcu, hu]
  obtain ⟨j', hj'⟩ := card_pos.mp (show 0 < (U.erase c).card by omega)
  obtain ⟨hne, hjU⟩ := mem_erase.mp hj'
  let P (X : Grid J I (ZMod 2)) := readAtom (a c) (X c) + readAtom (a c) (X j')
  have hp : P ∈ Rows (ZMod 2) U (pins {c} a) := by
    exact Submodule.add_mem _ (Rows.atom hcu _ (fun _ => rfl))
      (Rows.atom hjU _ (fun h => (hne (mem_singleton.mp h)).elim))
  refine ⟨P, hd, hp, ?_, ?_⟩
  · intro x E
    simp [P, repetition, keep, hne, readAtom_add, rowMon, add_right_comm,
      CharTwo.add_self_eq_zero]
  · intro x E L hn
    rw [card_singleton]
    by_contra! h
    have hz := card_eq_zero.mp (show (L ∩ U).card = 0 by omega)
    have hL : ∀ i ∈ U, i ∉ L := by
      intro i hi h'
      have := mem_inter.mpr ⟨h', hi⟩
      rw [hz] at this
      exact notMem_empty _ this
    apply hn
    simp [P, repetition, keep, hL _ hcu, hL _ hjU, CharTwo.add_self_eq_zero]

theorem detects [Fintype J] : Detects 1 (repetition J I) 0 := by
  simpa using detectors_by_color (C := repetition J I) (l := 1) 0
    (fun j _ => j) (fun _ _ hd hu => single hd (by simpa using hu))

theorem recover [Fintype J] [Nonempty J] (S D : Finset J) {k : ℕ}
    (hs : 2 * k + D.card ≤ S.card) :
    (fun x : J → ZMod 2 => ∏ i ∈ D, x i) ∈ Recover 1 (repetition J J) S k := by
  rcases D.eq_empty_or_nonempty with hD | hD
  · subst D
    exact ⟨_, Rows.const 1, by intro γ E L _ _; simp⟩
  let _ : Nonempty D := ⟨⟨hD.choose, hD.choose_spec⟩⟩
  let G (x : D → ZMod 2) := ∏ d, x d
  let f (x : J → ZMod 2) (d : D) := x d
  have h : G ∈ Recover 1 (repetition J D) S k :=
    robust (fun b => by revert b; decide) clean detects (by simpa using hs) G
  have he : (fun x : J → ZMod 2 => ∏ i ∈ D, x i) = G ∘ f :=
    funext fun x => (prod_coe_sort D x).symm
  rw [he]
  refine Recover.mix h f univ (fun _ i j => if i = j then 1 else 0)
    (fun j : D => j.val) ?_
  intro x
  funext j i
  simp [repetition, mix, f]

end Repeated

end Retrieval

end Part

/- Retrieval.Step -/
section Part

/-! # Choosing the measurements at each degree

At a large degree cap d we evaluate polynomials over an extension of degree l. This
uses one field element per block of ⌊d/l³⌋ input bits. For smaller caps we transmit
the uncompressed mask and halve the degree without rounding up.
-/

namespace Retrieval

open Finset

def reduce (l d : ℕ) : ℕ :=
  if l ^ 3 ≤ d then d / 2 + 4 * (d / l) else d / 2

def widthAt (n l d : ℕ) : ℕ :=
  if l ^ 3 ≤ d then (n / (d / l ^ 3) + 1) * l else n

theorem projected_available {n l d : ℕ} (hl : 1 ≤ l) (hn : n ≤ 2 ^ l) (hd : l ^ 3 ≤ d) :
    ∃ C : Measurements n ((n / (d / l ^ 3) + 1) * l), Supports C d (d / 2 + 4 * (d / l)) := by
  let _ : NeZero l := ⟨by omega⟩
  let K := GaloisField 2 l
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2 ^ l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 l (by omega)
  have cycle (x : K) : x ^ (2 ^ l) = x := by rw [← hc]; exact FiniteField.pow_card x
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card K by simpa [hc] using hn)
  let t := d / l ^ 3
  let e : (Fin (n / t + 1) → K) ≃ₗ[ZMod 2] Bits ((n / t + 1) * l) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi_fintype, Module.finrank_fin_fun]
      simp [K, GaloisField.finrank 2 (show l ≠ 0 by omega)])
  let C : Measurements n ((n / t + 1) * l) :=
    fun j => e.toLinearMap.comp (Raw.measure t z j)
  refine ⟨C, fun S D hm hb => ?_⟩
  exact cancels_of_recover C (encode (Raw.poly K t) z) e (fun _ _ => rfl) S D
    (Raw.recover z.injective cycle hd S D (by omega) (by omega))

theorem repeated_available (n d : ℕ) :
    ∃ C : Measurements n n, Supports C d (d / 2) := by
  let C : Measurements n n := fun _ => LinearMap.id
  refine ⟨C, fun S D hm hb => ?_⟩
  have : S.card ≤ n := by simpa using card_le_univ S
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact cancels_of_recover C (repetition (Fin n) (Fin n)) (LinearEquiv.refl _ _)
    (fun _ _ => rfl) S D (Repeated.recover S D (by omega))

theorem available {n l : ℕ} (hl : 1 ≤ l) (hn : n ≤ 2 ^ l) (d : ℕ) :
    ∃ C : Measurements n (widthAt n l d), Supports C d (reduce l d) := by
  unfold widthAt reduce
  by_cases h : l ^ 3 ≤ d
  · rw [if_pos h, if_pos h]
    exact projected_available hl hn h
  · rw [if_neg h, if_neg h]
    exact repeated_available n d

end Retrieval

end Part

/- Retrieval.Schedule -/
section Part

/-! # The chain length and width

Choose the extension degree proportional to the logarithm of the address length. The
relative overhead per step is then small enough for all the steps together to cost at
most one extra halving. We prove the estimate over natural numbers by a linear weight
that decreases at each step.
-/

namespace Retrieval.Schedule

noncomputable def cap (n l : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => reduce l (cap n l j)

def rounds (n : ℕ) : ℕ := Nat.log 2 (n + 1) + 1

def extDegree (n : ℕ) : ℕ := 16 * rounds n

def widthConst : ℕ := 2 * 32 ^ 4

variable {n l d j r : ℕ}

theorem reduce_lower (l d : ℕ) : d / 2 ≤ reduce l d := by
  unfold reduce; split <;> omega

theorem reduce_upper (l d : ℕ) : 2 * l * reduce l d ≤ (l + 8) * d := by
  have hh := Nat.mul_le_mul_left l (Nat.mul_div_le d 2)
  have he := Nat.mul_div_le d l
  unfold reduce
  split <;> nlinarith

theorem cap_lower (n l j : ℕ) : n < (cap n l j + 1) * 2 ^ j := by
  induction j with
  | zero => simp [cap]
  | succ j ih =>
      have : cap n l j + 1 ≤ (reduce l (cap n l j) + 1) * 2 := by
        have := reduce_lower l (cap n l j)
        omega
      rw [cap, pow_succ, mul_comm (2 ^ j), ← mul_assoc]
      exact ih.trans_le (Nat.mul_le_mul_right _ this)

theorem width_bound (hl : 1 ≤ l) (hd : n < (d + 1) * 2 ^ j) :
    widthAt n l d ≤ 2 * 2 ^ j * l ^ 4 := by
  unfold widthAt
  split
  next h =>
    let t := d / l ^ 3
    have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using h)
    have h₁ : d + 1 ≤ (2 * t) * l ^ 3 := by
      have hh : d + 1 ≤ (t + 1) * l ^ 3 :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < l ^ 3)).mp (Nat.lt_succ_self _)
      exact hh.trans (Nat.mul_le_mul_right _ (by omega))
    have h₂ : n / t + 1 ≤ 2 * 2 ^ j * l ^ 3 := by
      apply (Nat.div_lt_iff_lt_mul ht).mpr
      exact hd.trans_le ((Nat.mul_le_mul_right _ h₁).trans (le_of_eq (by ring)))
    exact (Nat.mul_le_mul_right _ h₂).trans (le_of_eq (by ring))
  next h =>
    have h₁ : d + 1 ≤ l ^ 4 := by
      rw [pow_succ]
      exact (lt_of_not_ge h).trans_le (Nat.le_mul_of_pos_right _ hl)
    exact hd.le.trans ((Nat.mul_le_mul_right _ h₁).trans (by nlinarith))

theorem cap_upper (n r j : ℕ) (hj : j ≤ r) :
    (2 * r - j) * 2 ^ j * cap n (16 * r) j ≤ 2 * r * n := by
  induction j with
  | zero => simp [cap]
  | succ j ih =>
      let l := 16 * r
      let d := cap n l j
      let a := 2 * r - (j + 1)
      have hl : 0 < l := by unfold l; omega
      have ha : a * (l + 8) ≤ (2 * r - j) * l := by
        have hu : a + 1 = 2 * r - j := by unfold a; omega
        rw [← hu, add_mul, mul_add]
        unfold a l
        omega
      apply Nat.le_of_mul_le_mul_left _ hl
      rw [cap, pow_succ]
      calc
        _ = a * 2 ^ j * (2 * l * reduce l d) := by change l * (a * _ * reduce l d) = _; ring
        _ ≤ a * 2 ^ j * ((l + 8) * d) := Nat.mul_le_mul_left _ (reduce_upper l d)
        _ = a * (l + 8) * (2 ^ j * d) := by ring
        _ ≤ (2 * r - j) * l * (2 ^ j * d) := Nat.mul_le_mul_right _ ha
        _ = l * ((2 * r - j) * 2 ^ j * d) := by ring
        _ ≤ l * (2 * r * n) := Nat.mul_le_mul_left _ (ih (by omega))

theorem rounds_pos (n : ℕ) : 1 ≤ rounds n := Nat.succ_pos _

theorem field_large (n : ℕ) : n < 2 ^ rounds n :=
  lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1))

theorem last_cap (n : ℕ) : cap n (extDegree n) (rounds n + 1) = 0 := by
  let r := rounds n
  have hr : 1 ≤ r := rounds_pos n
  have hh := cap_upper n r r le_rfl
  rw [show 2 * r - r = r by omega, mul_assoc] at hh
  have hd : 2 ^ r * cap n (16 * r) r ≤ 2 * n :=
    Nat.le_of_mul_le_mul_left (hh.trans (le_of_eq (by ring))) hr
  have h₁ : cap n (16 * r) r < 2 := by
    have := field_large n
    exact lt_of_mul_lt_mul_left (hd.trans_lt (by unfold r; omega)) (Nat.zero_le _)
  have h₂ : 2 ≤ (16 * r) ^ 3 :=
    le_trans (by omega : 2 ≤ 16 * r) (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  change reduce (16 * r) (cap n (16 * r) r) = 0
  unfold reduce
  rw [if_neg (by omega)]
  omega

theorem extDegree_pos (n : ℕ) : 1 ≤ extDegree n := by
  unfold extDegree
  have := rounds_pos n
  omega

theorem extDegree_large (n : ℕ) : n ≤ 2 ^ extDegree n :=
  (field_large n).le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)))

theorem width (n j : ℕ) :
    widthAt n (extDegree n) (cap n (extDegree n) j) ≤
      widthConst * 2 ^ j * Nat.log 2 (n + 2) ^ 4 := by
  have h : extDegree n ≤ 32 * Nat.log 2 (n + 2) := by
    have hh := Nat.log_mono_right (b := 2) (show n + 1 ≤ n + 2 by omega)
    have hp := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n + 2 by omega)
    unfold extDegree rounds
    omega
  refine (width_bound (extDegree_pos n) (cap_lower n _ j)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)).trans ?_
  unfold widthConst
  exact le_of_eq (by ring)

end Retrieval.Schedule

end Part

/- Retrieval.Chain -/
section Part

/-! # Retrieval by telescoping the degree reductions

The answer at stage j is a function of its visible block and the residual computed
from earlier raw blocks. When the degree reaches zero, the next answer gives the
constant residual. Any remaining roles return zero.
-/

namespace Retrieval

open Finset

namespace Build

variable {n m c : ℕ} {w : ℕ → ℕ}

noncomputable def answer {a : ℕ} (C : Measurements n a) (b : ℕ) (g : Row n) :
    Mask n a → ZMod 2 := by
  classical
  exact if h : ∃ V : Mask n a → ZMod 2, ∀ ρ,
    (fun y => g y + V (visible C y ρ)) ∈ degree n b then h.choose else 0

theorem answer_degree {a b d : ℕ} {C : Measurements n a} (hs : Supports C d b)
    {g : Row n} (hg : g ∈ degree n d) (ρ : Mask n a) :
    (fun y => g y + answer C b g (visible C y ρ)) ∈ degree n b := by
  have h := step hs hg
  rw [answer, dif_pos h]
  exact h.choose_spec ρ

variable (C : (j : ℕ) → Measurements n (w j)) (d : ℕ → ℕ)

noncomputable def residual (f : Row n) (ρ : Tape n w) : ℕ → Row n
  | 0 => f
  | j + 1 => fun y =>
    residual f ρ j y + answer (C j) (d (j + 1)) (residual f ρ j) (visible (C j) y (ρ j))

theorem residual_degree (h₀ : d 0 = n) (hs : ∀ j, Supports (C j) (d j) (d (j + 1)))
    (f : Row n) (ρ : Tape n w) (j : ℕ) : residual C d f ρ j ∈ degree n (d j) := by
  induction j with
  | zero => rw [residual, h₀]; exact degree_self f
  | succ j ih => rw [residual]; exact answer_degree (hs j) ih (ρ j)

theorem residual_eq (f : Row n) {ρ ρ' : Tape n w} {j : ℕ} (h : ∀ i < j, ρ i = ρ' i) :
    residual C d f ρ j = residual C d f ρ' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [residual, residual, ih (fun i hi => h i (by omega)), h j (by omega)]

variable (last : ℕ)

noncomputable def output (f : Row n) (j : ℕ) (ρ : Tape n w) : ZMod 2 :=
  if j < last then answer (C j) (d (j + 1)) (residual C d f ρ j) (ρ j)
  else if j = last then residual C d f ρ j 0 else 0

theorem output_eq (f : Row n) (j : ℕ) (ρ ρ' : Tape n w) (h : ∀ i ≤ j, ρ i = ρ' i) :
    output C d last f j ρ = output C d last f j ρ' := by
  unfold output
  rw [residual_eq C d f (fun i hi => h i hi.le), h j le_rfl]

theorem output_at (f : Row n) (y : Bits n) (ρ : Tape n w) (j : ℕ) :
    output C d last f j (Function.update ρ j (visible (C j) y (ρ j))) =
      if j < last then answer (C j) (d (j + 1)) (residual C d f ρ j) (visible (C j) y (ρ j))
      else if j = last then residual C d f ρ j 0 else 0 := by
  unfold output
  rw [residual_eq C d f (ρ' := ρ) (j := j) (fun i hi => Function.update_of_ne hi.ne _ _),
    Function.update_self]

theorem output_sum (h₀ : d 0 = n) (hs : ∀ j, Supports (C j) (d j) (d (j + 1)))
    (hl : d last = 0) (hm : last + 1 ≤ m) (f : Row n) (y : Bits n) (ρ : Tape n w) :
    (∑ j ∈ range m, output C d last f j (Function.update ρ j (visible (C j) y (ρ j)))) =
      f y := by
  let a (j : ℕ) := output C d last f j (Function.update ρ j (visible (C j) y (ρ j)))
  have partial_sum (j : ℕ) (hj : j ≤ last) :
      (∑ i ∈ range j, a i) + residual C d f ρ j y = f y := by
    induction j with
    | zero => simp [residual]
    | succ j ih =>
        rw [sum_range_succ, residual]
        change (∑ i ∈ range j, a i) + output C d last f j _ + _ = _
        rw [output_at, if_pos (show j < last by omega), add_assoc, add_left_comm
          (answer _ _ _ _), CharTwo.add_self_eq_zero, add_zero]
        exact ih (by omega)
  have hc := residual_degree C d h₀ hs f ρ last
  rw [hl] at hc
  change (∑ j ∈ range m, a j) = f y
  have hz : ∀ i ∈ range m, i ∉ range (last + 1) → a i = 0 := by
    intro i _ hi
    have := mt mem_range.mpr hi
    unfold a
    rw [output_at, if_neg (by omega), if_neg (by omega)]
  rw [← sum_subset (range_mono hm) hz, sum_range_succ]
  change (∑ j ∈ range last, a j) + output C d last f last _ = _
  rw [output_at, if_neg (Nat.lt_irrefl _), if_pos rfl, degree_zero hc 0 y]
  exact partial_sum last le_rfl

theorem assemble (h₀ : d 0 = n) (hs : ∀ j, Supports (C j) (d j) (d (j + 1)))
    (hl : d last = 0) (hm : last + 1 ≤ m)
    (hw : ∀ j, w j ≤ c * 2 ^ j * Nat.log 2 (n + 2) ^ 4) :
    Nonempty (Chain n m c) :=
  ⟨{ w := w
     C := C
     A := output C d last
     width := hw
     «prefix» := output_eq C d last
     sum := output_sum C d last h₀ hs hl hm }⟩

end Build

open Schedule

theorem chain (n m : ℕ) (hm : Nat.log 2 (n + 1) + 3 ≤ m) :
    Nonempty (Chain n m widthConst) := by
  let l := extDegree n
  let d := cap n l
  let w (j : ℕ) := widthAt n l (d j)
  have hs (j : ℕ) : ∃ C : Measurements n (w j), Supports C (d j) (d (j + 1)) :=
    available (extDegree_pos n) (extDegree_large n) (d j)
  choose C hC using hs
  exact Build.assemble C d (rounds n + 1) rfl hC (last_cap n) hm (width n)

theorem short_chain :
    ∃ c : ℕ, ∀ n m, Nat.log 2 (n + 1) + 3 ≤ m → Nonempty (Chain n m c) :=
  ⟨widthConst, chain⟩

theorem exists_chain :
    ∃ c : ℕ, ∀ n m, Nat.log 2 (n + 1) + c ≤ m → Nonempty (Chain n m c) := by
  refine ⟨widthConst, fun n m hm => chain n m ?_⟩
  have : 3 ≤ widthConst := by decide
  omega

end Retrieval

end Part

/- Exact.Code -/
section Part

/-!
# Sharing a bit among independent copies

A codeword of length `l` is a function of one secret bit and `k` uniform
bits. Codewords for different secrets differ in at least a tenth of the
positions, so the secret survives errors in fewer than a twentieth of
the positions. Every set of at most a tenth of the positions has the
same law for both secrets. A uniform matrix and a uniform shift give
such a code with positive probability. The proof counts the pairs that
violate one of the two properties.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

/-- A code of length `l` with `k` uniform bits. -/
structure GoodCode (l k : ℕ) where
  enc : Bit → (Fin k → Bit) → (Fin l → Bit)
  far : ∀ u u', l ≤ 10 * hammingDist (enc 0 u) (enc 1 u')
  hidden : ∀ S : Finset (Fin l), 10 * S.card ≤ l →
    ∃ φ : (Fin k → Bit) ≃ (Fin k → Bit), ∀ u, ∀ i ∈ S, enc 1 (φ u) i = enc 0 u i

namespace Code

/-- The words of length `l` with at most `t` ones. -/
def light (l t : ℕ) : Finset (Fin l → Bit) := univ.filter fun c => hammingNorm c ≤ t

theorem zeros_add_norm {l : ℕ} (c : Fin l → Bit) :
    (univ.filter fun i => c i = 0).card + hammingNorm c = l := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin l)))
    (fun i => c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The weight of a word is `9` to the number of its zeros. -/
def weight {l : ℕ} (c : Fin l → Bit) : ℕ := ∏ i, if c i = 0 then 9 else 1

theorem sum_weight (l : ℕ) : ∑ c : Fin l → Bit, weight c = 10 ^ l := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin l) (b : Bit) => (if b = 0 then 9 else 1 : ℕ))]
  have h2 : ∑ b : Bit, (if b = 0 then 9 else 1 : ℕ) = 10 := by decide
  simp [h2]

theorem weight_eq {l : ℕ} (c : Fin l → Bit) :
    weight c = 9 ^ (univ.filter fun i => c i = 0).card := by
  unfold weight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The weights of all words add up to `10 ^ l`, and a word
with at most `t` ones has weight at least `9 ^ (l - t)`. -/
theorem card_light_mul {l t : ℕ} : (light l t).card * 9 ^ (l - t) ≤ 10 ^ l := by
  calc (light l t).card * 9 ^ (l - t) = ∑ _c ∈ light l t, 9 ^ (l - t) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ light l t, weight c := by
        apply Finset.sum_le_sum
        intro c hc
        rw [weight_eq]
        apply Nat.pow_le_pow_right (by norm_num)
        have hz := zeros_add_norm c
        have hn : hammingNorm c ≤ t := (Finset.mem_filter.mp hc).2
        omega
    _ ≤ ∑ c : Fin l → Bit, weight c := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 10 ^ l := sum_weight l

private theorem pow_split {x y s : ℕ} (hb : x ≤ y) (h4 : 2 * x ^ 4 ≤ y ^ 4) :
    2 * (x ^ s * x ^ 4) ≤ y ^ s * y ^ 4 := by
  have hs : x ^ s ≤ y ^ s := Nat.pow_le_pow_left hb s
  calc 2 * (x ^ s * x ^ 4) = x ^ s * (2 * x ^ 4) := by ring
    _ ≤ y ^ s * y ^ 4 := Nat.mul_le_mul hs h4

/-- For `t ≥ 4`, twice the number of words of length `10 t` with at most `t`
ones is at most `2 ^ (5 t)`. -/
theorem two_mul_card_light {t : ℕ} (ht : 4 ≤ t) :
    2 * (light (10 * t) t).card ≤ 2 ^ (5 * t) := by
  have h := card_light_mul (l := 10 * t) (t := t)
  have h9 : 10 * t - t = 9 * t := by omega
  rw [h9] at h
  have hnum : 2 * 10 ^ (10 * t) ≤ 2 ^ (5 * t) * 9 ^ (9 * t) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    have e1 : 10 ^ (10 * (s + 4)) = (10 ^ 10) ^ s * (10 ^ 10) ^ 4 := by
      rw [← pow_add, ← pow_mul]
    have e2 : 2 ^ (5 * (s + 4)) * 9 ^ (9 * (s + 4)) =
        (2 ^ 5 * 9 ^ 9) ^ s * (2 ^ 5 * 9 ^ 9) ^ 4 := by
      rw [← pow_add, mul_pow, ← pow_mul, ← pow_mul]
    rw [e1, e2]
    exact pow_split (by norm_num) (by norm_num)
  have hpos : 0 < 9 ^ (9 * t) := by positivity
  have hmul : 2 * (light (10 * t) t).card * 9 ^ (9 * t) ≤ 2 ^ (5 * t) * 9 ^ (9 * t) := by
    calc 2 * (light (10 * t) t).card * 9 ^ (9 * t)
        = 2 * ((light (10 * t) t).card * 9 ^ (9 * t)) := by ring
      _ ≤ 2 * 10 ^ (10 * t) := Nat.mul_le_mul_left 2 h
      _ ≤ _ := hnum
  exact Nat.le_of_mul_le_mul_right hmul hpos

abbrev Mat (l k : ℕ) := Matrix (Fin l) (Fin k) Bit

/-- A nonzero combination of the rows vanishes for one matrix in `2 ^ k`. -/
theorem card_vecMul_zero {l k : ℕ} (a : Fin l → Bit) (ha : a ≠ 0) :
    count (fun G : Mat l k => Matrix.vecMul a G) 0 * 2 ^ k = Nat.card (Mat l k) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have key : ∀ x : Bit, x ≠ 0 → x = 1 := by decide
  have hi1 : a i₀ = 1 := key _ hi₀
  let E (b : Fin k → Bit) : Mat l k := Matrix.of fun i j => if i = i₀ then b j else 0
  have hE (b : Fin k → Bit) : Matrix.vecMul a (E b) = b := by
    funext j
    change ∑ i, a i * (if i = i₀ then b j else 0) = b j
    rw [Finset.sum_eq_single i₀]
    · simp [hi1]
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  have hfib (b : Fin k → Bit) : count (fun G : Mat l k => Matrix.vecMul a G) b =
      count (fun G : Mat l k => Matrix.vecMul a G) 0 := by
    symm
    apply Nat.card_congr
    refine (Equiv.addRight (E b)).subtypeEquiv fun G => ?_
    change Matrix.vecMul a G = 0 ↔ Matrix.vecMul a (G + E b) = b
    rw [Matrix.vecMul_add, hE]
    constructor
    · intro h
      rw [h, zero_add]
    · intro h
      exact add_right_cancel (h.trans (zero_add b).symm)
  have htot := total_count (fun G : Mat l k => Matrix.vecMul a G)
  rw [← htot, Finset.sum_congr rfl (fun b _ => hfib b), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]

/-- The matrix and the shift give a code with the two properties. -/
def Good (t : ℕ) (ω : Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) : Prop :=
  (∀ w : Fin (5 * t) → Bit, t < hammingNorm (ω.1.mulVec w + ω.2)) ∧
  (∀ a : Fin (10 * t) → Bit, a ≠ 0 → hammingNorm a ≤ t → Matrix.vecMul a ω.1 ≠ 0)

theorem exists_good {t : ℕ} (ht : 4 ≤ t) : ∃ ω, Good t ω := by
  by_contra hno
  push Not at hno
  obtain ⟨V, hVdef⟩ : ∃ V, V = (light (10 * t) t).card := ⟨_, rfl⟩
  have hV : 2 * V ≤ 2 ^ (5 * t) := hVdef ▸ two_mul_card_light ht
  have hV1 : 1 ≤ V := hVdef ▸ Finset.card_pos.mpr ⟨0, by simp [light]⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = Fintype.card (Mat (10 * t) (5 * t)) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hMdef ▸ Fintype.card_pos
  let bad₁ (w : Fin (5 * t) → Bit) : Finset (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) :=
    univ.filter fun ω => hammingNorm (ω.1.mulVec w + ω.2) ≤ t
  let bad₂ (a : Fin (10 * t) → Bit) : Finset (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) :=
    univ.filter fun ω => Matrix.vecMul a ω.1 = 0
  have hcover : (univ : Finset (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit))) ⊆
      univ.biUnion bad₁ ∪ ((light (10 * t) t).erase 0).biUnion bad₂ := by
    intro ω _
    have hω := hno ω
    unfold Good at hω
    rw [not_and_or] at hω
    rcases hω with h | h
    · push Not at h
      obtain ⟨w, hw⟩ := h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, mem_univ _, by simp [bad₁, hw]⟩)
    · push Not at h
      obtain ⟨a, ha0, hat, haG⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨a, by simp [light, ha0, hat], by simp [bad₂, haG]⟩)
  have h1 : ∀ w, (bad₁ w).card = M * V := by
    intro w
    have hbij : (bad₁ w).card =
        ((univ : Finset (Mat (10 * t) (5 * t))) ×ˢ light (10 * t) t).card := by
      refine Finset.card_bij (fun ω _ => (ω.1, ω.1.mulVec w + ω.2)) ?_ ?_ ?_
      · intro ω hω
        simp only [bad₁, mem_filter, mem_univ, true_and] at hω
        simp [light, hω]
      · rintro ⟨G, v⟩ _ ⟨G', v'⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        exact Prod.ext rfl (add_left_cancel h2)
      · rintro ⟨G, c⟩ hc
        simp only [mem_product, mem_univ, true_and, light, mem_filter] at hc
        refine ⟨(G, c - G.mulVec w), ?_, ?_⟩
        · simp [bad₁, hc]
        · simp
    rw [hbij, Finset.card_product, Finset.card_univ, hMdef, hVdef]
  have h2 : ∀ a ∈ (light (10 * t) t).erase 0,
      (bad₂ a).card * 2 ^ (5 * t) = M * 2 ^ (10 * t) := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    have hprod : bad₂ a = (univ.filter fun G : Mat (10 * t) (5 * t) => Matrix.vecMul a G = 0) ×ˢ
        (univ : Finset (Fin (10 * t) → Bit)) := by
      ext ⟨G, v⟩
      simp [bad₂]
    have hz := card_vecMul_zero (k := 5 * t) a ha0
    have hcount : count (fun G : Mat (10 * t) (5 * t) => Matrix.vecMul a G) 0 =
        (univ.filter fun G : Mat (10 * t) (5 * t) => Matrix.vecMul a G = 0).card := by
      simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc : Fintype.card (Fin (10 * t) → Bit) = 2 ^ (10 * t) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Nat.card_eq_fintype_card, ← hMdef] at hz
    rw [hprod, Finset.card_product, Finset.card_univ, ← hcount, hc, ← hz]
    ring
  have hΩ : Fintype.card (Mat (10 * t) (5 * t) × (Fin (10 * t) → Bit)) = M * 2 ^ (10 * t) := by
    rw [Fintype.card_prod, ← hMdef, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hle := Finset.card_le_card hcover
  rw [Finset.card_univ, hΩ] at hle
  have hle2 := hle.trans (Finset.card_union_le _ _)
  have hs1 : (univ.biUnion bad₁).card ≤ 2 ^ (5 * t) * (M * V) := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hs2 : (((light (10 * t) t).erase 0).biUnion bad₂).card * 2 ^ (5 * t) ≤
      (V - 1) * (M * 2 ^ (10 * t)) := by
    refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (by simp [light]), hVdef]
  have hPP : 2 ^ (10 * t) = 2 ^ (5 * t) * 2 ^ (5 * t) := by
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (5 * t) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = M * 2 ^ (10 * t) := ⟨_, rfl⟩
  rw [← hP] at hV hs1 hs2 hPP
  rw [← hW] at hle2 hs2
  have hW1 : 1 ≤ W := by
    rw [hW]
    exact Nat.mul_pos hM1 (by positivity)
  have hmain : W * P ≤ W * V + (V - 1) * W := by
    calc W * P ≤ ((univ.biUnion bad₁).card +
          (((light (10 * t) t).erase 0).biUnion bad₂).card) * P := Nat.mul_le_mul_right P hle2
      _ = (univ.biUnion bad₁).card * P + (((light (10 * t) t).erase 0).biUnion bad₂).card * P := by
          ring
      _ ≤ P * (M * V) * P + (V - 1) * W := Nat.add_le_add (Nat.mul_le_mul_right P hs1) hs2
      _ = W * V + (V - 1) * W := by
          rw [hW, hPP]
          ring
  have hx : (V - 1) * W = W * V - W := by
    rw [Nat.sub_mul, one_mul, mul_comm]
  have h2x : W * (2 * V) ≤ W * P := Nat.mul_le_mul_left W hV
  have hxW : W ≤ W * V := Nat.le_mul_of_pos_right W hV1
  have e2 : W * (2 * V) = 2 * (W * V) := by ring
  omega

/-- For `t ≥ 4` there is a code of length `10 t` with `5 t` uniform bits. -/
theorem exists_code {t : ℕ} (ht : 4 ≤ t) : Nonempty (GoodCode (10 * t) (5 * t)) := by
  obtain ⟨⟨G, v⟩, hfar, hdual⟩ := exists_good ht
  refine ⟨{ enc := fun s u i => G.mulVec u i + s * v i, far := ?_, hidden := ?_ }⟩
  · intro u u'
    have h := hfar (u + u')
    have hd : hammingDist (fun i => G.mulVec u i + 0 * v i) (fun i => G.mulVec u' i + 1 * v i) =
        hammingNorm (G.mulVec (u + u') + v) := by
      rw [hammingDist_eq_hammingNorm]
      congr 1
      funext i
      change -(G.mulVec u i + 0 * v i) + (G.mulVec u' i + 1 * v i) = (G.mulVec (u + u') + v) i
      rw [Matrix.mulVec_add, CharTwo.neg_eq]
      simp only [Pi.add_apply]
      ring
    rw [hd]
    change t < hammingNorm (G.mulVec (u + u') + v) at h
    omega
  · intro S hS
    have hSt : S.card ≤ t := by omega
    let A : Matrix S (Fin (5 * t)) Bit := G.submatrix (fun i : S => (i : Fin (10 * t))) id
    have hinj : Function.Injective A.vecMul := by
      intro c c' hcc
      by_contra hne
      have hd0 : c - c' ≠ 0 := fun h => hne (sub_eq_zero.mp h)
      have hcc' : Matrix.vecMul c A = Matrix.vecMul c' A := hcc
      have hdA : Matrix.vecMul (c - c') A = 0 := by
        rw [Matrix.sub_vecMul, hcc', sub_self]
      let a : Fin (10 * t) → Bit := fun i => if h : i ∈ S then (c - c') ⟨i, h⟩ else 0
      have ha0 : a ≠ 0 := by
        intro h
        apply hd0
        funext i
        have := congrFun h i.1
        simpa [a, i.2] using this
      have hnorm : hammingNorm a ≤ t := by
        refine le_trans ?_ hSt
        unfold hammingNorm
        apply Finset.card_le_card
        intro i hi
        by_contra hiS
        simp [a, hiS] at hi
      have haG : Matrix.vecMul a G = 0 := by
        funext j
        have hj : ∑ i : S, (c - c') i * A i j = 0 := congrFun hdA j
        change ∑ i, a i * G i j = 0
        calc ∑ i, a i * G i j = ∑ i ∈ S, a i * G i j :=
              (Finset.sum_subset (Finset.subset_univ S) (f := fun i => a i * G i j)
                (fun i _ hi => by simp [a, hi])).symm
          _ = ∑ i : S, a i * G i j := (Finset.sum_coe_sort S (fun i => a i * G i j)).symm
          _ = ∑ i : S, (c - c') i * A i j := by
              apply Finset.sum_congr rfl
              intro i _
              simp [a, A, i.2]
          _ = 0 := hj
      exact hdual a ha0 hnorm haG
    have hsurj : Function.Surjective A.mulVec := by
      have hrank := (Matrix.vecMul_injective_iff.mp hinj).rank_matrix
      rw [Matrix.rank, ← Module.finrank_pi (ZMod 2)] at hrank
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrank)
    obtain ⟨uS, huS⟩ := hsurj (fun i : S => v i)
    refine ⟨Equiv.addRight uS, fun u i hi => ?_⟩
    have hi' : G.mulVec uS i = v i := congrFun huS ⟨i, hi⟩
    change G.mulVec (u + uS) i + 1 * v i = G.mulVec u i + 0 * v i
    rw [Matrix.mulVec_add, Pi.add_apply, hi', one_mul, zero_mul, add_zero, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

end Code
end CDS.Compiler

end

end Part

/- Exact.Mixture -/
section Part

/-!
# Privacy of coded products

For each coordinate split the two distributions into a common part
and two remainders. Averaging over the code coins cancels all terms
involving remainders in at most one tenth of the coordinates.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

variable {l k : ℕ}

theorem prod_split (S : Finset (Fin l)) (a b : Fin l → ℝ) :
    (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i = ∏ i, if i ∈ S then a i else b i := by
  rw [← Finset.prod_mul_prod_compl S (fun i => if i ∈ S then a i else b i)]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
  · exact Finset.prod_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])

/-- At position `i` each of the two laws on `O` consists of a common part
`m i` and an excess `e i b` of total weight at most `1 / 50`. The product
of the laws along a codeword expands over the sets `S` of positions that take
the excess. On a small set the two codeword laws agree, so only large sets
contribute, and their total weight is small. -/
theorem code_mix_core {O : Type} [Fintype O] {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q)
    (m : Fin l → O → ℝ) (e : Fin l → Bit → O → ℝ)
    (hm0 : ∀ i o, 0 ≤ m i o) (he0 : ∀ i b o, 0 ≤ e i b o)
    (hm1 : ∀ i, ∑ o, m i o ≤ 1) (he1 : ∀ i b, ∑ o, e i b o ≤ 1 / 50) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, (e i (c.enc 0 u i) (z i) + m i (z i)) -
      𝔼 u, ∏ i, (e i (c.enc 1 u i) (z i) + m i (z i))| ≤ 2 / 2 ^ q := by
  have hexp : ∀ (s : Bit) (z : Fin l → O), 𝔼 u, ∏ i, (e i (c.enc s u i) (z i) + m i (z i)) =
      ∑ S : Finset (Fin l), (𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) := by
    intro s z
    calc 𝔼 u, ∏ i, (e i (c.enc s u i) (z i) + m i (z i))
        = 𝔼 u, ∑ S : Finset (Fin l), (∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) := by
          apply Finset.expect_congr rfl
          intro u _
          exact Fintype.prod_add _ _
      _ = ∑ S : Finset (Fin l), 𝔼 u, (∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) :=
          Finset.expect_sum_comm _ _ _
      _ = _ := by
          apply Finset.sum_congr rfl
          intro S _
          exact (Finset.expect_mul _ _ _).symm
  have hsmall : ∀ (S : Finset (Fin l)) (z : Fin l → O), 10 * S.card ≤ l →
      𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i) = 𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i) := by
    intro S z hS
    obtain ⟨φ, hφ⟩ := c.hidden S hS
    apply Fintype.expect_equiv φ
    intro u
    apply Finset.prod_congr rfl
    intro i hi
    rw [hφ u i hi]
  have hT0 : ∀ (s : Bit) (S : Finset (Fin l)) (z : Fin l → O),
      0 ≤ 𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i) := fun s S z =>
    Finset.expect_nonneg fun u _ => Finset.prod_nonneg fun i _ => he0 _ _ _
  have hM0 : ∀ (S : Finset (Fin l)) (z : Fin l → O), 0 ≤ ∏ i ∈ Sᶜ, m i (z i) := fun S z =>
    Finset.prod_nonneg fun i _ => hm0 _ _
  have hS : ∀ (s : Bit) (S : Finset (Fin l)),
      ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) ≤
        (1 / 50) ^ S.card := by
    intro s S
    calc ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc s u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i)
        = ∑ z : Fin l → O, 𝔼 u, ∏ i, (if i ∈ S then e i (c.enc s u i) (z i) else m i (z i)) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.expect_mul]
          apply Finset.expect_congr rfl
          intro u _
          exact prod_split S _ _
      _ = 𝔼 u, ∑ z : Fin l → O, ∏ i, (if i ∈ S then e i (c.enc s u i) (z i) else m i (z i)) :=
          (Finset.expect_sum_comm _ _ _).symm
      _ = 𝔼 u, ∏ i, ∑ o, (if i ∈ S then e i (c.enc s u i) o else m i o) := by
          apply Finset.expect_congr rfl
          intro u _
          exact (Fintype.prod_sum (fun i o => if i ∈ S then e i (c.enc s u i) o else m i o)).symm
      _ ≤ 𝔼 _u : Fin k → Bit, ∏ i : Fin l, (if i ∈ S then (1 / 50 : ℝ) else 1) := by
          apply Finset.expect_le_expect
          intro u _
          apply Finset.prod_le_prod
          · intro i _
            apply Finset.sum_nonneg
            intro o _
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              exact he0 _ _ _
            · simp only [hi, ↓reduceIte]
              exact hm0 _ _
          · intro i _
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]
              exact he1 _ _
            · simp only [hi, ↓reduceIte]
              exact hm1 _
      _ = (1 / 50) ^ S.card := by
          rw [Fintype.expect_const, ← prod_split S (fun _ => (1 / 50 : ℝ)) (fun _ => 1),
            Finset.prod_const, Finset.prod_const_one, mul_one]
  calc ∑ z : Fin l → O, |𝔼 u, ∏ i, (e i (c.enc 0 u i) (z i) + m i (z i)) -
        𝔼 u, ∏ i, (e i (c.enc 1 u i) (z i) + m i (z i))|
      ≤ ∑ z : Fin l → O, ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else
          ((𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) + 𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) *
            ∏ i ∈ Sᶜ, m i (z i)) := by
        apply Finset.sum_le_sum
        intro z _
        rw [hexp 0 z, hexp 1 z, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        by_cases hS' : 10 * S.card ≤ l
        · simp only [hS', ↓reduceIte]
          rw [hsmall S z hS', sub_self, abs_zero]
        · simp only [hS', ↓reduceIte]
          rw [← sub_mul, abs_mul, abs_of_nonneg (hM0 S z)]
          apply mul_le_mul_of_nonneg_right _ (hM0 S z)
          have h0 := hT0 0 S z
          have h1 := hT0 1 S z
          exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = ∑ S : Finset (Fin l), ∑ z : Fin l → O, (if 10 * S.card ≤ l then 0 else
          ((𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) + 𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) *
            ∏ i ∈ Sᶜ, m i (z i)) := Finset.sum_comm
    _ ≤ ∑ S : Finset (Fin l), (if 10 * S.card ≤ l then 0 else 2 * (1 / 50 : ℝ) ^ S.card) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS' : 10 * S.card ≤ l
        · simp [hS']
        · simp only [hS', ↓reduceIte]
          calc ∑ z : Fin l → O, ((𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) +
                𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i)
              = ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc 0 u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) +
                ∑ z : Fin l → O, (𝔼 u, ∏ i ∈ S, e i (c.enc 1 u i) (z i)) * ∏ i ∈ Sᶜ, m i (z i) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro z _
                ring
            _ ≤ (1 / 50) ^ S.card + (1 / 50) ^ S.card := add_le_add (hS 0 S) (hS 1 S)
            _ = 2 * (1 / 50) ^ S.card := by ring
    _ ≤ ∑ S : Finset (Fin l), (1 / 5 : ℝ) ^ S.card * (2 * (1 / 10) ^ (2 * q)) := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS' : 10 * S.card ≤ l
        · simp only [hS', ↓reduceIte]
          positivity
        · simp only [hS', ↓reduceIte]
          have hlt : 2 * q ≤ S.card := by omega
          have h50 : (1 / 50 : ℝ) ^ S.card = (1 / 5) ^ S.card * (1 / 10) ^ S.card := by
            rw [← mul_pow]
            norm_num
          have h10 : (1 / 10 : ℝ) ^ S.card ≤ (1 / 10) ^ (2 * q) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
          have h5 : (0 : ℝ) ≤ (1 / 5) ^ S.card := by positivity
          rw [h50]
          calc 2 * ((1 / 5 : ℝ) ^ S.card * (1 / 10) ^ S.card)
              = (1 / 5) ^ S.card * (2 * (1 / 10) ^ S.card) := by ring
            _ ≤ (1 / 5) ^ S.card * (2 * (1 / 10) ^ (2 * q)) :=
                mul_le_mul_of_nonneg_left (by linarith) h5
    _ = (6 / 5 : ℝ) ^ l * (2 * (1 / 10) ^ (2 * q)) := by
        rw [← Finset.sum_mul]
        congr 1
        have hbin := Fintype.sum_pow_mul_eq_add_pow (Fin l) (1 / 5 : ℝ) 1
        simp only [one_pow, mul_one, Fintype.card_fin] at hbin
        rw [hbin]
        norm_num
    _ ≤ 2 / 2 ^ q := by
        rw [hl]
        have h1 : (6 / 5 : ℝ) ^ (20 * q) * (2 * (1 / 10) ^ (2 * q)) =
            2 * ((6 / 5) ^ 20 * (1 / 10) ^ 2) ^ q := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          ring
        rw [h1]
        have h2 : ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ≤ 1 / 2 := by norm_num
        have h3 : ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ^ q ≤ (1 / 2) ^ q :=
          pow_le_pow_left₀ (by positivity) h2 q
        calc 2 * ((6 / 5 : ℝ) ^ 20 * (1 / 10) ^ 2) ^ q ≤ 2 * (1 / 2) ^ q := by linarith
          _ = 2 / 2 ^ q := by
              rw [one_div, inv_pow]
              ring

/-- If the two laws at each position are within `1 / 100` in total variation
then their coded products, averaged over the code coins, are within
`2 ^ (-q)` in total variation. -/
theorem code_mix_distance {O : Type} [Fintype O] {q : ℕ} (c : GoodCode l k) (hl : l = 20 * q)
    (μ : Fin l → Bit → O → ℝ) (hμ0 : ∀ i b o, 0 ≤ μ i b o)
    (hμ1 : ∀ i b, ∑ o, μ i b o = 1) (hd : ∀ i, ∑ o, |μ i 0 o - μ i 1 o| ≤ 1 / 50) :
    ∑ z : Fin l → O, |𝔼 u, ∏ i, μ i (c.enc 0 u i) (z i) -
      𝔼 u, ∏ i, μ i (c.enc 1 u i) (z i)| ≤ 2 / 2 ^ q := by
  have key := code_mix_core c hl (fun i o => min (μ i 0 o) (μ i 1 o))
    (fun i b o => μ i b o - min (μ i 0 o) (μ i 1 o))
    (fun i o => le_min (hμ0 i 0 o) (hμ0 i 1 o)) ?_ ?_ ?_
  · simp only [sub_add_cancel] at key
    exact key
  · intro i b o
    rcases bit_cases b with rfl | rfl
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact sub_nonneg.mpr (min_le_right _ _)
  · intro i
    rw [← hμ1 i 0]
    exact Finset.sum_le_sum fun o _ => min_le_left _ _
  · intro i b
    refine le_trans (Finset.sum_le_sum fun o _ => ?_) (hd i)
    rcases bit_cases b with rfl | rfl
    · rcases le_total (μ i 0 o) (μ i 1 o) with h | h
      · rw [min_eq_left h, sub_self]
        exact abs_nonneg _
      · rw [min_eq_right h]
        exact le_abs_self _
    · rcases le_total (μ i 0 o) (μ i 1 o) with h | h
      · rw [min_eq_left h, abs_sub_comm]
        exact le_abs_self _
      · rw [min_eq_right h, sub_self]
        exact abs_nonneg _

end CDS.Compiler

end

end Part

/- Exact.Amplify -/
section Part

/-!
# Amplification on each fiber

The senders run `l` copies, each carrying one coordinate of an encoding of
the secret. Given Bob's vector of messages at address `y`, the tape consists
of uniform code coins and independent tapes on the corresponding fibers.
The correctness proof decodes at any true address `y'`, while the privacy
proof compares the conditional distributions of Alice's vector at `y`.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

variable {X Y R A B : Type} {l k : ℕ}

/-- The amplified protocol. Its tape holds the uniform bits of the code and
one tape of the protocol for each copy. -/
def amplify (p : Protocol X Y R A B) (c : GoodCode l k) :
    Protocol X Y ((Fin k → Bit) × (Fin l → R)) (Fin l → A) (Fin l → B) where
  alice x s t i := p.alice x (c.enc s t.1 i) (t.2 i)
  bob y t i := p.bob y (t.2 i)
  decode x y α β :=
    if ∃ u, 20 * hammingDist (c.enc 0 u) (fun i => p.decode x y (α i) (β i)) < l then 0 else 1

/-- If the referee of the amplified protocol errs, at least a twentieth of
the copies were decoded wrongly. -/
theorem amplify_decode (p : Protocol X Y R A B) (c : GoodCode l k) (x : X) (y : Y)
    (s : Bit) (u : Fin k → Bit) (ρ : Fin l → R)
    (h : (amplify p c).decode x y ((amplify p c).alice x s (u, ρ))
      ((amplify p c).bob y (u, ρ)) ≠ s) :
    l ≤ 20 * hammingDist (fun i => p.decode x y (p.alice x (c.enc s u i) (ρ i)) (p.bob y (ρ i)))
      (c.enc s u) := by
  by_contra hlt
  push Not at hlt
  apply h
  unfold amplify
  dsimp only
  split_ifs with hex
  · rcases bit_cases s with rfl | rfl
    · rfl
    · exfalso
      obtain ⟨u', hu'⟩ := hex
      have hfar := c.far u' u
      have htri := hammingDist_triangle (c.enc 0 u')
        (fun i => p.decode x y (p.alice x (c.enc 1 u i) (ρ i)) (p.bob y (ρ i))) (c.enc 1 u)
      omega
  · rcases bit_cases s with rfl | rfl
    · exfalso
      apply hex
      refine ⟨u, ?_⟩
      rw [hammingDist_comm]
      exact hlt
    · rfl

theorem hammingDist_le_card (d w : Fin l → Bit) (P : Fin l → Prop) {hP : DecidablePred P}
    (h : ∀ i, d i ≠ w i → P i) : hammingDist d w ≤ (univ.filter P).card := by
  unfold hammingDist
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

abbrev Copies (p : Protocol X Y R A B) (y : Y) (β : Fin l → B) :=
  (i : Fin l) → p.Fiber y (β i)

/-- The fiber of a message vector is a product, including all code coins. -/
def fiberEquiv (p : Protocol X Y R A B) (c : GoodCode l k) (y : Y) (β : Fin l → B) :
    ((Fin k → Bit) × Copies p y β) ≃ (amplify p c).Fiber y β where
  toFun t := ⟨(t.1, fun i => (t.2 i).val), funext (fun i => (t.2 i).property)⟩
  invFun t := (t.val.1, fun i => ⟨t.val.2 i, congrFun t.property i⟩)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Conditional correctness uses only the one-copy bounds for decoding at `y'`. -/
theorem amplify_correct [Fintype R] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y) (β : Fin l → B)
    (y' : Y) (s : Bit)
    (h : ∀ i b, mass (fun r : p.Fiber y (β i) =>
      decide (p.decode x y' (p.alice x b r.val) (p.bob y' r.val) ≠ b)) true ≤ 1 / 100) :
    mass (fun t : (amplify p c).Fiber y β =>
      decide ((amplify p c).decode x y' ((amplify p c).alice x s t.val)
        ((amplify p c).bob y' t.val) ≠ s)) true ≤ 1 / 2 ^ q := by
  rw [← mass_reindex (fiberEquiv p c y β)]
  rcases isEmpty_or_nonempty (Copies p y β) with hρ | hρ
  · simp [mass]
  have : ∀ i, Nonempty (p.Fiber y (β i)) := fun i => ⟨Classical.choice hρ i⟩
  let E (u : Fin k → Bit) (i : Fin l) (r : p.Fiber y (β i)) :=
    p.decode x y' (p.alice x (c.enc s u i) r.val) (p.bob y' r.val) ≠ c.enc s u i
  have key := mass_prod_le (U := Fin k → Bit) (T := Copies p y β)
    (fun u ρ => q ≤ (univ.filter fun i => E u i (ρ i)).card) _
    (fun u => tail_bound (E u) (1 / 100) 5 (by norm_num) q (fun i => h i (c.enc s u i)))
  refine le_trans (le_trans (mass_mono ?_) key) ?_
  · rintro ⟨u, ρ⟩ herr
    have hdec := amplify_decode p c x y' s u (fun i => (ρ i).val) herr
    dsimp only
    refine le_trans ?_ (hammingDist_le_card
      (fun i => p.decode x y' (p.alice x (c.enc s u i) (ρ i).val) (p.bob y' (ρ i).val))
      (c.enc s u) _ (fun i hi => hi))
    omega
  · rw [Fintype.card_fin, hl]
    have h1 : ((1 : ℝ) + (5 - 1) * (1 / 100)) ^ (20 * q) / 5 ^ q =
        ((1 + (5 - 1) * (1 / 100)) ^ 20 / 5) ^ q := by
      rw [div_pow, ← pow_mul]
    rw [h1]
    have h2 : ((1 : ℝ) + (5 - 1) * (1 / 100)) ^ 20 / 5 ≤ 1 / 2 := by norm_num
    exact (pow_le_pow_left₀ (by norm_num) h2 q).trans (le_of_eq (one_div_pow 2 q))

/-- The two one-copy laws may differ across the coordinates of the vector. -/
theorem amplify_private [Fintype R] [Fintype A] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (x : X) (y : Y) (β : Fin l → B)
    (h : ∀ i, distance (fun r : p.Fiber y (β i) => p.alice x 0 r.val)
      (fun r : p.Fiber y (β i) => p.alice x 1 r.val) ≤ 1 / 100) :
    distance (fun t : (amplify p c).Fiber y β => (amplify p c).alice x 0 t.val)
      (fun t : (amplify p c).Fiber y β => (amplify p c).alice x 1 t.val) ≤ 1 / 2 ^ q := by
  rw [← distance_reindex (fiberEquiv p c y β)]
  rcases isEmpty_or_nonempty (Copies p y β) with hρ | hρ
  · simp [distance, mass]
  have : ∀ i, Nonempty (p.Fiber y (β i)) := fun i => ⟨Classical.choice hρ i⟩
  let μ (i : Fin l) (s : Bit) := mass (fun r : p.Fiber y (β i) => p.alice x s r.val)
  have hmass (s : Bit) (z : Fin l → A) :
      mass (fun t => (amplify p c).alice x s ((fiberEquiv p c y β) t).val) z =
        𝔼 u, ∏ i, μ i (c.enc s u i) (z i) := by
    refine (mass_fst (fun (u : Fin k → Bit) (ρ : Copies p y β) =>
      fun i => p.alice x (c.enc s u i) (ρ i).val) z).trans ?_
    apply Finset.expect_congr rfl
    intro u _
    exact mass_pi (K := fun i => p.Fiber y (β i)) (fun i r => p.alice x (c.enc s u i) r.val) z
  have hd : ∀ i, ∑ o, |μ i 0 o - μ i 1 o| ≤ 1 / 50 := by
    intro i
    have hi := h i
    change (∑ o, |μ i 0 o - μ i 1 o|) / 2 ≤ 1 / 100 at hi
    linarith
  have hmix := code_mix_distance c hl μ (fun _ _ _ => mass_nonneg _ _)
    (fun _ _ => sum_mass _) hd
  unfold distance
  simp only [hmass]
  refine (div_le_div_of_nonneg_right hmix (by norm_num)).trans (le_of_eq ?_)
  ring

theorem amplify_errors [Fintype R] [Fintype A] (p : Protocol X Y R A B) {q : ℕ}
    (c : GoodCode l k) (hl : l = 20 * q) (f : X → Y → Bool)
    (h : p.ConditionalErrors f (1 / 100)) :
    (amplify p c).ConditionalErrors f (1 / 2 ^ q) := by
  constructor
  · intro x y β y' hxy s
    exact amplify_correct p c hl x y β y' s (fun i => h.1 x y (β i) y' hxy)
  · intro x y β hxy
    exact amplify_private p c hl x y β (fun i => h.2 x y (β i) hxy)

end CDS.Compiler

end

end Part

/- Exact.Selection -/
section Part

/-!
# Hidden selection with a public message

Alice masks two candidates and swaps them with probability one half.
Bob publishes his message and reveals the position and the key of the
selected candidate. For each tape giving the selected value and the
publication of a specified transcript, a unique swap and pair of pads
complete that transcript.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical
open Finset

/-- Scale both discrepancies by the number of wrong guesses and complete
the two histograms with the same filler. The resulting histograms can be
sampled on the original finite tape. -/
theorem correction {R X : Type} [Fintype R] [Fintype X] [Nonempty X]
    (f : Bit → R → X) (J : ℕ) (h : J * excess (f 1) (f 0) ≤ Nat.card R) :
    ∃ g : Bit → R → X, ∀ v, J * count (f 0) v + count (g 0) v =
                              J * count (f 1) v + count (g 1) v := by
  let v₀ : X := Classical.choice inferInstance
  let fill := Nat.card R - J * excess (f 1) (f 0)
  let w (a b : Bit) (v : X) :=
    J * (count (f a) v - count (f b) v) + (if v = v₀ then fill else 0)
  have total (a b : Bit) : ∑ v, w a b v = J * excess (f a) (f b) + fill := by
    simp [w, sum_add_distrib, mul_sum, excess]
  have size : J * excess (f 1) (f 0) + fill = Nat.card R := by dsimp [fill]; omega
  obtain ⟨g₀,h₀⟩ := sample_counts (R := R) (w 1 0) ((total 1 0).trans size)
  obtain ⟨g₁,h₁⟩ := sample_counts (R := R) (w 0 1) (by rw [total, excess_symm, size])
  refine ⟨fun s => if s = 0 then g₀ else g₁, fun v => ?_⟩
  simp only [eq_self, ↓reduceIte, one_ne_zero, h₀, h₁, w]
  have eq : count (f 0) v + (count (f 1) v - count (f 0) v) =
            count (f 1) v + (count (f 0) v - count (f 1) v) := by omega
  simpa only [mul_add, add_assoc] using congrArg (fun z => J * z + (if v = v₀ then fill else 0)) eq

/-- A right guess has one chance in the number of inputs of Bob. -/
theorem guessed_count {Y R O : Type} [Fintype Y] [Fintype R] (y : Y) (f g : R → O) (v : O) :
    count (fun t : Y × R => if t.1 = y then g t.2 else f t.2) v =
      (Fintype.card Y - 1) * count f v + count g v := by
  simp only [count_sum, Fintype.sum_prod_type]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
  simp only [ite_true, eq_self]
  congr 1
  calc
    _ = ∑ _ ∈ Finset.univ.erase y, ∑ r : R, if f r = v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]

namespace Selection
variable {G : Type} [AddCommGroup G]

abbrev Noise (G : Type) := Bool × G × G
abbrev View (G : Type) := (G × G) × Bool × G

def alice (a₀ a₁ : G) (t : Noise G) : G × G :=
  ((if t.1 then a₁ else a₀) + t.2.1, (if t.1 then a₀ else a₁) + t.2.2)

def bob (choice : Bool) (t : Noise G) : Bool × G :=
  let pos := t.1 ^^ choice
  (pos, if pos then t.2.2 else t.2.1)

def recover (v : View G) : G := (if v.2.1 then v.1.2 else v.1.1) - v.2.2

theorem recover_pair (a₀ a₁ : G) (choice : Bool) (t : Noise G) :
    recover (alice a₀ a₁ t, bob choice t) = (if choice then a₁ else a₀) := by
  rcases t with ⟨π,k,l⟩
  cases π <;> cases choice <;> simp [recover, alice, bob]

def pads (a₀ a₁ : G) (choice : Bool) (v : View G) : Noise G :=
  let π := v.2.1 ^^ choice
  (π, v.1.1 - (if π then a₁ else a₀), v.1.2 - (if π then a₀ else a₁))

theorem pads_pair (a₀ a₁ : G) (choice : Bool) (t : Noise G) :
    pads a₀ a₁ choice (alice a₀ a₁ t, bob choice t) = t := by
  rcases t with ⟨π,k,l⟩
  cases π <;> cases choice <;> simp [pads, alice, bob]

theorem pair_pads (a₀ a₁ : G) (choice : Bool) (v : View G)
    (h : (if choice then a₁ else a₀) = recover v) :
    (alice a₀ a₁ (pads a₀ a₁ choice v), bob choice (pads a₀ a₁ choice v)) = v := by
  rcases v with ⟨⟨c,d⟩,pos,key⟩
  cases choice <;> cases pos <;> simp [pads, alice, bob, recover] at h ⊢ <;> simp [h]

theorem fiber {T B : Type} (a₀ a₁ : T → G) (choice : T → Bool) (pub : T → B)
    (v : View G) (b : B) :
    count (fun t : T × Noise G =>
      (alice (a₀ t.1) (a₁ t.1) t.2, pub t.1, bob (choice t.1) t.2)) (v.1, b, v.2) =
    count (fun t => ((if choice t then a₁ t else a₀ t), pub t)) (recover v, b) := by
  apply Nat.card_congr
  have split (t : T) (z : Noise G)
      (h : (alice (a₀ t) (a₁ t) z, pub t, bob (choice t) z) = (v.1, b, v.2)) :
      (alice (a₀ t) (a₁ t) z, bob (choice t) z) = v :=
    Prod.ext (congrArg (fun q : (G × G) × B × Bool × G => q.1) h) (congrArg (fun q => q.2.2) h)
  exact {
    toFun := fun ⟨⟨t,z⟩,ht⟩ =>
      ⟨t, Prod.ext ((recover_pair _ _ _ z).symm.trans (congrArg recover (split t z ht)))
        (congrArg (fun q => q.2.1) ht)⟩
    invFun := fun ⟨t,ht⟩ =>
      let hv := pair_pads (a₀ t) (a₁ t) (choice t) v (congrArg Prod.fst ht)
      ⟨(t,pads (a₀ t) (a₁ t) (choice t) v), Prod.ext (congrArg (fun q : View G => q.1) hv)
        (Prod.ext (congrArg Prod.snd ht) (congrArg (fun q : View G => q.2) hv))⟩
    left_inv := by
      rintro ⟨⟨t,z⟩,ht⟩
      apply Subtype.ext
      change (t,pads (a₀ t) (a₁ t) (choice t) v) = (t,z)
      rw [← split t z ht]
      exact congrArg (Prod.mk t) (pads_pair _ _ _ _)
    right_inv := fun _ => rfl }

end Selection
end CDS.Compiler

end

end Part

/- Exact.Masked -/
section Part

/-!
# Correcting only Alice's message

The tape includes a uniform guess of Bob's input. Alice computes a candidate
for that guess on the fiber of the hypothetical publication. When the guess
is correct Bob releases this candidate. Otherwise he releases Alice's ordinary
message. The count identity for hidden selection includes Bob's publication
in the clear.
-/

noncomputable section

namespace CDS.Compiler
open scoped Classical

variable {X Y R A B G : Type}

abbrev Target (X Y R G : Type) := X → Y → Bit → R → G

variable [AddCommGroup G]

def masked (p : Protocol X Y R G B) (target : Target X Y R G) :
    Protocol X Y ((Y × R) × Selection.Noise G) (G × G) (B × Bool × G) where
  alice x s := fun ⟨⟨j,r⟩,z⟩ => Selection.alice (p.alice x s r) (target x j s r) z
  bob y := fun ⟨⟨j,r⟩,z⟩ => (p.bob y r, Selection.bob (decide (j = y)) z)
  decode x y a b := p.decode x y (Selection.recover (a,b.2)) b.1

theorem masked_count [Fintype Y] [Fintype R] (p : Protocol X Y R G B)
    (target : Target X Y R G) (x : X) (y : Y) (s : Bit) (a : G × G) (b : B) (u : Bool × G) :
    count ((masked p target).view x y s) (a,b,u) =
      (Fintype.card Y - 1) * count (p.view x y s) (Selection.recover (a,u), b) +
        count (fun r => (target x y s r, p.bob y r)) (Selection.recover (a,u), b) := by
  have heq : (fun t : Y × R =>
      ((if decide (t.1 = y) then target x t.1 s t.2 else p.alice x s t.2), p.bob y t.2)) =
      fun t => if t.1 = y then (target x y s t.2, p.bob y t.2) else p.view x y s t.2 := by
    funext t
    rcases t with ⟨j,r⟩
    by_cases hj : j = y <;> simp [hj, Protocol.view]
  unfold Protocol.view masked
  rw [Selection.fiber (fun t : Y × R => p.alice x s t.2) (fun t => target x t.1 s t.2)
    (fun t => decide (t.1 = y)) (fun t => p.bob y t.2) (a,u) b]
  rw [heq]
  exact guessed_count y (p.view x y s) (fun r => (target x y s r, p.bob y r))
    (Selection.recover (a,u), b)

/-- On every fiber the excess to cancel fits on the available tapes. -/
theorem excess_bound [Fintype R] [Fintype A] (u v : R → A) (J : ℕ) {δ : ℝ}
    (hd : distance u v ≤ δ) (hδ : (J : ℝ) * δ ≤ 1) :
    J * excess u v ≤ Nat.card R := by
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [excess, count_sum]
  rw [distance_eq_excess] at hd
  have hpos : (0 : ℝ) < Nat.card R := by exact_mod_cast (Nat.card_pos (α := R))
  have h := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg J)).trans hδ
  rw [← mul_div_assoc, div_le_one hpos] at h
  exact_mod_cast h

/-- Construct the target on each fiber. Reassembling these functions uses
only the tape and the guessed address. -/
theorem targets [Fintype R] [Fintype G] (p : Protocol X Y R G B) (f : X → Y → Bool)
    (J : ℕ) {δ : ℝ}
    (hp : ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r : p.Fiber y b => p.alice x 0 r.val) ≤ δ) (hδ : (J : ℝ) * δ ≤ 1) :
    ∃ target : Target X Y R G,
      (∀ x y, f x y = true → ∀ s r, target x y s r = p.alice x s r) ∧
      (∀ x y, f x y = false → ∀ v : G × B,
        J * count (p.view x y 0) v + count (fun r => (target x y 0 r, p.bob y r)) v =
        J * count (p.view x y 1) v + count (fun r => (target x y 1 r, p.bob y r)) v) := by
  let base (x : X) (y : Y) (b : B) (s : Bit) (r : p.Fiber y b) := p.alice x s r.val
  have hex (x : X) (y : Y) (b : B) (hxy : f x y = false) :=
    correction (base x y b) J (excess_bound _ _ J (hp x y b hxy) hδ)
  let g (x : X) (y : Y) (b : B) : Bit → p.Fiber y b → G :=
    if hxy : f x y = false then (hex x y b hxy).choose else base x y b
  let target (x : X) (y : Y) (s : Bit) (r : R) := g x y (p.bob y r) s ⟨r,rfl⟩
  have hfib (x : X) (y : Y) (b : B) (s : Bit) :
      (fun r : p.Fiber y b => target x y s r.val) = g x y b s := by
    funext r
    rcases r with ⟨r,rfl⟩
    rfl
  refine ⟨target, ?_, ?_⟩
  · intro x y hxy s r
    simp [target, g, hxy, base]
  · rintro x y hxy ⟨a,b⟩
    unfold Protocol.view
    rw [count_pair, count_pair, count_pair, count_pair, hfib, hfib]
    simpa only [g, dif_pos hxy, base] using (hex x y b hxy).choose_spec a

theorem masked_perfect [Fintype Y] [Fintype R] [Fintype G] (p : Protocol X Y R G B)
    (f : X → Y → Bool) {δ : ℝ}
    (hc : ∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s)
    (hp : ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r : p.Fiber y b => p.alice x 0 r.val) ≤ δ)
    (hδ : ((Fintype.card Y - 1 : ℕ) : ℝ) * δ ≤ 1) :
    ∃ target, (masked p target).Perfect f := by
  obtain ⟨target, htrue, hfalse⟩ := targets p f (Fintype.card Y - 1) hp hδ
  refine ⟨target, ?_, ?_⟩
  · rintro x y hxy s ⟨⟨j,r⟩,z⟩
    change p.decode x y (Selection.recover (Selection.alice _ _ z, Selection.bob _ z))
      (p.bob y r) = s
    rw [Selection.recover_pair]
    by_cases hj : j = y
    · subst j
      simp [htrue x y hxy, hc x y hxy]
    · simp [hj, hc x y hxy]
  · rintro x y hxy ⟨a,b,u⟩
    exact (masked_count p target x y 0 a b u).trans
      ((hfalse x y hxy (Selection.recover (a,u),b)).trans (masked_count p target x y 1 a b u).symm)

/-- Embed only Alice's message in the group. -/
def embed (p : Protocol X Y R A B) (e : A ↪ G) : Protocol X Y R G B where
  alice x s r := e (p.alice x s r)
  bob := p.bob
  decode x y a b := Function.extend e (fun v => p.decode x y v b) (fun _ => 0) a

theorem perfect [Fintype Y] [Fintype R] [Fintype A] [Fintype G]
    (p : Protocol X Y R A B) (e : A ↪ G) (f : X → Y → Bool) {δ : ℝ}
    (hc : ∀ x y, f x y = true → ∀ s r, p.decode x y (p.alice x s r) (p.bob y r) = s)
    (hp : ∀ x y b, f x y = false → distance (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r : p.Fiber y b => p.alice x 0 r.val) ≤ δ)
    (hδ : ((Fintype.card Y - 1 : ℕ) : ℝ) * δ ≤ 1) :
    ∃ target, (masked (embed p e) target).Perfect f := by
  refine masked_perfect (embed p e) f ?_ ?_ hδ
  · intro x y hxy s r
    change Function.extend e (fun v => p.decode x y v (p.bob y r)) (fun _ => 0)
      (e (p.alice x s r)) = s
    rw [e.injective.extend_apply]
    exact hc x y hxy s r
  · intro x y b hxy
    exact (distance_map e (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r => p.alice x 0 r.val)).trans (hp x y b hxy)

end CDS.Compiler

end

end Part

/- Exact.Repair -/
section Part

/-!
# Repair for a fixed input of Alice

Alice can test whether any true address would decode incorrectly. A flag
lets her send the secret in that case. The union bound runs over the
addresses of Bob and works on every fiber of his original message.
-/

noncomputable section

namespace CDS.Compiler
open scoped BigOperators Classical

variable {X Y R A B : Type}

/-- Alice knows `x`, `s` and the tape. She can check all true addresses for
decoding errors. -/
def flag [Fintype Y] (p : Protocol X Y R A B) (f : X → Y → Bool) (x : X) (s : Bit) (r : R) :
    Bool :=
  decide (∃ y, f x y = true ∧ p.decode x y (p.alice x s r) (p.bob y r) ≠ s)

/-- Alice appends her flag and, if the flag is raised, the secret.
The referee uses the appended bit when the flag is raised and decodes
as before otherwise. -/
def repair [Fintype Y] (p : Protocol X Y R A B) (f : X → Y → Bool) :
    Protocol X Y R (A × Bool × Bit) B where
  alice x s r := (p.alice x s r, flag p f x s r, if flag p f x s r then s else 0)
  bob := p.bob
  decode x y a b := if a.2.1 then a.2.2 else p.decode x y a.1 b

/-- The repaired protocol never errs when `f x y` is true. -/
theorem repair_correct [Fintype Y] (p : Protocol X Y R A B) (f : X → Y → Bool) (x : X) (y : Y)
    (hxy : f x y = true) (s : Bit) (r : R) :
    (repair p f).decode x y ((repair p f).alice x s r) ((repair p f).bob y r) = s := by
  by_cases hfl : flag p f x s r = true
  · simp [repair, hfl]
  · have hd : p.decode x y (p.alice x s r) (p.bob y r) = s := by
      by_contra hne
      exact hfl (decide_eq_true ⟨y, hxy, hne⟩)
    simp [repair, hfl, hd]

theorem mass_flag [Fintype Y] [Fintype R] [Fintype A]
    (p : Protocol X Y R A B) (f : X → Y → Bool) {η : ℝ} (hη : 0 ≤ η)
    (h : p.ConditionalErrors f η) (x : X) (s : Bit) (y : Y) (b : B) :
    mass (fun r : p.Fiber y b => decide (flag p f x s r.val = true)) true ≤
      Fintype.card Y * η := by
  let E (y' : Y) (r : p.Fiber y b) := f x y' = true ∧
    p.decode x y' (p.alice x s r.val) (p.bob y' r.val) ≠ s
  calc mass (fun r : p.Fiber y b => decide (flag p f x s r.val = true)) true
      ≤ mass (fun r => decide (∃ y', E y' r)) true :=
        mass_mono fun r hr => by simpa [flag, E] using hr
    _ ≤ ∑ y', mass (fun r => decide (E y' r)) true := mass_exists_le E
    _ ≤ ∑ _y : Y, η := by
        apply Finset.sum_le_sum
        intro y' _
        by_cases hxy : f x y' = true
        · exact (mass_mono fun r hr => hr.2).trans (h.1 x y b y' hxy s)
        · refine le_trans (le_of_eq ?_) hη
          rw [mass_eq_avg]
          simp [E, hxy]
    _ = Fintype.card Y * η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- On each false cell Alice's repaired message is within `η + 2 |Y| η`
in total variation, conditional on Bob's publication. -/
theorem repair_private [Fintype Y] [Fintype R] [Fintype A]
    (p : Protocol X Y R A B) (f : X → Y → Bool) {η : ℝ} (hη : 0 ≤ η)
    (h : p.ConditionalErrors f η) (x : X) (y : Y) (b : B) (hxy : f x y = false) :
    distance (fun r : (repair p f).Fiber y b => (repair p f).alice x 1 r.val)
      (fun r : (repair p f).Fiber y b => (repair p f).alice x 0 r.val) ≤
      η + 2 * (Fintype.card Y * η) := by
  let pad (a : A) : A × Bool × Bit := (a, false, 0)
  let raw (s : Bit) (r : p.Fiber y b) := pad (p.alice x s r.val)
  let fixed (s : Bit) (r : p.Fiber y b) := (repair p f).alice x s r.val
  have hclose (s : Bit) : distance (fixed s) (raw s) ≤ Fintype.card Y * η := by
    refine (distance_le_mass (fixed s) (raw s)
      (fun r : p.Fiber y b => flag p f x s r.val = true) ?_).trans
      (mass_flag p f hη h x s y b)
    intro r hr
    by_contra hfl
    have hfl' : flag p f x s r.val = false := by simpa using hfl
    apply hr
    simp [raw, fixed, repair, pad, hfl']
  have hpad : distance (raw 1) (raw 0) ≤ η := by
    refine (distance_map pad (fun r : p.Fiber y b => p.alice x 1 r.val)
      (fun r => p.alice x 0 r.val)).trans ?_
    rw [distance_comm]
    exact h.2 x y b hxy
  have h0 := hclose 0
  rw [distance_comm] at h0
  calc distance (fixed 1) (fixed 0)
      ≤ distance (fixed 1) (raw 1) + distance (raw 1) (fixed 0) := distance_triangle _ _ _
    _ ≤ distance (fixed 1) (raw 1) + (distance (raw 1) (raw 0) + distance (raw 0) (fixed 0)) :=
        add_le_add_right (distance_triangle _ _ _) _
    _ ≤ Fintype.card Y * η + (η + Fintype.card Y * η) :=
        add_le_add (hclose 1) (add_le_add hpad h0)
    _ = η + 2 * (Fintype.card Y * η) := by ring

/-- After amplification to errors `2 ^ (-(2 w + 2))` and the repair, the
privacy error is below the threshold of the hidden guess for `2 ^ w` inputs
of Bob. -/
theorem numbers (w : ℕ) :
    ((2 : ℝ) ^ w - 1) * (1 / 2 ^ (2 * (w + 1)) + 2 * (2 ^ w * (1 / 2 ^ (2 * (w + 1))))) ≤ 1 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ w := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (2 * (w + 1)) = 4 * M ^ 2 := by
    rw [hM]
    ring
  rw [← hM, hpow]
  have hpos : (0 : ℝ) < 4 * M ^ 2 := by positivity
  have hform : (M - 1) * (1 / (4 * M ^ 2) + 2 * (M * (1 / (4 * M ^ 2)))) =
      (M - 1) * (1 + 2 * M) / (4 * M ^ 2) := by
    field_simp
  rw [hform, div_le_one hpos]
  nlinarith

end CDS.Compiler

end

end Part

/- Exact.Compiler -/
section Part

/-!
# Conditional errors to perfect disclosure

We use 40(n+1) copies and repair Alice's message with two additional bits.
The hidden guess uses a swap bit and two independent pads, each as long as
the repaired message. Bob sends his original vector of messages in the clear.
-/

namespace CDS
open Compiler

private theorem compiler_code (n : ℕ) :
    Nonempty (GoodCode (40 * (n + 1)) (20 * (n + 1))) := by
  rw [show 40 * (n + 1) = 10 * (4 * (n + 1)) by ring,
    show 20 * (n + 1) = 5 * (4 * (n + 1)) by ring]
  exact Code.exists_code (by omega)

private theorem compiler_word {A : Type} [Fintype A] {a : ℕ}
    (h : Nat.card A ≤ 2 ^ a) (l : ℕ) :
    Nonempty (((Fin l → A) × Bool × Bit) ↪ Word (l * a + 2)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
  rw [Nat.card_eq_fintype_card] at h
  calc Fintype.card A ^ l * (2 * 2)
      ≤ (2 ^ a) ^ l * (2 * 2) := by gcongr
    _ = 2 ^ (l * a + 2) := by ring

/-- A protocol with both conditional errors at most `1 / 100` gives a
perfect protocol. The new Alice width depends only on her initial width
and the address length. The tape length counts the code coins, all copies,
the guessed address, the swap bit and both pads. -/
theorem conditionalCompiler {n r a b : ℕ} {X R A B : Type} [Fintype A]
    (f : X → Input n → Bool) (p : Protocol X (Input n) R A B)
    (he : p.ConditionalErrors f (1 / 100)) (hc : p.Bits r a b) :
    ∃ (R' A' B' : Type) (q : Protocol X (Input n) R' A' B'), q.Perfect f ∧
      q.Bits (40 * (n + 1) * r + 20 * (n + 1) + n + 1 + 2 * (40 * (n + 1) * a + 2))
        (2 * (40 * (n + 1) * a + 2)) (40 * (n + 1) * b + 40 * (n + 1) * a + 3) := by
  obtain ⟨hRfin, -, hBfin, hR, hA, hB⟩ := hc
  have : Fintype R := Fintype.ofFinite R
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨c⟩ := compiler_code n
  obtain ⟨e⟩ := compiler_word hA (40 * (n + 1))
  have hl : 40 * (n + 1) = 20 * (2 * (n + 1)) := by ring
  have hamp := amplify_errors p c hl f he
  have hY : (Fintype.card (Input n) : ℝ) = 2 ^ n := by
    simp
  have hY1 : 1 ≤ Fintype.card (Input n) := Fintype.card_pos
  obtain ⟨target, hperf⟩ := perfect (repair (amplify p c) f) e f
    (repair_correct (amplify p c) f)
    (repair_private (amplify p c) f (by positivity) hamp)
    (by rw [Nat.cast_sub hY1, Nat.cast_one, hY]; exact numbers n)
  rw [Nat.card_eq_fintype_card] at hR hB
  refine ⟨_, _, _, _, hperf, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ZMod.card, hR]
    ring
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    refine le_of_eq ?_
    ring
  · rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    calc Fintype.card B ^ (40 * (n + 1)) * (2 * 2 ^ (40 * (n + 1) * a + 2))
        ≤ (2 ^ b) ^ (40 * (n + 1)) * (2 * 2 ^ (40 * (n + 1) * a + 2)) := by gcongr
      _ = 2 ^ (40 * (n + 1) * b + 40 * (n + 1) * a + 3) := by ring

end CDS

end Part

/- Staged.Conversion -/
section Part

/-!
# From conditional disclosure to the two target exponents

The conditional estimate has a strict saving in the power of the
address length. We use that saving to absorb the logarithmic overhead.
The compiler then gives perfect disclosure, charging one additional
power for each cost.
-/

namespace CDS.StageBridge

/-- A base protocol for the full INDEX table. No bound on how the database
is computed is needed. The powers here have no extra logarithms. -/
def Base (e : ℝ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ (r a b : ℕ) (p : BitProtocol (Input n → Bool) n r a b),
      p.ConditionalErrors (fun x y => x y) (1 / 100) ∧
      (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1) ∧
      (b : ℝ) ≤ C * (n + 1 : ℝ) ^ e ∧ (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e

private theorem scale {n r a b C : ℕ} {e : ℝ} (he : 1 ≤ e)
    (ha : (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1))
    (hb : (b : ℝ) ≤ C * (n + 1 : ℝ) ^ e) (hr : (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e) :
    Costs (200 * (C + 1)) 0 (e + 1) n
      (40 * (n + 1) * r + 20 * (n + 1) + n + 1 + 2 * (40 * (n + 1) * a + 2))
      (2 * (40 * (n + 1) * a + 2)) (40 * (n + 1) * b + 40 * (n + 1) * a + 3) := by
  have hn : (1 : ℝ) ≤ n + 1 := by simp
  have ht := Real.one_le_rpow hn (sub_nonneg.mpr he)
  have heq : (n + 1 : ℝ) ^ e = (n + 1 : ℝ) ^ (e-1) * (n + 1) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  have hi : (n + 1 : ℝ) ^ (e-1) ≤ (n + 1 : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have ht' := ht.trans hi
  have hna : (n + 1 : ℝ) * a ≤ C * (n + 1 : ℝ) ^ e := by
    rw [heq]
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (n + 1 : ℝ))).trans (le_of_eq ?_)
    ring
  have ha' := ha.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (C : ℝ)))
  have ha'' := mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ (n + 1 : ℝ))
  have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n + 1 : ℝ))
  have hr' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n + 1 : ℝ))
  have hh := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (n + 1 : ℝ))
  have hpos : 0 ≤ (n + 1 : ℝ) * (C * (n + 1 : ℝ) ^ e) := by positivity
  unfold Costs
  rw [add_sub_cancel_right, Real.rpow_add_one (by positivity)]
  simp only [pow_zero,mul_one]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hna, ht', show 0 ≤ (C : ℝ) * (n + 1 : ℝ) ^ e by positivity]
  · linarith only [ha'', hb', hh, hn, hpos]
  · linarith only [ha'', hr', hh, hn, hpos]

/-- A single table suffices for its own conversion. This version does not
require the INDEX extension of the construction. -/
theorem forTable {n r a b C : ℕ} {e : ℝ} (he : 1 ≤ e)
    {X : Type} {f : X → Input n → Bool} (q : BitProtocol X n r a b)
    (hq : q.ConditionalErrors f (1 / 100))
    (ha : (a : ℝ) ≤ C * (n + 1 : ℝ) ^ (e - 1))
    (hb : (b : ℝ) ≤ C * (n + 1 : ℝ) ^ e)
    (hr : (r : ℝ) ≤ C * (n + 1 : ℝ) ^ e) :
    (q.Errors f (1 / 100) ∧ Costs (2 * C) 0 e n r a b) ∧
    ∃ (r' a' b' : ℕ) (p : BitProtocol X n r' a' b'), p.Perfect f ∧
      Costs (200 * (C + 1)) 0 (e + 1) n r' a' b' := by
  constructor
  · have hi : (n + 1 : ℝ) ^ (e - 1) ≤ (n + 1 : ℝ) ^ e :=
      Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    have ha' := ha.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (C : ℝ)))
    refine ⟨hq.errors, ?_⟩
    unfold Costs
    simp only [pow_zero, mul_one]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · linarith [Nat.cast_nonneg (α := ℝ) a]
    · linarith
    · linarith [Nat.cast_nonneg (α := ℝ) r]
  · have bits : q.Bits r a b := by
      simp [Protocol.Bits, Input, Nat.card_eq_fintype_card]
      exact ⟨inferInstance, inferInstance, inferInstance⟩
    obtain ⟨R, A, B, p', hp', hc⟩ := conditionalCompiler f q hq bits
    obtain ⟨enc⟩ := hc.encoding
    exact ⟨_, _, _, enc.encode p', enc.perfect hp', scale he ha hb hr⟩

/-- Pull back the INDEX protocol along x ↦ f x and invoke the conditional
compiler. All costs refer to bit strings, including the shared tape. -/
theorem lift {e : ℝ} (he : 1 ≤ e) (base : Base e) : Bounded e ∧ Perfect (e + 1) := by
  obtain ⟨C, h⟩ := base
  have pair (n : ℕ) (hn : 1 ≤ n) (X : Type) (f : X → Input n → Bool) :
      (∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Errors f (1 / 100) ∧ Costs (2 * C) 0 e n r a b) ∧
      ∃ (r a b : ℕ) (p : BitProtocol X n r a b),
        p.Perfect f ∧ Costs (200 * (C + 1)) 0 (e + 1) n r a b := by
    obtain ⟨r, a, b, p, hp, ha, hb, hr⟩ := h n hn
    let q : BitProtocol X n r a b :=
      ⟨fun x => p.alice (f x), p.bob, fun x => p.decode (f x)⟩
    have hq : q.ConditionalErrors f (1 / 100) :=
      ⟨fun x => hp.1 (f x), fun x => hp.2 (f x)⟩
    obtain ⟨h₁, h₂⟩ := forTable he q hq ha hb hr
    exact ⟨⟨r, a, b, q, h₁⟩, h₂⟩
  exact ⟨⟨_, fun n hn X f => (pair n hn X f).1⟩, ⟨_, fun n hn X f => (pair n hn X f).2⟩⟩
end CDS.StageBridge

end Part

/- Original.LaterLog -/
section Part

/-!
# Lower dyadic bounds on binary logarithms

After removing an integral power of two, square the mantissa and round
it down. Only a lower bound is needed, so any discarded fraction is safe.
The schedule uses arguments between one and eight.
-/

namespace Original.Later.Binary
open Real

def S : ℕ := 1000000000000000000

def digit (x : ℕ) := if 4*S ≤ x then 2 else if 2*S ≤ x then 1 else 0
def step (x : ℕ) := min (4*S) (x^2 / (S * 2^(2*digit x)))

def bits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digit x * 2^(n+1) + bits n (step x)

def T : ℕ := 2^30
def lower (a b : ℕ) := bits 30 (a*S / b)

lemma S_pos : 0 < S := by decide
lemma T_pos : 0 < T := by decide

lemma digit_bound {x : ℕ} (h : S ≤ x) : S * 2^(digit x) ≤ x := by
  unfold digit
  split_ifs <;> norm_num <;> omega

lemma step_bounds {x : ℕ} (h : S ≤ x) :
    S ≤ step x ∧ step x * (S * 2^(2*digit x)) ≤ x^2 := by
  have := S_pos
  unfold step
  refine ⟨le_min (by omega) ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_),
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)⟩
  rw [mul_comm 2 (digit x), pow_mul]
  exact (show S * (S * (2^digit x)^2) = (S * 2^digit x)^2 by ring).trans_le
    (Nat.pow_le_pow_left (digit_bound h) _)

lemma log_two : logb 2 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

lemma step_log {x : ℕ} (h : S ≤ x) :
    logb 2 ((step x:ℝ)/S) + 2 * digit x ≤ 2 * logb 2 ((x:ℝ)/S) := by
  have hS := S_pos
  have hx := hS.trans_le h
  have hy := hS.trans_le (step_bounds h).1
  have hsq : (step x:ℝ) * (S * 2^(2*digit x)) ≤ (x:ℝ)^2 := by
    exact_mod_cast (step_bounds h).2
  have ht := (logb_le_logb (by norm_num : (1:ℝ)<2)
    (by positivity) (by positivity)).mpr hsq
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, log_two] at ht
  rw [logb_div (by positivity) (by positivity), logb_div (by positivity) (by positivity)]
  push_cast at ht
  linarith only [ht]

lemma bits_le (n : ℕ) {x : ℕ} (h : S ≤ x) :
    (bits n x:ℝ) ≤ 2^n * logb 2 ((x:ℝ)/S) := by
  have hS := S_pos
  induction n generalizing x with
  | zero =>
    simp only [bits, Nat.cast_zero, pow_zero, one_mul]
    exact logb_nonneg (by norm_num) ((one_le_div (by positivity)).mpr (by exact_mod_cast h))
  | succ n ih =>
    rw [bits]
    push_cast
    rw [pow_succ]
    have hi := ih (step_bounds h).1
    have hs := mul_le_mul_of_nonneg_left (step_log h) (by positivity : 0 ≤ (2:ℝ)^n)
    linarith only [hi, hs]

lemma lower_le {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    (lower a b:ℝ)/T ≤ logb 2 ((a:ℝ)/b) := by
  have hS := S_pos
  have hT := T_pos
  have hs : S ≤ a*S/b := (Nat.le_div_iff_mul_le hb).mpr (by
    rw [mul_comm S]
    exact Nat.mul_le_mul_right _ ha)
  have hk := hS.trans_le hs
  have ha' := hb.trans_le ha
  have hq : ((a*S/b:ℕ):ℝ)/S ≤ (a:ℝ)/b := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*S) b
  have hl := (logb_le_logb (by norm_num : (1:ℝ)<2)
    (by positivity) (by positivity)).mpr hq
  refine le_trans ?_ hl
  rw [div_le_iff₀ (by positivity), mul_comm, T, lower]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact bits_le 30 hs

end Original.Later.Binary

end Part

/- Bridge.Paper -/
section Part

/-!
# The paper's exact convention for powers and bit counts

The constructions work with n+1 to cover small inputs. At n ≥ 1 we
can replace n+1 by n with a constant independent of all inputs and
the predicate. The two rows can use the same positive constant.
-/

noncomputable section
namespace CDS.Paper

variable {e : ℝ} {C n r a b : ℕ}

private theorem normalize {x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hxe : x ≤ e) :
    (C : ℝ) * (n + 1 : ℝ) ^ x ≤ (C : ℝ) * 2 ^ e * (n : ℝ) ^ x := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (C : ℝ) * (2*n : ℝ) ^ x :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hx)
        (by positivity)
    _ = (C : ℝ) * 2 ^ x * (n : ℝ) ^ x := by
      rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hxe)
        (by positivity)) (by positivity)

theorem resources {L : ℝ} (hn : 1 ≤ n) (he : 1 ≤ e)
    (hL : (C:ℝ)*2^e ≤ L) (h : Costs C 0 e n r a b) :
    Resources L e n r a b := by
  obtain ⟨ha,hab,hr⟩ := h
  simp only [pow_zero,mul_one] at hab hr
  have u := (normalize (C:=C) hn (sub_nonneg.mpr he) (by linarith : e-1 ≤ e)).trans
    (mul_le_mul_of_nonneg_right hL (by positivity))
  have v := (normalize (C:=C) hn (zero_le_one.trans he) (le_refl e)).trans
    (mul_le_mul_of_nonneg_right hL (by positivity))
  exact ⟨ha.trans u, (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (hab.trans v),
    hab.trans v, hr.trans v⟩

theorem upperAt (he : 1 ≤ e)
    (p : StageBridge.Bounded e ∧ StageBridge.Perfect (e+1)) : UpperAt e := by
  obtain ⟨⟨C,h⟩,⟨D,g⟩⟩ := p
  let L : ℝ := C*2^e + D*2^(e+1) + 1
  have hnC : (0:ℝ) ≤ C*2^e := by positivity
  have hnD : (0:ℝ) ≤ D*2^(e+1) := by positivity
  refine ⟨L, by unfold L; linarith, fun n hn X f => ?_⟩
  obtain ⟨r,a,b,p,hp,hc⟩ := h n hn X f
  obtain ⟨r',a',b',q,hq,hd⟩ := g n hn X f
  exact ⟨⟨r,a,b,p,hp,resources hn he (by unfold L; linarith) hc⟩,
    ⟨r',a',b',q,hq,resources hn (by linarith) (by unfold L; linarith) hd⟩⟩

end CDS.Paper
end

end Part

/- TreeUpgrade.Uniform -/
section Part

noncomputable section

namespace CDS

variable {X Y R A B : Type}

/-- Bob publishes every bit string with the same probability at every address. -/
def Protocol.UniformBob (p : Protocol X Y R A B) : Prop :=
  ∀ y w, Nat.card (p.Fiber y w) * Nat.card B = Nat.card R

namespace EqualFibers
open Compiler
open scoped Classical

variable {n r a b l k : ℕ} {f : X → Input n → Bool}

theorem encode (e : Encoding R A B r a b) {p : Protocol X (Input n) R A B}
    [Fintype B] (hb : Nat.card B = 2^b) (h : p.UniformBob) : (e.encode p).UniformBob := by
  have he : Function.Surjective e.right :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨e.right.injective, by
      rw [Nat.card_eq_fintype_card] at hb; simp [Input, hb]⟩).2
  intro y w
  obtain ⟨v,rfl⟩ := he w
  rw [Nat.card_congr (Bridge.encodeFiber e p y v), Nat.card_congr e.tape,
    show Nat.card (Input b) = Nat.card B by simp [Nat.card_eq_fintype_card, Input] at hb ⊢; omega]
  exact h y v

theorem base {K Z M : Type} [Fintype K] [Fintype Z] [AddCommGroup Z] [Fintype M]
    {u D : ℕ} (data : BaseData f K Z M b u D k) :
    ∃ p : BitProtocol X n (b + u + baseWidth u D k + 40) (baseWidth u D k) b,
      p.ConditionalErrors f (1 / 100) ∧ p.UniformBob := by
  obtain ⟨P⟩ := data.plan_exists
  obtain ⟨e⟩ := P.bits.encoding
  refine ⟨e.encode P.protocol, Bridge.encoding_conditional e (by norm_num) P.errors,
    encode e (by rw [Nat.card_eq_fintype_card]; exact data.cardM) ?_⟩
  intro y w
  rw [← Nat.card_congr (P.fiber y w), Nat.card_prod (α := BaseData.Coins u D k) (β := M)]

theorem amplify_uniform {p : Protocol X Y R A B} (c : GoodCode l k)
    (h : p.UniformBob) [Fintype R] [Fintype B] : (amplify p c).UniformBob := by
  intro y w
  rw [← Nat.card_congr (fiberEquiv p c y w), Nat.card_prod, Nat.card_prod, mul_assoc]
  congr 1
  simp only [Nat.card_eq_fintype_card, Copies, Fintype.card_pi]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by simpa [Nat.card_eq_fintype_card] using h y (w i)

section Hidden

variable {G : Type}

def unused (c : Bool) (t : Selection.Noise G) : G :=
  if t.1 ^^ c then t.2.1 else t.2.2

def noise (c : Bool) (w : Bool × G) (z : G) : Selection.Noise G :=
  (w.1 ^^ c, if w.1 then (z,w.2) else (w.2,z))

theorem noise_spec (c : Bool) (w : Bool × G) (z : G) : Selection.bob c (noise c w z) = w := by
  rcases w with ⟨b,w⟩
  cases b <;> cases c <;> rfl

theorem noise_left (c : Bool) (w : Bool × G) (z : G) : unused c (noise c w z) = z := by
  rcases w with ⟨b,w⟩
  cases b <;> cases c <;> rfl

theorem noise_right (c : Bool) (t : Selection.Noise G) :
    noise c (Selection.bob c t) (unused c t) = t := by
  rcases t with ⟨b,u,v⟩
  cases b <;> cases c <;> rfl

variable [AddCommGroup G]

def maskedFiber (p : Protocol X Y R G B) (target : Target X Y R G)
    (y : Y) (b : B) (w : Bool × G) :
    ((Y × p.Fiber y b) × G) ≃ (masked p target).Fiber y (b,w) where
  toFun t := ⟨((t.1.1,t.1.2.val),noise (decide (t.1.1=y)) w t.2),
    Prod.ext t.1.2.property (noise_spec _ _ _)⟩
  invFun t := ((t.val.1.1, ⟨t.val.1.2, congrArg Prod.fst t.property⟩),
    unused (decide (t.val.1.1=y)) t.val.2)
  left_inv t := by simp [noise_left]
  right_inv t := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hh : Selection.bob (decide (t.val.1.1=y)) t.val.2 = w := congrArg Prod.snd t.property
    change noise _ w _ = _
    exact (congrArg (fun q => noise _ q _) hh.symm).trans (noise_right _ _)

theorem masked_uniform {p : Protocol X Y R G B} (target : Target X Y R G)
    (h : p.UniformBob) : (masked p target).UniformBob := by
  rintro y ⟨b,w⟩
  rw [← Nat.card_congr (maskedFiber p target y b w)]
  simp only [Nat.card_prod, Selection.Noise]
  rw [← h y b]
  ring

end Hidden

/-- The extra word selected by Bob in the perfect repair is uniform,
independently of all the original messages and of the hidden guess. -/
theorem compile {p : BitProtocol X n r a b}
    (he : p.ConditionalErrors f (1 / 100)) (hu : p.UniformBob) :
    let l := 40 * (n + 1)
    let w := l * a + 2
    ∃ q : BitProtocol X n (l*r + 20*(n+1) + n + 1 + 2*w) (2*w) (l*b + w + 1),
      q.Perfect f ∧ q.UniformBob := by
  intro l w
  have hc : Nonempty (GoodCode l (20 * (n + 1))) := by
    rw [show l = 10 * (4 * (n + 1)) by unfold l; ring,
        show 20 * (n + 1) = 5 * (4 * (n + 1)) by ring]
    exact Code.exists_code (by omega)
  obtain ⟨c⟩ := hc
  have hem : Nonempty (((Fin l → Input a) × Bool × Bit) ↪ Word w) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Input, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ZMod.card]
    exact le_of_eq (by unfold w; ring)
  obtain ⟨e⟩ := hem
  have hl : l = 20 * (2 * (n + 1)) := by unfold l; ring
  have hamp := amplify_errors p c hl f he
  have hY : (Fintype.card (Input n) : ℝ) = 2 ^ n := by simp
  have hY1 : 1 ≤ Fintype.card (Input n) := Fintype.card_pos
  obtain ⟨target, hperf⟩ := perfect (repair (amplify p c) f) e f
    (repair_correct (amplify p c) f)
    (repair_private (amplify p c) f (by positivity) hamp)
    (by rw [Nat.cast_sub hY1, Nat.cast_one, hY]; exact numbers n)
  let q := masked (embed (repair (amplify p c) f) e) target
  have hq : q.UniformBob := masked_uniform target (amplify_uniform c hu)
  have hB : Nat.card ((Fin l → Input b) × Bool × Word w) = 2^(l*b + w + 1) := by
    simp only [Nat.card_eq_fintype_card, Input, Word, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, ZMod.card]
    ring
  have hbits : q.Bits (l*r + 20*(n+1) + n + 1 + 2*w) (2*w) (l*b + w + 1) := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, hB.le⟩
    · simp only [Nat.card_eq_fintype_card, Selection.Noise, Input, Word, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
      ring
    · simp only [Nat.card_eq_fintype_card, Word, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
      exact le_of_eq (by ring)
  obtain ⟨enc⟩ := hbits.encoding
  exact ⟨enc.encode q, enc.perfect hperf, encode enc hB hq⟩

end EqualFibers
end CDS

end

end Part

namespace CDS.Paper

def FourPhase : Prop := UpperAt 2.28791035

end CDS.Paper

/- Pulse.Rates.Geometry -/
section Part

/-!
# Four consecutive intervals

The primitive of four constant slopes is affine between the three
breakpoints. When the slopes decrease, it is concave. We use both facts
to extend the packing inequalities from the five ends of the intervals
to the whole schedule, even when the argument lies in an earlier phase.
-/



noncomputable section
namespace CDS.Pulse.Rates

/-- End of the first phase. -/
def a : ℝ := 0.38078680
/-- End of the ordinary prefix. -/
def p : ℝ := 0.93116510
/-- End of the fourth phase. The third phase ends at one. -/
def K : ℝ := 3.47330439

theorem a_pos : 0 < a := by norm_num [a]
theorem a_lt_p : a < p := by norm_num [a, p]
theorem p_lt_one : p < 1 := by norm_num [p]
theorem one_lt_K : 1 < K := by norm_num [K]
theorem K_pos : 0 < K := zero_lt_one.trans one_lt_K

/-- Cumulative value at time t for four slopes u, v, w and z.
Extend the first and fourth slopes to the left and right. -/
def acc (u v w z t : ℝ) : ℝ :=
  u * min t a + v * (min t p - min t a) + w * (min t 1 - min t p) + z * (t - min t 1)

variable {u v w z t r s : ℝ}

theorem acc_continuous (u v w z : ℝ) : Continuous (acc u v w z) := by
  unfold acc
  fun_prop

theorem acc_first (h : t ≤ a) : acc u v w z t = u*t := by
  have ht := h.trans a_lt_p.le
  simp [acc, min_eq_left h, min_eq_left ht, min_eq_left (ht.trans p_lt_one.le)]

theorem acc_second (h : a ≤ t) (h' : t ≤ p) :
    acc u v w z t = u*a + v*(t-a) := by
  simp [acc, min_eq_right h, min_eq_left h', min_eq_left (h'.trans p_lt_one.le)]

theorem acc_third (h : p ≤ t) (h' : t ≤ 1) :
    acc u v w z t = u*a + v*(p-a) + w*(t-p) := by
  simp [acc, min_eq_right (a_lt_p.le.trans h), min_eq_right h, min_eq_left h']

theorem acc_fourth (h : 1 ≤ t) :
    acc u v w z t = u*a + v*(p-a) + w*(1-p) + z*(t-1) := by
  have ht := p_lt_one.le.trans h
  simp [acc, min_eq_right (a_lt_p.le.trans ht), min_eq_right ht, min_eq_right h]

@[simp] theorem acc_zero : acc u v w z 0 = 0 := by
  rw [acc_first a_pos.le, mul_zero]

private theorem min_width {b c : ℝ} (h : r ≤ s) (h' : b ≤ c) :
    0 ≤ (min s c - min s b) - (min r c - min r b) := by
  simp only [min_def]
  split_ifs <;> linarith

/-- A common lower bound for all slopes is a lower bound for every
secant slope. -/
theorem acc_lower {m : ℝ} (hu : m ≤ u) (hv : m ≤ v) (hw : m ≤ w) (hz : m ≤ z)
    (hrs : r ≤ s) :
    m * (s-r) ≤ acc u v w z s - acc u v w z r := by
  have ha := sub_nonneg.mpr (min_le_min_right a hrs)
  have hb := min_width hrs a_lt_p.le
  have hc := min_width hrs p_lt_one.le
  have hd : 0 ≤ (s - min s 1) - (r - min r 1) := by
    simp only [min_def]
    split_ifs <;> linarith
  unfold acc
  linarith only [mul_le_mul_of_nonneg_right hu ha, mul_le_mul_of_nonneg_right hv hb,
    mul_le_mul_of_nonneg_right hw hc, mul_le_mul_of_nonneg_right hz hd]

theorem acc_upper {m : ℝ} (hu : u ≤ m) (hv : v ≤ m) (hw : w ≤ m) (hz : z ≤ m)
    (hrs : r ≤ s) :
    acc u v w z s - acc u v w z r ≤ m * (s-r) := by
  have h := acc_lower (neg_le_neg hu) (neg_le_neg hv) (neg_le_neg hw) (neg_le_neg hz) hrs
  unfold acc at h ⊢
  linarith only [h]

private theorem min_concave {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i + j = 1)
    (b r s : ℝ) :
    i * min r b + j * min s b ≤ min (i*r + j*s) b := by
  refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left r b) hi)
    (mul_le_mul_of_nonneg_left (min_le_left s b) hj)) ?_
  calc
    _ ≤ i*b + j*b := add_le_add (mul_le_mul_of_nonneg_left (min_le_right r b) hi)
        (mul_le_mul_of_nonneg_left (min_le_right s b) hj)
    _ = b := by rw [← add_mul, h, one_mul]

theorem acc_concave (huv : v ≤ u) (hvw : w ≤ v) (hwz : z ≤ w)
    {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i + j = 1) (r s : ℝ) :
    i * acc u v w z r + j * acc u v w z s ≤ acc u v w z (i*r+j*s) := by
  have h₁ := mul_le_mul_of_nonneg_left (min_concave hi hj h a r s) (sub_nonneg.mpr huv)
  have h₂ := mul_le_mul_of_nonneg_left (min_concave hi hj h p r s) (sub_nonneg.mpr hvw)
  have h₃ := mul_le_mul_of_nonneg_left (min_concave hi hj h 1 r s) (sub_nonneg.mpr hwz)
  unfold acc
  linarith only [h₁,h₂,h₃]

/-- The open interval contains none of the breakpoints. -/
def Unbroken (r s : ℝ) : Prop :=
  (s ≤ a ∨ a ≤ r) ∧ (s ≤ p ∨ p ≤ r) ∧ (s ≤ 1 ∨ 1 ≤ r)

private theorem min_mix {i j b : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i+j=1)
    (hrs : r ≤ s) (hb : s ≤ b ∨ b ≤ r) :
    min (i*r + j*s) b = i * min r b + j * min s b := by
  rcases hb with hl | hr
  · have htt : i*r + j*s ≤ b := by
      calc
        _ ≤ i*b + j*b := add_le_add (mul_le_mul_of_nonneg_left (hrs.trans hl) hi)
            (mul_le_mul_of_nonneg_left hl hj)
        _ = b := by rw [← add_mul, h, one_mul]
    rw [min_eq_left htt, min_eq_left hl, min_eq_left (hrs.trans hl)]
  · have htt : b ≤ i*r + j*s := by
      calc
        _ = i*b + j*b := by rw [← add_mul, h, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hr hi)
            (mul_le_mul_of_nonneg_left (hr.trans hrs) hj)
    rw [min_eq_right htt, min_eq_right hr, min_eq_right (hr.trans hrs), ← add_mul, h, one_mul]

theorem acc_mix (u v w z : ℝ) {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i+j=1)
    (hrs : r ≤ s) (hb : Unbroken r s) :
    acc u v w z (i*r+j*s) = i * acc u v w z r + j * acc u v w z s := by
  unfold acc
  rw [min_mix hi hj h hrs hb.1, min_mix hi hj h hrs hb.2.1, min_mix hi hj h hrs hb.2.2]
  ring

theorem bracket (ht : 0 ≤ t) (ht' : t ≤ K) :
    ∃ r s, r < s ∧ r ≤ t ∧ t ≤ s ∧ Unbroken r s ∧
      (r = 0 ∨ r = a ∨ r = p ∨ r = 1) ∧ (s = a ∨ s = p ∨ s = 1 ∨ s = K) := by
  by_cases ha : t ≤ a
  · exact ⟨0, a, a_pos, ht, ha, by norm_num [Unbroken, a, p], .inl rfl, .inl rfl⟩
  by_cases hp : t ≤ p
  · exact ⟨a, p, a_lt_p, (le_of_not_ge ha), hp, by norm_num [Unbroken, a, p],
      .inr (.inl rfl), .inr (.inl rfl)⟩
  by_cases h : t ≤ 1
  · exact ⟨p, 1, p_lt_one, (le_of_not_ge hp), h, by norm_num [Unbroken, a, p],
      .inr (.inr (.inl rfl)), .inr (.inr (.inl rfl))⟩
  exact ⟨1, K, one_lt_K, (le_of_not_ge h), ht', by norm_num [Unbroken, a, p, K],
    .inr (.inr (.inr rfl)), .inr (.inr (.inr rfl))⟩

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.Log -/
section Part

/-!
# Logarithms for the four phases

The numerical inputs are enclosed by rounding down while extracting 50
binary digits. An upper bound comes from a second lower bound for the
complementary logarithm. All integer evaluations use kernel reduction.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Real

/-- Gain from a field of size four instead of two. -/
def c : ℝ := logb 2 (3/2)

/-- Further gain from a field of size eight. -/
def e : ℝ := logb 2 (7/6)

/-- Proposal continuation probability for 24-bit tickets. -/
def d : ℝ := 1 - 2⁻¹ ^ (24:ℕ)

/-- Loss per frozen level from using the proposal continuation law. -/
def η : ℝ := -logb 2 d

section
open Original.Later.Binary

set_option maxHeartbeats 1800000 in
private theorem floor_log {a b k : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (hk : bits 50 (a*S / b) = k) :
    (k:ℝ) ≤ 2^50 * logb 2 ((a:ℝ)/b) := by
  have hs : S ≤ a*S/b := (Nat.le_div_iff_mul_le hb).mpr (by
    rw [mul_comm S]
    exact Nat.mul_le_mul_right _ ha)
  have hS := S_pos
  have ht := hS.trans_le hs
  have hq : (↑(a*S/b:ℕ):ℝ)/S ≤ (a:ℝ)/b := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self (a*S) b
  rw [← hk]
  exact (bits_le 50 hs).trans (mul_le_mul_of_nonneg_left
    (logb_le_logb_of_le (by norm_num) (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hS)) hq) (by positivity))

set_option maxHeartbeats 1800000 in
private theorem enclose {a b l u : ℕ} (hb : 0 < b) (ha : b ≤ a) (ha' : a ≤ 2*b)
    (hl : bits 50 (a*S/b) = l) (hu : bits 50 (2*b*S/a) = u) :
    (l:ℝ) ≤ 2^50 * logb 2 ((a:ℝ)/b) ∧
    (u:ℝ) ≤ 2^50 * (1 - logb 2 ((a:ℝ)/b)) := by
  have h := hb.trans_le ha
  have hu' := floor_log h ha' hu
  push_cast at hu'
  rw [logb_div (mul_pos (by norm_num) (Nat.cast_pos.mpr hb)).ne' (Nat.cast_pos.mpr h).ne', logb_mul (by norm_num) (Nat.cast_pos.mpr hb).ne',
    log_two] at hu'
  refine ⟨floor_log hb ha hl, ?_⟩
  rw [logb_div (Nat.cast_pos.mpr h).ne' (Nat.cast_pos.mpr hb).ne']
  linarith only [hu']

theorem c_bounds : 0.58496250072115 < c ∧ c < 0.58496250072116 := by
  have h := enclose (a:=3) (b:=2) (l:=658609225068378) (u:=467290681774244)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  push_cast at h
  unfold c
  constructor <;> linarith only [h.1, h.2]

theorem e_bounds : 0.22239242133644 < e ∧ e < 0.22239242133645 := by
  have h := enclose (a:=7) (b:=6) (l:=250391606465212) (u:=875508300377410)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  push_cast at h
  unfold e
  constructor <;> linarith only [h.1, h.2]

theorem η_bounds : 0 < η ∧ η < 0.000000086 := by
  have h := enclose (a:=16777216) (b:=16777215) (l:=96817628) (u:=1125899810024994)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  push_cast at h
  rw [η, d, show (1 - 2⁻¹ ^ (24:ℕ) : ℝ) = (16777216 / 16777215)⁻¹ by norm_num,
    logb_inv, neg_neg]
  constructor <;> linarith only [h.1, h.2]

end

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.Slopes -/
section Part

/-!
# The strict four-phase schedule

The first two phases use ordinary continuation probabilities 3/4 and
7/8 in proportion 93289979 to 6710021, then 3/4 alone. The tail has two different
mixtures of fields of size two and four. Its continuation probability
within a phase is constant, independent of the field size.
-/



noncomputable section
namespace CDS.Pulse.Rates

/-- Proportion of four-symbol fields in the first part of the tail. -/
def f : ℝ := 0.85474701
/-- Proportion of four-symbol fields in the second part of the tail. -/
def g : ℝ := 0.64076007

/-- The four slopes of minus the binary log of ordinary survival. -/
def x₁ : ℝ := 1 - c - e*0.06710021
def x₂ : ℝ := 1 - c
def x₃ : ℝ := 0.00001
def x₄ : ℝ := 0.25035867

/-- Cumulative log alphabet size less one per level. -/
def S : ℝ → ℝ := acc (1.06710021) 1 f g
/-- Cumulative negative binary log of passing a uniform field. -/
def B : ℝ → ℝ := acc x₁ x₂ (1-f*c) (1-g*c)
/-- Cumulative negative binary log of ordinary continuation. -/
def X : ℝ → ℝ := acc x₁ x₂ x₃ x₄
def G (t : ℝ) : ℝ := t - B t
def F (t : ℝ) : ℝ := S t - B t
def Z (t : ℝ) : ℝ := S t - 2*X t
/-- Additional log trial count over the number of levels. -/
def D : ℝ := B p + 2*(B K - B p) - (K - p)

def f₁ : ℝ := 1.06710021 - x₁
def f₂ : ℝ := 1 - x₂
def f₃ : ℝ := f - (1-f*c)
def f₄ : ℝ := g - (1-g*c)

theorem F_acc : F = acc f₁ f₂ f₃ f₄ := by
  funext t
  unfold F S B acc f₁ f₂ f₃ f₄
  ring

@[simp] theorem X_zero : X 0 = 0 := acc_zero
@[simp] theorem B_zero : B 0 = 0 := acc_zero
@[simp] theorem S_zero : S 0 = 0 := acc_zero
@[simp] theorem F_zero : F 0 = 0 := by simp [F]
@[simp] theorem Z_zero : Z 0 = 0 := by simp [Z]

theorem X_continuous : Continuous X := acc_continuous ..

theorem x₁_bounds : 0.40011492100 < x₁ ∧ x₁ < 0.40011492120 := by
  unfold x₁
  constructor <;> linarith only [c_bounds.1, c_bounds.2, e_bounds.1, e_bounds.2]

theorem x₂_bounds : 0.41503 < x₂ ∧ x₂ < 0.41504 := by
  unfold x₂
  constructor <;> linarith only [c_bounds.1, c_bounds.2]

theorem tail_slopes :
    (0 < x₃ ∧ x₃ < 1-f*c ∧ x₃ + 2*(f*c) < 1) ∧
    (0 < x₄ ∧ x₄ < 1-g*c ∧ x₄ + 2*(g*c) < 1) := by
  unfold x₃ x₄ f g
  refine ⟨⟨by norm_num, ?_, ?_⟩, ⟨by norm_num, ?_, ?_⟩⟩ <;> linarith only [c_bounds.2]

theorem F_slopes : 0 < f₄ ∧ f₄ < f₃ ∧ f₃ < f₂ ∧ f₂ < f₁ ∧ f₁ < 1 := by
  unfold f₁ f₂ f₃ f₄ f g x₁ x₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [c_bounds.1, c_bounds.2, e_bounds.1, e_bounds.2]

theorem F_concave {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i + j = 1) (r s : ℝ) :
    i * F r + j * F s ≤ F (i*r+j*s) := by
  obtain ⟨-,h₄,h₃,h₂,-⟩ := F_slopes
  rw [F_acc]
  exact acc_concave h₂.le h₃.le h₄.le hi hj h r s

theorem F_increments {r s : ℝ} (hrs : r ≤ s) :
    f₄ * (s-r) ≤ F s - F r ∧ F s - F r ≤ s-r := by
  obtain ⟨-,h₄,h₃,h₂,h₁⟩ := F_slopes
  rw [F_acc]
  refine ⟨acc_lower (h₄.le.trans (h₃.le.trans h₂.le)) (h₄.le.trans h₃.le)
    h₄.le le_rfl hrs, ?_⟩
  have h := h₂.le.trans h₁.le
  exact (acc_upper h₁.le h (h₃.le.trans h) (h₄.le.trans (h₃.le.trans h)) hrs).trans_eq
    (one_mul _)

theorem F_strictMono : StrictMono F := by
  intro r s hrs
  exact sub_pos.mp ((mul_pos F_slopes.1 (sub_pos.mpr hrs)).trans_le
    (F_increments hrs.le).1)

theorem X_increments {r s : ℝ} (hrs : r ≤ s) :
    0.00001 * (s-r) ≤ X s - X r ∧ X s - X r ≤ 0.5*(s-r) := by
  exact ⟨acc_lower (by linarith only [x₁_bounds.1]) (by linarith only [x₂_bounds.1])
    le_rfl (by norm_num [x₄]) hrs,
    acc_upper (by linarith only [x₁_bounds.2]) (by linarith only [x₂_bounds.2])
      (by norm_num [x₃]) (by norm_num [x₄]) hrs⟩

theorem X_strictMono : StrictMono X := by
  intro r s hrs
  exact sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr hrs)).trans_le (X_increments hrs.le).1)

theorem X_bounds {t : ℝ} (h : 0 < t) : 0 < X t ∧ X t < t := by
  obtain ⟨hl,hu⟩ := X_increments h.le
  rw [X_zero] at hl hu
  constructor <;> linarith only [hl,hu,h]

theorem X_prefix {t : ℝ} (ht : t ≤ p) : X t = B t := by
  unfold X B acc
  rw [min_eq_left ht, min_eq_left (ht.trans p_lt_one.le)]
  ring

/-- Cumulative inverse moment test. On the prefix the survival and
uniform costs agree. On the tail the inverse moment loses at least
one hundred-millionth of a bit per level on average in each phase. -/
theorem inverse_margin {r s : ℝ} (hr : p ≤ r) (hrs : r ≤ s) :
    X s - X r + 2*(G s - G r) ≤ (1-0.00000001)*(s-r) := by
  have h₃ : x₃ + 2*(f*c) ≤ 1-0.00000001 := by
    unfold x₃ f
    linarith only [c_bounds.2]
  have h₄ : x₄ + 2*(g*c) ≤ 1-0.00000001 := by
    unfold x₄ g
    linarith only [c_bounds.2]
  have hd : 0 ≤ (s - min s 1) - (r - min r 1) := by
    simp only [min_def]
    split_ifs <;> linarith
  have hm := sub_nonneg.mpr (min_le_min_right 1 hrs)
  unfold G X B acc
  rw [min_eq_right (a_lt_p.le.trans (hr.trans hrs)), min_eq_right (hr.trans hrs),
    min_eq_right (a_lt_p.le.trans hr), min_eq_right hr]
  linarith only [mul_le_mul_of_nonneg_right h₃ hm, mul_le_mul_of_nonneg_right h₄ hd]

theorem X_le_B (t : ℝ) : X t ≤ B t := by
  rcases le_total t p with ht | ht
  · exact (X_prefix ht).le
  have h := inverse_margin le_rfl ht
  have hx := (X_increments ht).2
  unfold G at h
  linarith only [h,hx,X_prefix (le_refl p),ht]

theorem overhead : 0.287910344 < D/K ∧ D/K < 0.287910345 := by
  rw [lt_div_iff₀ K_pos, div_lt_iff₀ K_pos]
  unfold D B
  rw [acc_fourth one_lt_K.le, acc_second a_lt_p.le le_rfl]
  unfold a p K x₁ x₂ f g
  constructor <;> linarith only [c_bounds.1,c_bounds.2,e_bounds.1,e_bounds.2]

theorem X_end_lt_D : X K < D := by
  have h := inverse_margin le_rfl (p_lt_one.le.trans one_lt_K.le)
  unfold G at h
  unfold D
  linarith only [h,X_prefix (le_refl p),p_lt_one,one_lt_K]

end CDS.Pulse.Rates

end

end Part

/- Pulse.Independent.Level -/
section Part

/-!
# One level of the independent middle-pulse experiment

The reference law fixes the candidate field in the message. Each history has
its own visible shift. Its effective syndrome is uniform, with `none` denoting
zero and `some j` denoting the nonzero label `j`. A full sample retains the
syndromes below all children, even the ones the reader never visits.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

structure Level where
  r : ℕ
  hr : 0 < r
  q : ℝ
  hq : 0 < q
  hq' : q < 1

namespace Level

abbrev Label (l : Level) := Fin l.r
abbrev Sample (l : Level) (A : Type) := Option l.Label × (l.Label → A)

def M (l : Level) : ℝ := l.r + 1
def Q (l : Level) : ℝ := l.r / l.M
def c (l : Level) : ℝ := l.q / (2 * l.Q)
def stop (l : Level) : ℝ := l.M * (1 - l.q)
def v (l : Level) : ℝ := l.q / 2

variable (l : Level)

theorem M_pos : 0 < l.M := by unfold M; positivity
theorem r_pos : 0 < (l.r : ℝ) := by exact_mod_cast l.hr
theorem Q_pos : 0 < l.Q := div_pos l.r_pos l.M_pos
theorem Q_lt : l.Q < 1 := (div_lt_one l.M_pos).mpr (by unfold M; linarith)
theorem c_pos : 0 < l.c := div_pos l.hq (mul_pos (by norm_num) l.Q_pos)
theorem stop_pos : 0 < l.stop := mul_pos l.M_pos (sub_pos.mpr l.hq')
theorem v_pos : 0 < l.v := half_pos l.hq

theorem Q_c : l.Q * l.c = l.v := by
  have hp := l.Q_pos
  unfold c v
  field_simp

theorem balanced_c (hb : l.q = l.Q) : l.c = 1 / 2 := by
  have hp := l.Q_pos
  unfold c
  rw [hb]
  field_simp

theorem balanced_stop (hb : l.q = l.Q) : l.stop = 1 := by
  have hp := l.M_pos
  unfold stop
  rw [hb]
  unfold Q
  field_simp
  unfold M
  ring

theorem center : l.stop + l.c * l.r = 1 + l.r * (1 - l.c) := by
  have h := l.Q_c
  unfold Q v at h
  have hm := l.M_pos
  field_simp at h
  unfold stop
  unfold M at *
  linarith

variable {A : Type}

/-- Ordinary density above a collection of child densities. A continued
zero flips the corrected state. A stop contributes only at zero. -/
def node (f : Bool → A → ℝ) (h : Bool) (x : l.Sample A) : ℝ :=
  match x.1 with
  | none => l.stop + l.c * ∑ j, f (!h) (x.2 j)
  | some j => l.c * f h (x.2 j)

/-- Reader follows only the nonzero labels. -/
def read (hit : A → Bool) (x : l.Sample A) : Bool :=
  match x.1 with
  | none => false
  | some j => hit (x.2 j)

theorem node_nonneg {f : Bool → A → ℝ} (hf : ∀ h a, 0 ≤ f h a)
    (h : Bool) (x : l.Sample A) : 0 ≤ l.node f h x := by
  rcases x with ⟨_ | j,v⟩
  · exact add_nonneg l.stop_pos.le (mul_nonneg l.c_pos.le
      (sum_nonneg fun i _ => hf _ (v i)))
  · exact mul_nonneg l.c_pos.le (hf _ (v j))

theorem node_pos {f : Bool → A → ℝ} (hf : ∀ h a, 0 ≤ f h a)
    (hp : ∀ a, 0 < f false a) (x : l.Sample A) : 0 < l.node f false x := by
  rcases x with ⟨_ | j,v⟩
  · exact add_pos_of_pos_of_nonneg l.stop_pos (mul_nonneg l.c_pos.le
      (sum_nonneg fun i _ => hf _ (v i)))
  · exact mul_pos l.c_pos (hp (v j))

variable [Fintype A]

theorem avg (f : l.Sample A → ℝ) :
    (𝔼 w, f w) = ((𝔼 z, f (none, z)) + ∑ j, 𝔼 z, f (some j, z)) / l.M := by
  rw [Tree.avg_prod, Fintype.expect_eq_sum_div_card, Fintype.sum_option,
    Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, M]

theorem avg_le {f : l.Sample A → ℝ} {a b : ℝ}
    (h₀ : (𝔼 z, f (none, z)) ≤ a)
    (h₁ : ∀ j, (𝔼 z, f (some j, z)) ≤ b) :
    (𝔼 w, f w) ≤ (a + l.r * b) / l.M := by
  rw [l.avg]
  refine div_le_div_of_nonneg_right (add_le_add h₀ ?_) l.M_pos.le
  simpa [Label] using sum_le_sum (s := univ) (fun i _ => h₁ i)

variable [Nonempty A]

theorem node_mean {f : Bool → A → ℝ} (hf : ∀ h, (𝔼 a, f h a) = 1) (h : Bool) :
    (𝔼 w, l.node f h w) = 1 := by
  rw [l.avg]
  simp only [node, expect_add_distrib, Fintype.expect_const, ← mul_expect,
    expect_sum_comm, Tree.avg_coord, hf, sum_const, card_univ, Label, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [div_eq_iff l.M_pos.ne']
  have hc := l.center
  unfold M at *
  linarith

end Level

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]

theorem mean_pair {i j : I} (hne : i ≠ j) (f : A → ℝ) :
    (𝔼 z : I → A, f (z i) * f (z j)) = (𝔼 a, f a) ^ 2 := by
  simpa only [prod_insert (notMem_singleton.mpr hne), prod_singleton, sq] using
    Tree.avg_pi_on (A := A) {i, j} (fun _ => f)

theorem mean_sum_sq (f : A → ℝ) (hf : (𝔼 a, f a) = 0) :
    (𝔼 z : I → A, (∑ i, f (z i)) ^ 2) =
      (Fintype.card I : ℝ) * (𝔼 a, f a ^ 2) := by
  have hh (i : I) : (∑ j, 𝔼 z : I → A, f (z j) * f (z i)) = 𝔼 a, f a ^ 2 := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp only [← sq]
      exact Tree.avg_coord i (fun a => f a ^ 2)
    · intro j _ hj
      rw [mean_pair hj, hf]
      norm_num
  simp only [sq (∑ _, _), sum_mul, mul_sum, expect_sum_comm, hh, sum_const,
    card_univ, nsmul_eq_mul]

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Model -/
section Part

/-!
# The independent middle-pulse experiment

The reference law includes all visible effective shifts. At a fixed field
of Alice's word, translation by the public shift makes each syndrome uniform,
independently at every history. `Sample` records this tree of effective
syndromes. The first Boolean of `Full` is true on a leading match.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

def Sample : List Level → Type
  | [] => Bool
  | l :: ls => l.Sample (Sample ls)

instance instSampleFintype : ∀ ls : List Level, Fintype (Sample ls)
  | [] => inferInstanceAs (Fintype Bool)
  | l :: ls =>
    letI := instSampleFintype ls
    inferInstanceAs (Fintype (l.Sample (Sample ls)))

instance instSampleNonempty : ∀ ls : List Level, Nonempty (Sample ls)
  | [] => inferInstanceAs (Nonempty Bool)
  | l :: ls =>
    letI := instSampleNonempty ls
    inferInstanceAs (Nonempty (l.Sample (Sample ls)))

abbrev Full (ls : List Level) := Bool × Sample ls

/-- State one forces a terminal zero. State zero sends a fair bit. -/
def terminal (h b : Bool) : ℝ := if h then (if b then 0 else 2) else 1

/-- Ordinary suffix density with incoming corrected state `h`. -/
def density : (ls : List Level) → Bool → Sample ls → ℝ
  | [] => terminal
  | l :: ls => l.node (density ls)

/-- Secret one replaces the entire tail by uniform fields with probability
`u`, independent of the current state and of the reader's inferred path. -/
def active : (pre tail : List Level) → ℝ → Bool → Sample (pre ++ tail) → ℝ
  | [], tail, u => fun h w => (1 - u) * density tail h w + u
  | l :: ls, tail, u => l.node (active ls tail u)

/-- Leading match preserves the state. Leading mismatch flips the state on
entry and also includes all rejected trials. -/
def enter {A : Type} (γ : ℝ) (f : Bool → A → ℝ) (h : Bool) (x : Bool × A) : ℝ :=
  if x.1 then γ * f h x.2 else 2 * (1 - γ) + γ * f (!h) x.2

/-- One complete trial, with secret `s` and predicate value `h`. -/
def single (pre tail : List Level) (γ u : ℝ) (s h : Bool) : Full (pre ++ tail) → ℝ :=
  enter γ (if s then active pre tail u else density (pre ++ tail)) h

def hit : (ls : List Level) → Sample ls → Bool
  | [] => id
  | l :: ls => l.read (hit ls)

def accepts (ls : List Level) (w : Full ls) : Bool := w.1 && hit ls w.2

def V (pre : List Level) : ℝ := (pre.map Level.v).prod
def ρ (tail : List Level) : ℝ := (tail.map Level.Q).prod

def Balanced (pre : List Level) : Prop := ∀ l ∈ pre, l.q = l.Q

/-- Bound on the variance of either ordinary suffix density. -/
def variance : List Level → ℝ
  | [] => 1
  | l :: ls => l.r * (1 - l.c)^2 + (2 * l.Q * l.c^2) * variance ls

/-- Bound on the inverse moment of the ordinary state-zero density. -/
def inverse : List Level → ℝ
  | [] => 1
  | l :: ls => 1 / (l.M * l.stop) + (l.Q / l.c) * inverse ls

/-- Single-trial upper bound for the mean squared likelihood change relative
to the secret-zero law on a false input. We use `γ ≤ 1/2`. -/
def price (pre tail : List Level) (γ u : ℝ) : ℝ :=
  γ * u^2 * V pre * (inverse tail + (pre.length + 1 : ℝ) * variance tail)

/-- Probability that one trial accepts secret one on a true input. -/
def signal (pre tail : List Level) (γ u : ℝ) : ℝ :=
  γ * V pre * u * ρ tail / 4

def Correct (pre tail : List Level) (γ u : ℝ) (T : ℕ) : Prop :=
  ∀ s : Bool, (𝔼 w : Fin T → Full (pre ++ tail),
    (∏ i, single pre tail γ u s true (w i)) *
      (if (decide (∃ i, accepts (pre ++ tail) (w i) = true)) = s then 0 else 1)) ≤ 1/10000

def Private (pre tail : List Level) (γ u : ℝ) (T : ℕ) : Prop :=
  (𝔼 w : Fin T → Full (pre ++ tail),
    |(∏ i, single pre tail γ u false false (w i)) -
      (∏ i, single pre tail γ u true false (w i))|) ≤ 1/5000

end CDS.Pulse.Independent

end

end Part

/- Pulse.Rates.Fields -/
section Part

/-!
# Realizing the six field types

The nominal continuation probabilities may be real. They occur in
backward weights, whereas the proposal always uses 24 fair bits.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent Real

def sCost (l : Level) : ℝ := logb 2 l.M - 1
def bCost (l : Level) : ℝ := -logb 2 l.Q
def xCost (l : Level) : ℝ := -logb 2 l.q

/-- All label counts divide the number of nonzero tickets. -/
def Alphabet (l : Level) : Prop := l.r = 1 ∨ l.r = 3 ∨ l.r = 7

def Legal (l : Level) : Prop := Alphabet l ∧ 1/2 ≤ l.q ∧ 0.00001 ≤ xCost l

theorem Alphabet.divides {l : Level} (h : Alphabet l) : l.r ∣ 2^24 - 1 := by
  rcases h with h | h | h <;> rw [h] <;> decide

theorem d_eq : d = 1 - ((2:ℝ)^24)⁻¹ := by rw [d, inv_pow]
theorem d_pos : 0 < d := by norm_num [d]
theorem d_lt : d < 1 := by norm_num [d]

theorem Legal.q_lt {l : Level} (h : Legal l) : l.q < d := by
  rw [← logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) l.hq d_pos]
  have h₁ := h.2.2
  have h₂ := η_bounds.2
  unfold xCost at h₁
  unfold η at h₂
  linarith only [h₁,h₂]

theorem Legal.soften {l : Level} (h : Legal l) : l.q^2 / d < 1 := by
  rw [div_lt_one d_pos]
  rw [sq]
  exact (mul_lt_of_lt_one_right l.hq l.hq').trans h.q_lt

theorem Q_half (l : Level) : 1/2 ≤ l.Q := by
  rw [Level.Q, le_div_iff₀ l.M_pos, Level.M]
  have h : (1:ℝ) ≤ l.r := by exact_mod_cast l.hr
  linarith only [h]

theorem moment_lt (l : Level) : l.q^2 < 2*l.Q := by
  have hu := pow_lt_one₀ l.hq.le l.hq' (by norm_num : (2:ℕ) ≠ 0)
  linarith only [hu,Q_half l]

theorem square_lt (l : Level) : 2*l.Q*l.c^2 < 1 := by
  have hp := l.Q_pos
  unfold Level.c
  field_simp
  linarith only [moment_lt l]

theorem q_floor {x : ℝ} (h : x ≤ 1) : 1/2 ≤ (2:ℝ)^(-x) := by
  rw [show (1/2:ℝ) = (2:ℝ)^(-(1:ℝ)) by norm_num]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)

def tailField (r : ℕ) (hr : 0 < r) (x : ℝ) (hx : 0 < x) : Level :=
  ⟨r, hr, (2:ℝ)^(-x), by positivity,
   Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hx)⟩

def small : Level := ⟨3, by decide, 3/4, by norm_num, by norm_num⟩
def large : Level := ⟨7, by decide, 7/8, by norm_num, by norm_num⟩
def thirdTwo : Level := tailField 1 (by decide) x₃ tail_slopes.1.1
def thirdFour : Level := tailField 3 (by decide) x₃ tail_slopes.1.1
def lastTwo : Level := tailField 1 (by decide) x₄ tail_slopes.2.1
def lastFour : Level := tailField 3 (by decide) x₄ tail_slopes.2.1

theorem small_eq : small.q = small.Q := by norm_num [small, Level.Q, Level.M]
theorem large_eq : large.q = large.Q := by norm_num [large, Level.Q, Level.M]

theorem log_two : logb 2 2 = 1 := Original.Later.Binary.log_two

private theorem log_three_fourths : -logb 2 (3/4) = 1-c := by
  rw [show (3/4:ℝ) = (3/2)/2 by norm_num, logb_div (by norm_num) (by norm_num), log_two, c]
  ring

private theorem log_seven_eighths : -logb 2 (7/8) = 1-c-e := by
  rw [show (7/8:ℝ) = (7/6)*(3/4) by norm_num, logb_mul (by norm_num) (by norm_num), e]
  linarith only [log_three_fourths]

theorem small_legal : Legal small := by
  refine ⟨.inr (.inl rfl), by norm_num [small], ?_⟩
  change 0.00001 ≤ -logb 2 (3/4)
  rw [log_three_fourths]
  linarith only [c_bounds.2]

theorem large_legal : Legal large := by
  refine ⟨.inr (.inr rfl), by norm_num [large], ?_⟩
  change 0.00001 ≤ -logb 2 (7/8)
  rw [log_seven_eighths]
  linarith only [c_bounds.2,e_bounds.2]

private theorem tail_legal {r : ℕ} (hr : 0 < r) (ha : r = 1 ∨ r = 3)
    {x : ℝ} (hx : 0 < x) (h : 0.00001 ≤ x) (h' : x ≤ 1) : Legal (tailField r hr x hx) := by
  refine ⟨ha.imp_right Or.inl, q_floor h', ?_⟩
  change 0.00001 ≤ -logb 2 ((2:ℝ)^(-x))
  rw [logb_rpow (by norm_num) (by norm_num), neg_neg]
  exact h

theorem thirdTwo_legal : Legal thirdTwo := tail_legal _ (.inl rfl) _ le_rfl (by norm_num [x₃])
theorem thirdFour_legal : Legal thirdFour := tail_legal _ (.inr rfl) _ le_rfl (by norm_num [x₃])
theorem lastTwo_legal : Legal lastTwo :=
  tail_legal _ (.inl rfl) _ (by norm_num [x₄]) (by norm_num [x₄])
theorem lastFour_legal : Legal lastFour :=
  tail_legal _ (.inr rfl) _ (by norm_num [x₄]) (by norm_num [x₄])

private theorem field_two {l : Level} (h : l.r = 1) : sCost l = 0 ∧ bCost l = 1 := by
  have hM : l.M = 2 := by norm_num [Level.M,h]
  have hQ : l.Q = (2:ℝ)⁻¹ := by norm_num [Level.Q,hM,h]
  simp [sCost,bCost,hM,hQ,logb_inv]

private theorem field_four {l : Level} (h : l.r = 3) : sCost l = 1 ∧ bCost l = 1-c := by
  have hM : l.M = 4 := by norm_num [Level.M,h]
  have hQ : l.Q = 3/4 := by norm_num [Level.Q,hM,h]
  refine ⟨?_, by rw [bCost,hQ,log_three_fourths]⟩
  rw [sCost,hM, show (4:ℝ) = 2^(2:ℕ) by norm_num, logb_pow, log_two]
  norm_num

theorem small_costs : sCost small = 1 ∧ bCost small = 1-c ∧ xCost small = 1-c :=
  ⟨(field_four rfl).1,(field_four rfl).2,log_three_fourths⟩

theorem large_costs : sCost large = 2 ∧ bCost large = 1-c-e ∧ xCost large = 1-c-e := by
  refine ⟨?_,by rw [bCost,← large_eq]; exact log_seven_eighths,log_seven_eighths⟩
  have hM : large.M = 2^(3:ℕ) := by norm_num [Level.M,large]
  rw [sCost,hM,logb_pow,log_two]
  norm_num

private theorem xCost_tail (r : ℕ) (hr : 0 < r) (x : ℝ) (hx : 0 < x) :
    xCost (tailField r hr x hx) = x := by
  rw [xCost,tailField,logb_rpow (by norm_num) (by norm_num),neg_neg]

theorem thirdTwo_costs : sCost thirdTwo = 0 ∧ bCost thirdTwo = 1 ∧ xCost thirdTwo = x₃ :=
  ⟨(field_two rfl).1,(field_two rfl).2,xCost_tail ..⟩

theorem thirdFour_costs :
    sCost thirdFour = 1 ∧ bCost thirdFour = 1-c ∧ xCost thirdFour = x₃ :=
  ⟨(field_four rfl).1,(field_four rfl).2,xCost_tail ..⟩

theorem lastTwo_costs : sCost lastTwo = 0 ∧ bCost lastTwo = 1 ∧ xCost lastTwo = x₄ :=
  ⟨(field_two rfl).1,(field_two rfl).2,xCost_tail ..⟩

theorem lastFour_costs :
    sCost lastFour = 1 ∧ bCost lastFour = 1-c ∧ xCost lastFour = x₄ :=
  ⟨(field_four rfl).1,(field_four rfl).2,xCost_tail ..⟩

end CDS.Pulse.Rates

end

end Part

/- Pulse.Stream -/
section Part

/-!
# Averaging the first tickets, leaving a specified suffix

A stream lets us split a finite list at arbitrary levels without casts
on tickets. Only finite prefixes are read. The averaging operations
below are ordinary finite uniform averages.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Disclosure Independent Finset
open scoped BigOperators Classical

abbrev Ticket := Bits 24
abbrev Tape := ℕ → Ticket

def push (t : Ticket) (z : Tape) : Tape
  | 0 => t
  | i+1 => z i

def drop (n : ℕ) (z : Tape) : Tape := fun i => z (i+n)

@[simp] theorem drop_zero (z : Tape) : drop 0 z = z := rfl
@[simp] theorem drop_push (n : ℕ) (t : Ticket) (z : Tape) :
    drop (n+1) (push t z) = drop n z := rfl

theorem drop_drop (i j : ℕ) (z : Tape) : drop i (drop j z) = drop (j+i) z := by
  ext1 k
  unfold drop
  congr 1
  omega

def av : ℕ → (Tape → ℝ) → Tape → ℝ
  | 0, f, z => f z
  | n+1, f, z => 𝔼 b, av n (fun v => f (push b v)) z

variable (n m : ℕ) (f g : Tape → ℝ) (z : Tape)

@[simp] theorem av_zero : av 0 f z = f z := rfl

theorem av_add : av n (fun v => f v + g v) z = av n f z + av n g z := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [av, ih, expect_add_distrib]

theorem av_sub : av n (fun v => f v - g v) z = av n f z - av n g z := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [av, ih, expect_sub_distrib]

theorem av_mul (r : ℝ) : av n (fun v => r * f v) z = r * av n f z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [av, ih, mul_expect]

theorem av_mul' (r : ℝ) : av n (fun v => f v * r) z = av n f z * r := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [av, ih, expect_mul]

@[simp] theorem av_const (r : ℝ) : av n (fun _ => r) z = r := by
  induction n <;> simp [av, *]

theorem av_expect {A : Type} [Fintype A] (F : Tape → A → ℝ) :
    av n (fun v => 𝔼 a, F v a) z = 𝔼 a, av n (fun v => F v a) z := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [av, ih]
    rw [expect_comm]

theorem av_le {f g : Tape → ℝ} (h : ∀ v, f v ≤ g v) : av n f z ≤ av n g z := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih => exact avg_le fun b => ih fun v => h (push b v)

theorem av_sq : (av n f z)^2 ≤ av n (fun v => (f v)^2) z := by
  let c := av n f z
  have ha := av_le n z (f := fun _ => 0) (g := fun v => f v ^ 2 - 2*c*f v + c^2)
    (fun v => by nlinarith [sq_nonneg (f v - c)])
  rw [av_add, av_sub, av_mul, av_const, av_const] at ha
  unfold c at ha
  linarith

theorem av_abs : |av n f z| ≤ av n (fun v => |f v|) z := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [av, av]
    exact (abs_avg _).trans (avg_le fun b => ih fun v => f (push b v))

theorem av_append : av (n+m) f z = av m (av n f) z := by
  induction n generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, av]
    simp only [ih, av, av_expect]

theorem av_ext {f g : Tape → ℝ} (h : ∀ v, drop n v = z → f v = g v) :
    av n f z = av n g z := by
  induction n generalizing f g with
  | zero => exact h z rfl
  | succ n ih =>
    rw [av,av]
    exact avg_ext fun b => ih fun v hv => h (push b v) hv

theorem av_drop (r : Tape → ℝ) :
    av n (fun v => r (drop n v) * f v) z = r z * av n f z := by
  rw [← av_mul]
  exact av_ext n z fun v hv => by rw [hv]

def stick {d : ℕ} (u : Fin d → Ticket) (z : Tape) : Tape :=
  fun i => if h : i < d then u ⟨i,h⟩ else z (i-d)

def pad {d : ℕ} (u : Fin d → Ticket) : Tape := stick u 0

@[simp] theorem pad_at {d : ℕ} (u : Fin d → Ticket) (i : Fin d) : pad u i.val = u i := by
  simp [pad, stick]

theorem av_fin :
    av n f z = 𝔼 u : Fin n → Ticket, f (stick u z) := by
  induction n generalizing f with
  | zero =>
    have hz (u : Fin 0 → Ticket) : stick u z = z := by ext1; simp [stick]
    simp [hz]
  | succ n ih =>
    rw [av]
    simp_rw [ih]
    rw [← avg_product (fun p : Ticket × (Fin n → Ticket) => f (push p.1 (stick p.2 z)))]
    apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Ticket))
    rintro ⟨a,u⟩
    congr 1
    ext1 i
    cases i with
    | zero => simp [stick, push]
    | succ i =>
      by_cases hi : i < n
      · simp [stick, push, hi]
        exact (Fin.cons_succ (α := fun _ : Fin (n+1) => Ticket) a u (⟨i,hi⟩ : Fin n)).symm
      · simp [stick, push, hi]

theorem av_full (f : (Fin n → Ticket) → ℝ) :
    av n (fun v => f (fun i => v i.val)) z = 𝔼 u, f u := by
  rw [av_fin]
  apply avg_ext
  intro u
  congr 1
  funext i
  simp [stick]

end CDS.Pulse.Roll

end

end Part

/- Pulse.Resample -/
section Part

/-!
# Resampling a single ticket inside a finite stream
-/


noncomputable section

namespace CDS.Pulse.Roll
open Disclosure Finset
open scoped BigOperators Classical

theorem stick_update {n : ℕ} (u : Fin n → Ticket) (z : Tape) (i : Fin n) (t : Ticket) :
    stick (Function.update u i t) z = Function.update (stick u z) i.val t := by
  ext1 j
  by_cases h : j = i.val
  · subst j
    simp [stick]
  rw [Function.update_of_ne h]
  by_cases hj : j < n
  · have hn : (⟨j,hj⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e)
    simp [stick,hj,Function.update_of_ne hn]
  · simp [stick,hj]

theorem av_update (n i : ℕ) (hi : i < n) (f : Tape → ℝ) (z : Tape) :
    av n (fun v => 𝔼 t, f (Function.update v i t)) z = av n f z := by
  rw [av_fin,av_fin]
  simpa only [stick_update] using resample_const (⟨i,hi⟩ : Fin n) (fun u => f (stick u z))

end CDS.Pulse.Roll

end

end Part

/- Pulse.Experiment -/
section Part

/-!
# Compiling the pulse on a tree of translated syndromes

A single sample is the *whole tree* of effective shifts, not just the
syndromes read along the accepting path. The sampler of Exact.Base
then costs logarithmic in the bit length of that tree, plus twice the
logarithm of the largest fixed-control density. We choose a single
affine design for both correctness and privacy by averaging their sum.
The comparison of fresh and packed tickets is needed only on no inputs.
-/



noncomputable section

namespace CDS.Pulse
open Disclosure Finset
open scoped Classical BigOperators

abbrev Draw (J : Type) (t : ℕ) := J → Bits t

/-- Only the gate at the root depends jointly on all tickets.
The admission weights are probabilities. The words are densities relative
to the uniform tree. The first Boolean is the secret, the second is f. -/
structure Trial (J W : Type) [Fintype W] (t h : ℕ) where
  gate : Draw J t → Bool → ℝ
  word : Bool → Bool → Draw J t → Bool → W → ℝ
  accept : W → Bool
  gate_nn : ∀ z a, 0 ≤ gate z a
  total : ∀ z, ∑ a, gate z a = 1
  nn : ∀ s θ z a w, 0 ≤ word s θ z a w
  norm : ∀ s θ z a, (𝔼 w, word s θ z a w) = 1
  bound : ∀ s θ z a w, word s θ z a w ≤ 2 ^ h

variable {J I W : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype W] {k t h : ℕ}

namespace Trial
variable (P : Trial J W t h) (b : Batches J I) (p : Design J I k t)

def signal (s θ : Bool) (z : Draw J t) (w : W) : ℝ :=
  ∑ a, P.gate z a * P.word s θ z a w

omit [Fintype J] [DecidableEq J] in
theorem signal_nn (s θ : Bool) (z : Draw J t) (w : W) :
    0 ≤ P.signal s θ z w :=
  sum_nonneg fun a _ => mul_nonneg (P.gate_nn z a) (P.nn _ _ _ a _)

omit [Fintype J] [DecidableEq J] in
theorem signal_avg (s θ : Bool) (z : Draw J t) : (𝔼 w, P.signal s θ z w) = 1 := by
  unfold signal
  rw [expect_sum_comm]
  simp only [← mul_expect, P.norm, mul_one, P.total]

def read (w : I → W) : Bool := decide (∃ i, P.accept (w i) = true)

def fresh (s θ : Bool) (w : I → W) : ℝ :=
  ∏ i : I, 𝔼 z, P.signal s θ z (w i)

/-- The three estimates required of the independent experiment. -/
structure IndependentErrors (I : Type) [Fintype I] [DecidableEq I] : Prop where
  hide : (𝔼 w : I → W, |P.fresh false false w - P.fresh true false w|) ≤ 1/5000
  reveal : ∀ s, (𝔼 w : I → W, P.fresh s true w * (if P.read w = s then 0 else 1)) ≤ 1/10000

/-- The order matters. Precisely the shallower tickets have been
averaged at a step when the heights are distinct. -/
structure Packing (b : Batches J I) (k : ℕ) (height : J → ℕ) (C ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  total : (Fintype.card J : ℝ) * ε ≤ 1/10000
  nonneg : 0 ≤ C
  seed : ∀ j, (b.groups j : ℝ) * (Real.exp C / Fintype.card (Seed k)) ≤ ε^2/2
  size : ∀ j g, (univ.filter fun i => b.bucket j i = g).card ≤ 2 ^ height j
  changed : ∀ s E j, j ∉ E → (∀ i, height i < height j → i ∈ E) →
    oneStep (P.signal s false) E j ≤ C / 2 ^ height j

def drift (s : Bool) : ℝ :=
  𝔼 w : I → W, |b.joint (P.signal s false) p w - P.fresh s false w|

def miss (s : Bool) : ℝ :=
  𝔼 w : I → W, b.joint (P.signal s true) p w * (if P.read w = s then 0 else 1)

theorem miss_nn (s : Bool) : 0 ≤ P.miss b p s :=
  expect_nonneg fun _ _ => mul_nonneg (expect_nonneg fun _ _ =>
    prod_nonneg fun _ _ => P.signal_nn ..) (by split <;> norm_num)

theorem drift_nn (s : Bool) : 0 ≤ P.drift b p s :=
  expect_nonneg fun _ _ => abs_nonneg _

variable {b} {height : J → ℕ} {C ε : ℝ}

theorem drift_avg [Nonempty W] (hb : P.Packing b k height C ε) (s : Bool) :
    (𝔼 p : Design J I k t, P.drift b p s) ≤ 1/10000 := by
  refine le_trans (hybrid b height _ (P.signal_nn s false) (P.signal_avg s false)
    (fun j => C / 2 ^ height j) (fun _ => div_nonneg hb.nonneg (by positivity))
    (hb.changed s) ?_ hb.pos hb.small hb.seed) hb.total
  intro j g
  have he : ((univ.filter fun i => b.bucket j i = g).card : ℝ) ≤
      (2:ℝ) ^ height j := by exact_mod_cast hb.size j g
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm C]
  exact mul_le_mul_of_nonneg_right he hb.nonneg

theorem joint_avg (s θ : Bool) (w : I → W) :
    (𝔼 p : Design J I k t, b.joint (P.signal s θ) p w) = P.fresh s θ w := by
  unfold Batches.joint
  rw [expect_comm]
  have hw (u : b.Seeds k) := b.draw_uniform u
    (fun z : I → Draw J t => ∏ i, P.signal s θ (z i) (w i))
  simp_rw [hw, Fintype.expect_const]
  exact avg_coords (fun i z => P.signal s θ z (w i))

theorem miss_avg (he : P.IndependentErrors I) (s : Bool) :
    (𝔼 p : Design J I k t, P.miss b p s) ≤ 1/10000 := by
  unfold miss
  rw [expect_comm]
  simp_rw [← expect_mul, P.joint_avg]
  exact he.reveal s

theorem choose_design [Nonempty W] (he : P.IndependentErrors I)
    (hb : P.Packing b k height C ε) :
    ∃ p : Design J I k t,
      (𝔼 w, |b.joint (P.signal false false) p w - b.joint (P.signal true false) p w|) ≤ 1/1000 ∧
      ∀ s, P.miss b p s ≤ 1/1000 := by
  have havg : (𝔼 p : Design J I k t,
      (P.drift b p false + P.drift b p true + P.miss b p false + P.miss b p true)) ≤
      1/10000 + 1/10000 + 1/10000 + 1/10000 := by
    simp only [expect_add_distrib]
    exact add_le_add (add_le_add (add_le_add (P.drift_avg hb _) (P.drift_avg hb _))
      (P.miss_avg he _)) (P.miss_avg he _)
  obtain ⟨p,_,hp⟩ := exists_le_of_expect_le univ_nonempty havg
  have h0 := P.miss_nn b p false
  have h1 := P.miss_nn b p true
  refine ⟨p, ?_, ?_⟩
  · have step (w : I → W) :
        |b.joint (P.signal false false) p w - b.joint (P.signal true false) p w| ≤
        |b.joint (P.signal false false) p w - P.fresh false false w| +
        |b.joint (P.signal true false) p w - P.fresh true false w| +
        |P.fresh false false w - P.fresh true false w| := by
      have l := abs_sub_le (b.joint (P.signal false false) p w) (P.fresh false false w)
        (b.joint (P.signal true false) p w)
      have r := abs_sub_le (P.fresh false false w) (P.fresh true false w)
        (b.joint (P.signal true false) p w)
      rw [abs_sub_comm (P.fresh true false w)] at r
      linarith
    have := avg_le step
    simp only [expect_add_distrib] at this
    unfold drift at hp
    linarith [he.hide]
  · have l := P.drift_nn b p false
    have r := P.drift_nn b p true
    intro s
    cases s <;> linarith

end Trial
end CDS.Pulse

end

end Part

/- Pulse.Compile -/
section Part

/-!
# From a packed pulse to bit strings

The whole tree is an additive group. Its translate by Bob's publication
absorbs every address-dependent answer. Only the admission flags and
batch seeds are controls. Sampling is conditional on the complete
publication, so the exact compiler applies to all rows including INDEX.
-/


noncomputable section

namespace CDS.Pulse
open Disclosure Finset
open scoped BigOperators Classical

variable {J I W M X : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype W] {k t h n : ℕ}

abbrev Control (b : Batches J I) (k : ℕ) := b.Seeds k × (I → Bool)

def controls (b : Batches J I) (k : ℕ) := (∑ j, b.groups j * k) + Fintype.card I

theorem control_card (b : Batches J I) (k : ℕ) :
    Fintype.card (Control b k) = 2 ^ controls b k := by
  unfold Control Batches.Seeds controls
  rw [Fintype.card_prod, Fintype.card_pi, pow_add, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm k]

namespace Trial
variable (P : Trial J W t h) (b : Batches J I) (p : Design J I k t)

def prob (x : Control b k) : ℝ :=
  (∏ i, P.gate (b.draw p x.1 i) (x.2 i)) / Fintype.card (b.Seeds k)

def out (s θ : Bool) (x : Control b k) (w : I → W) : ℝ :=
  ∏ i, P.word s θ (b.draw p x.1 i) (x.2 i) (w i)

theorem integrate (f : b.Seeds k → I → Bool → ℝ) :
    (∑ x : Control b k, P.prob b p x * ∏ i, f x.1 i (x.2 i)) =
    𝔼 u : b.Seeds k, ∏ i, ∑ a, P.gate (b.draw p u i) a * f u i a := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card]
  simp only [prob, div_mul_eq_mul_div, ← sum_div, ← prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

theorem prob_sum : ∑ x, P.prob b p x = 1 := by
  simpa only [prod_const_one, mul_one, P.total, Fintype.expect_const] using
    P.integrate b p (fun _ _ _ => 1)

theorem out_mix (s θ : Bool) (w : I → W) :
    (∑ x, P.prob b p x * P.out b p s θ x w) = b.joint (P.signal s θ) p w :=
  P.integrate b p (fun u i a => P.word s θ (b.draw p u i) a (w i))

omit [DecidableEq I] in
theorem prob_nn (x : Control b k) : 0 ≤ P.prob b p x :=
  div_nonneg (prod_nonneg fun _ _ => P.gate_nn ..) (by positivity)

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem out_nn (s θ : Bool) (x : Control b k) (w : I → W) :
    0 ≤ P.out b p s θ x w :=
  prod_nonneg fun _ _ => P.nn ..

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem out_bound (s θ : Bool) (x : Control b k) (w : I → W) :
    P.out b p s θ x w ≤ 2 ^ (h * Fintype.card I) := by
  rw [pow_mul, ← card_univ (α := I), ← prod_const]
  exact prod_le_prod (fun _ _ => P.nn ..) (fun _ _ => P.bound ..)

omit [Fintype J] [DecidableEq J] in
theorem out_norm (s θ : Bool) (x : Control b k) : (𝔼 w, P.out b p s θ x w) = 1 := by
  unfold out
  rw [avg_coords (fun i w => P.word s θ (b.draw p x.1 i) (x.2 i) w)]
  simp only [P.norm, prod_const_one]

theorem expected_output (s : Bool) (e : (I → W) → ℝ) :
    (∑ x, P.prob b p x * (𝔼 w, P.out b p s true x w * e w)) =
       𝔼 w, b.joint (P.signal s true) p w * e w := by
  simp_rw [mul_expect, ← mul_assoc]
  rw [← expect_sum_comm]
  simp_rw [← sum_mul, P.out_mix]

def asBit (a : Bool) : F := if a then 1 else 0
def flag (s : F) : Bool := decide (s = 1)

theorem bit_eq (a : Bool) (s : F) : asBit a = s ↔ a = flag s := by
  rcases zcases s with rfl|rfl <;> cases a <;> simp [asBit, flag]

variable [AddCommGroup W]

/-- At fixed controls Alice can compute the translated density without
knowing the address. Bob's map on the mask is a permutation. -/
structure Access (P : Trial J W t h) (b : Batches J I) (p : Design J I k t)
    (f : X → Input n → Bool) (M : Type) where
  publish : Control b k → Input n → Equiv.Perm M
  shift : X → Input n → M → I → W
  agrees : ∀ x s i m z y y',
    P.out b p s (f x y) i (z + shift x y (publish i y m)) =
      P.out b p s (f x y') i (z + shift x y' (publish i y' m))

variable {b} {height : J → ℕ} {C ε : ℝ} {D B : ℕ} [Fintype M] {f : X → Input n → Bool}

theorem data (he : P.IndependentErrors I) (hb : P.Packing b k height C ε)
    (hm : Fintype.card M = 2^B) (hw : Fintype.card (I → W) ≤ 2^D)
    (get : ∀ p : Design J I k t, Access P b p f M) :
    Nonempty (BaseData f (Control b k) (I → W) M B (controls b k) D (h * Fintype.card I)) := by
  obtain ⟨p,hp,hc⟩ := P.choose_design he hb
  let a := get p
  refine ⟨{
    cardK := (control_card b k).le
    cardM := hm
    cardZ := hw
    p := P.prob b p
    p_nonneg := P.prob_nn b p
    p_sum := P.prob_sum b p
    publish := a.publish
    shift := a.shift
    E := fun s => P.out b p (flag s)
    E_nonneg := fun s => P.out_nn b p (flag s)
    E_mean := fun s => P.out_norm b p (flag s)
    h := fun w => asBit (P.read w)
    Tall := fun _ => False
    tall_mass := by simp
    bounded := fun s θ i _ => P.out_bound b p (flag s) θ i
    locality := fun x s => a.agrees x (flag s)
    privacy := ?_
    correctness := ?_ }⟩
  · simpa only [mul_sub, sum_sub_distrib, P.out_mix, show flag 0 = false by simp [flag],
      show flag 1 = true by simp [flag]] using hp
  · intro s
    simp_rw [bit_eq]
    rw [P.expected_output b p (flag s) (fun w => if P.read w = flag s then 0 else 1)]
    exact hc (flag s)

/-- Actual bit protocols. All lengths are charged including the hidden
entry decisions, the list index and the shared coins used to select it. -/
theorem compile (he : P.IndependentErrors I) (hb : P.Packing b k height C ε)
    (hm : Fintype.card M = 2^B) (hw : Fintype.card (I → W) ≤ 2^D)
    (get : ∀ p : Design J I k t, Access P b p f M) :
    let a := baseWidth (controls b k) D (h * Fintype.card I)
    ∃ p : BitProtocol X n (B + controls b k + a + 40) a B,
      p.ConditionalErrors f (1/100) ∧ p.UniformBob := by
  obtain ⟨d⟩ := P.data he hb hm hw get
  exact EqualFibers.base d

end Trial
end CDS.Pulse

end

end Part

/- Pulse.Word -/
section Part

/-!
# A binary presentation of the syndrome tree

The binary presentation carries the translations used in the sampler.
The labelled presentation makes the expectation over the children a
product. An equivalence identifies them without changing any density.
-/


noncomputable section

namespace CDS.Pulse
open Disclosure Independent Finset
open scoped BigOperators Classical

/-- At most seven possible continuations at any node. -/
def Legal (ls : List Level) : Prop :=
  ∀ l ∈ ls, l.r = 1 ∨ l.r = 3 ∨ l.r = 7

def width (l : Level) := if l.r = 1 then 1 else if l.r = 3 then 2 else 3


def Word : List Level → Type
  | [] => F
  | l :: ls => Bits (width l) × (l.Label → Word ls)

instance wordFinite : ∀ ls : List Level, Fintype (Word ls)
  | [] => inferInstanceAs (Fintype F)
  | l :: ls =>
    letI := wordFinite ls
    inferInstanceAs (Fintype (Bits (width l) × (l.Label → Word ls)))

instance wordGroup : ∀ ls : List Level, AddCommGroup (Word ls)
  | [] => inferInstanceAs (AddCommGroup F)
  | l :: ls =>
    letI := wordGroup ls
    inferInstanceAs (AddCommGroup (Bits (width l) × (l.Label → Word ls)))

abbrev TreeWord (ls : List Level) := F × Word ls

theorem legal_cons (l : Level) (ls : List Level) :
    Legal (l :: ls) ↔ (l.r = 1 ∨ l.r = 3 ∨ l.r = 7) ∧ Legal ls := by
  simp [Legal]

theorem width_ok {l : Level} (hl : l.r = 1 ∨ l.r = 3 ∨ l.r = 7) :
    2 ^ width l = l.r + 1 := by
  rcases hl with h|h|h <;> simp [width, h]

def symbol (l : Level) (hl : l.r = 1 ∨ l.r = 3 ∨ l.r = 7) :
    Bits (width l) ≃ Option l.Label :=
  let e := Fintype.equivOfCardEq (α := Bits (width l)) (β := Option l.Label)
    (by rw [card_bits, width_ok hl, Fintype.card_option, Fintype.card_fin])
  e.trans (Equiv.swap (e 0) none)

@[simp] theorem symbol_zero (l : Level) (hl : l.r = 1 ∨ l.r = 3 ∨ l.r = 7) :
    symbol l hl 0 = none := by simp [symbol]

def bitEquiv : F ≃ Bool where
  toFun := Trial.flag
  invFun := Trial.asBit
  left_inv := fun a => (Trial.bit_eq _ _).mpr rfl
  right_inv := by intro b; cases b <;> simp [Trial.asBit, Trial.flag]

def unpack : (ls : List Level) → Legal ls → Word ls ≃ Sample ls
  | [], _ => bitEquiv
  | l :: ls, h =>
    Equiv.prodCongr (symbol l ((legal_cons l ls).mp h).1)
      (Equiv.arrowCongr (Equiv.refl _) (unpack ls ((legal_cons l ls).mp h).2))

/-- The leading bit is true precisely when the two shifted bits agree. -/
def leadEquiv : F ≃ Bool := bitEquiv.trans (Equiv.swap false true)

def unfoldTree (ls : List Level) (h : Legal ls) : TreeWord ls ≃ Full ls :=
  Equiv.prodCongr leadEquiv (unpack ls h)

theorem word_card (ls : List Level) (h : Legal ls) :
    Fintype.card (Word ls) ≤ 2 ^ (8 ^ (ls.length + 1)) := by
  induction ls with
  | nil =>
    change Fintype.card F ≤ 2 ^ (8 ^ (0 + 1))
    norm_num [F, ZMod.card]
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := (legal_cons l ls).mp h
    have hr : l.r ≤ 7 := by omega
    change Fintype.card (Bits (width l) × (l.Label → Word ls)) ≤ _
    rw [Fintype.card_prod, card_bits, Fintype.card_fun, Fintype.card_fin, List.length_cons]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ih ht) l.r)) ?_
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hw : width l ≤ 3 := by unfold width; split_ifs <;> decide
    have h8 : 8 ≤ 8 ^ (ls.length+1) := Nat.le_self_pow (by omega) _
    rw [pow_succ 8 (ls.length+1)]
    nlinarith

theorem tree_card (ls : List Level) (h : Legal ls) (T : ℕ) :
    Fintype.card (Fin T → TreeWord ls) ≤ 2 ^ ((1 + 8 ^ (ls.length + 1)) * T) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  apply Nat.pow_le_pow_left
  rw [Fintype.card_prod, pow_add, pow_one]
  simpa only [F, ZMod.card] using Nat.mul_le_mul_left 2 (word_card ls h)

end CDS.Pulse

end

end Part

/- Pulse.Independent.Mean -/
section Part

/-! # Normalization, support and basic costs of the independent experiment -/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

theorem avg_bool (f : Bool → ℝ) : (𝔼 b, f b) = (f false + f true) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  norm_num
  ring

theorem density_nonneg (ls : List Level) (h : Bool) (x : Sample ls) :
    0 ≤ density ls h x := by
  induction ls generalizing h with
  | nil =>
    change 0 ≤ terminal h x
    unfold terminal
    split_ifs <;> norm_num
  | cons l ls ih => exact l.node_nonneg ih h x

theorem density_pos (ls : List Level) (x : Sample ls) :
    0 < density ls false x := by
  induction ls with
  | nil => exact zero_lt_one
  | cons l ls ih => exact l.node_pos (density_nonneg ls) ih x

theorem density_mean (ls : List Level) (h : Bool) :
    (𝔼 x, density ls h x) = 1 := by
  induction ls generalizing h with
  | nil =>
    change (𝔼 b, terminal h b) = 1
    rw [avg_bool]
    cases h <;> norm_num [terminal]
  | cons l ls ih => exact l.node_mean ih h

theorem active_nonneg (pre tail : List Level) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : Bool) (x : Sample (pre ++ tail)) : 0 ≤ active pre tail u h x := by
  induction pre generalizing h with
  | nil => exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (density_nonneg tail h x)) hu
  | cons l ls ih => exact l.node_nonneg ih h x

theorem active_mean (pre tail : List Level) (u : ℝ) (h : Bool) :
    (𝔼 x, active pre tail u h x) = 1 := by
  induction pre generalizing h with
  | nil =>
    change (𝔼 x, ((1 - u) * density tail h x + u)) = _
    rw [expect_add_distrib, ← mul_expect, density_mean, Fintype.expect_const]
    ring
  | cons l ls ih => exact l.node_mean ih h

theorem single_mean (pre tail : List Level) (γ u : ℝ) (s h : Bool) :
    (𝔼 w, single pre tail γ u s h w) = 1 := by
  rw [Tree.avg_prod, avg_bool]
  cases s <;>
    simp [single, enter, expect_add_distrib,
      ← mul_expect, density_mean, active_mean] <;> ring

theorem single_nonneg (pre tail : List Level) {γ u : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (s h : Bool) (w : Full (pre ++ tail)) :
    0 ≤ single pre tail γ u s h w := by
  have hp (b : Bool) : 0 ≤ (if s then active pre tail u else density (pre ++ tail)) b w.2 := by
    cases s
    · exact density_nonneg _ _ _
    · exact active_nonneg pre tail hu hu' _ _
  unfold single enter
  split
  · exact mul_nonneg hg (hp h)
  · exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hg')) (mul_nonneg hg (hp _))

theorem single_pos (pre tail : List Level) {γ : ℝ} (u : ℝ)
    (hg : 0 < γ) (hg' : γ < 1) (w : Full (pre ++ tail)) :
    0 < single pre tail γ u false false w := by
  change 0 < enter γ (density (pre ++ tail)) false w
  unfold enter
  split
  · exact mul_pos hg (density_pos _ _)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sub_pos.mpr hg'))
      (mul_nonneg hg.le (density_nonneg _ _ _))

theorem V_pos (pre : List Level) : 0 < V pre := by
  induction pre with
  | nil => exact zero_lt_one
  | cons l ls ih => exact mul_pos l.v_pos ih

theorem ρ_pos (tail : List Level) : 0 < ρ tail := by
  induction tail with
  | nil => exact zero_lt_one
  | cons l ls ih => exact mul_pos l.Q_pos ih

theorem variance_pos (tail : List Level) : 0 < variance tail := by
  induction tail with
  | nil => exact zero_lt_one
  | cons l ls ih =>
    rw [variance]
    have := l.Q_pos
    have := l.c_pos
    positivity

theorem inverse_pos (tail : List Level) : 0 < inverse tail := by
  induction tail with
  | nil => exact zero_lt_one
  | cons l ls ih =>
    rw [inverse]
    have := l.Q_pos
    have := l.c_pos
    have := l.M_pos
    have := l.stop_pos
    positivity

theorem V_cons (l : Level) (ls : List Level) : V (l :: ls) = l.v * V ls := rfl
theorem ρ_cons (l : Level) (ls : List Level) : ρ (l :: ls) = l.Q * ρ ls := rfl

theorem Balanced.cons {l : Level} {ls : List Level} (hb : Balanced (l :: ls)) :
    l.q = l.Q ∧ Balanced ls := by
  simpa only [Balanced, List.forall_mem_cons] using hb

end CDS.Pulse.Independent

end

end Part

/- Pulse.Fixed -/
section Part

/-!
# The conditional density at fixed path and gate

Stopping forces the zero syndrome. A continuation has two equiprobable
syndromes, with a state flip on zero. Cutting off after the prefix replaces
all remaining fields by independent uniform fields. A mixture of the full
and cut laws places the pulse at the junction, even if the decoder has
already discarded the trial.
-/


noncomputable section

namespace CDS.Pulse
open Disclosure Independent Finset
open scoped BigOperators Classical

def Path : List Level → Type
  | [] => Unit
  | l :: ls => Option l.Label × Path ls

namespace Fixed

def step (l : Level) {A : Type} (j : Option l.Label) (f : Bool → A → ℝ)
    (b : Bool) (x : l.Sample A) : ℝ :=
  match j with
  | none => if x.1 = none then l.M else 0
  | some i => if x.1 = none then l.M / 2 * f (!b) (x.2 i)
    else if x.1 = some i then l.M / 2 * f b (x.2 i) else 0

def run : (ls : List Level) → ℕ → Path ls → Bool → Sample ls → ℝ
  | [], d, _ => if d = 0 then fun _ _ => 1 else terminal
  | l :: ls, d, z => match d with
    | 0 => fun _ _ => 1
    | d+1 => step l z.1 (run ls d z.2)

theorem run_zero (ls : List Level) (z : Path ls) (b : Bool) (x : Sample ls) :
    run ls 0 z b x = 1 := by cases ls <;> rfl

theorem step_avg (l : Level) {A : Type} [Fintype A] [Nonempty A] (j : Option l.Label)
    (f : Bool → A → ℝ) (hf : ∀ b, (𝔼 x, f b x) = 1) (b : Bool) :
    (𝔼 x, step l j f b x) = 1 := by
  rw [l.avg]
  have hm := l.M_pos
  cases j with
  | none => simp [step, div_self hm.ne']
  | some i =>
    have v (a : Bool) : (𝔼 z : l.Label → A, l.M / 2 * f a (z i)) = l.M / 2 := by
      rw [← mul_expect, Tree.avg_coord i (f a), hf, mul_one]
    have w (k : l.Label) : (𝔼 z : l.Label → A, step l (some i) f b (some k, z)) =
        if k = i then l.M / 2 else 0 := by
      by_cases h : k = i <;> simp [h, step, v]
    simp_rw [w]
    simp [step, v]
    exact hm.ne'

theorem run_avg (ls : List Level) (d : ℕ) (z : Path ls) (b : Bool) :
    (𝔼 x, run ls d z b x) = 1 := by
  induction ls generalizing d b with
  | nil =>
    cases d with
    | zero => simp [run_zero]
    | succ d => exact density_mean [] b
  | cons l ls ih =>
    cases d with
    | zero => simp [run_zero]
    | succ d => exact step_avg l z.1 _ (ih d z.2) b

theorem run_nn (ls : List Level) (d : ℕ) (z : Path ls) (b : Bool) (x : Sample ls) :
    0 ≤ run ls d z b x := by
  induction ls generalizing d b with
  | nil =>
    cases d with
    | zero => exact zero_le_one
    | succ d => exact density_nonneg [] b x
  | cons l ls ih =>
    cases d with
    | zero => exact zero_le_one
    | succ d =>
      change 0 ≤ step l z.1 (run ls d z.2) b x
      have hm := l.M_pos
      cases z.1 <;> simp only [step] <;> split_ifs <;>
        first | exact mul_nonneg (by positivity) (ih ..) | positivity

theorem run_bound (ls : List Level) (hl : Legal ls) (d : ℕ) (z : Path ls) (b : Bool)
    (x : Sample ls) : run ls d z b x ≤ (2:ℝ) ^ (3*ls.length+1) := by
  induction ls generalizing d b with
  | nil =>
    change (if d = 0 then fun _ _ => (1:ℝ) else terminal) b x ≤ _
    split_ifs <;> simp [terminal]
    split_ifs <;> norm_num
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := (legal_cons l ls).mp hl
    have hm : l.M ≤ 8 := by
      have hr : (l.r:ℝ) ≤ 7 := by exact_mod_cast (show l.r ≤ 7 by omega)
      unfold Level.M
      linarith
    have hs : (1:ℝ) ≤ 2 ^ (3*ls.length+1) := one_le_pow₀ (by norm_num)
    rw [List.length_cons, show 3*(ls.length+1)+1 = 3+(3*ls.length+1) by omega, pow_add]
    cases d with
    | zero => rw [run_zero]; linarith
    | succ d =>
      change step l z.1 (run ls d z.2) b x ≤ _
      have h (c : Bool) (y : Sample ls) :
          l.M / 2 * run ls d z.2 c y ≤ 2^3 * (2:ℝ)^(3*ls.length+1) :=
        mul_le_mul (by linarith) (ih ht d z.2 c y) (run_nn ..) (by norm_num)
      cases z.1 <;> simp only [step] <;> split_ifs <;> first | apply h | linarith

def suffix (ls : List Level) (cut : ℕ) (u : ℝ) (s : Bool) (z : Path ls)
    (b : Bool) (w : Sample ls) : ℝ :=
  if s then (1-u) * run ls (ls.length+1) z b w + u * run ls cut z b w
  else run ls (ls.length+1) z b w

def fixed (ls : List Level) (cut : ℕ) (u : ℝ) (s b : Bool) (z : Path ls)
    (a : Bool) (w : Full ls) : ℝ :=
  if a then suffix ls cut u s z (if w.1 then b else !b) w.2
  else if w.1 then 0 else 2

theorem suffix_avg (ls : List Level) (cut : ℕ) (u : ℝ) (s : Bool) (z : Path ls)
    (b : Bool) : (𝔼 w, suffix ls cut u s z b w) = 1 := by
  cases s <;> simp [suffix, expect_add_distrib, ← mul_expect, run_avg]

theorem fixed_avg (ls : List Level) (cut : ℕ) (u : ℝ) (s b : Bool) (z : Path ls)
    (a : Bool) : (𝔼 w, fixed ls cut u s b z a w) = 1 := by
  rw [avg_product, avg_bool]
  cases a <;> norm_num [fixed, suffix_avg]

theorem fixed_nn (ls : List Level) (cut : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (s b : Bool) (z : Path ls) (a : Bool) (w : Full ls) :
    0 ≤ fixed ls cut u s b z a w := by
  unfold fixed suffix
  split_ifs <;> first | exact run_nn .. | (solve | norm_num) |
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (run_nn ..)) (mul_nonneg hu (run_nn ..))

theorem fixed_bound (ls : List Level) (hl : Legal ls) (cut : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (s b : Bool) (z : Path ls) (a : Bool) (w : Full ls) :
    fixed ls cut u s b z a w ≤ 2 ^ (3*ls.length+1) := by
  have two : (2:ℝ) ≤ 2 ^ (3*ls.length+1) := le_self_pow₀ (by norm_num) (by omega)
  have both (c : Bool) :
      (1-u) * run ls (ls.length+1) z c w.2 + u * run ls cut z c w.2 ≤ 2 ^ (3*ls.length+1) := by
    have h₀ := mul_le_mul_of_nonneg_left (run_bound ls hl (ls.length+1) z c w.2)
      (sub_nonneg.mpr hu')
    have h₁ := mul_le_mul_of_nonneg_left (run_bound ls hl cut z c w.2) hu
    linarith
  unfold fixed suffix
  split_ifs <;> first | exact run_bound ls hl .. | exact both _ | linarith

end Fixed

/-- A control law specifies only an admission probability and a path.
The bit paid for a gate is part of the unrounded control alphabet. -/
structure Law (J : Type) (t : ℕ) (ls : List Level) where
  entryWeight : Draw J t → ℝ
  range : ∀ z, entryWeight z ∈ Set.Icc (0:ℝ) 1
  path : Draw J t → Path ls

def Law.trial {J : Type} {t : ℕ} {ls : List Level} (L : Law J t ls)
    (hl : Legal ls) (cut : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Trial J (TreeWord ls) t (3 * ls.length + 1) where
  gate z a := if a then L.entryWeight z else 1 - L.entryWeight z
  word s b z a w := Fixed.fixed ls cut u s b (L.path z) a (unfoldTree ls hl w)
  accept w := accepts ls (unfoldTree ls hl w)
  gate_nn z a := by cases a; exact sub_nonneg.mpr (L.range z).2; exact (L.range z).1
  total _ := by simp
  nn s b z a w := Fixed.fixed_nn ls cut hu hu' s b _ a _
  norm s b z a := by
    rw [Fintype.expect_equiv (unfoldTree ls hl) _ (Fixed.fixed ls cut u s b (L.path z) a)
      (fun _ => rfl)]
    exact Fixed.fixed_avg ..
  bound s b z a w := Fixed.fixed_bound ls hl cut hu hu' s b _ a _

end CDS.Pulse

end

end Part

/- Pulse.Local -/
section Part

/-!
# Locality of a hidden continuation

The answer in the continued column is unknown to Alice. Changing only
that answer exchanges the center and the label, and flips the carried
state. It preserves exclusion from the two-point support as well.
-/


noncomputable section

namespace CDS.Pulse
open Independent Disclosure Finset
open scoped BigOperators Classical

namespace Local

theorem flip (a : F) : bitEquiv (a + 1) = !(bitEquiv a) := by
  revert a
  decide +kernel

theorem lead (b a : F) :
    (if leadEquiv a then bitEquiv b else !(bitEquiv b)) = bitEquiv (b + a) := by
  revert b a
  decide +kernel

variable (l : Level) (hl : l.r = 1 ∨ l.r = 3 ∨ l.r = 7)

def col (j : l.Label) := (symbol l hl).symm (some j)

def offset (A : l.Label → F) : Bits (width l) := ∑ j, A j • col l hl j

theorem symbol_none (w : Bits (width l)) : symbol l hl w = none ↔ w = 0 := by
  rw [← symbol_zero l hl, (symbol l hl).injective.eq_iff]

theorem symbol_some (w : Bits (width l)) (j : l.Label) :
    symbol l hl w = some j ↔ w = col l hl j := (symbol l hl).eq_symm_apply.symm

theorem shift (A : l.Label → F) (z : Bits (width l)) (j : l.Label) :
    z + offset l hl A =
      (z + ∑ i ∈ univ.erase j, A i • col l hl i) + A j • col l hl j := by
  rw [offset, add_assoc, sum_erase_add _ _ (mem_univ j)]

/-- Express a continued density in the coordinates known to Alice.
The child receives a state corrected by the missing answer. -/
theorem continued {A : Type} (j : l.Label) (f : Bool → A → ℝ)
    (b a : F) (z : Bits (width l)) (x : l.Label → A) :
    Fixed.step l (some j) f (bitEquiv b) (symbol l hl (z + a • col l hl j), x) =
    (if z = 0 then l.M / 2 * f (bitEquiv (b + a + 1)) (x j)
      else if z = col l hl j then l.M / 2 * f (bitEquiv (b + a)) (x j) else 0) := by
  have hn : col l hl j ≠ 0 := by
    intro he
    have := (symbol_some l hl 0 j).mpr he.symm
    simp at this
  have hc : z + col l hl j = 0 ↔ z = col l hl j := by
    constructor
    · intro he
      exact add_right_cancel (he.trans (double_zero (col l hl j)).symm)
    · intro he
      rw [he, double_zero]
  have hz : z + col l hl j = col l hl j ↔ z = 0 := add_eq_right
  rcases zcases a with rfl|rfl
  · simp [Fixed.step, symbol_none, symbol_some, flip]
  · simp only [Fixed.step, one_smul, symbol_none, symbol_some, hc, hz, flip, Bool.not_not]
    by_cases h : z = 0
    · simp [h, Ne.symm hn]
    simp [h]

theorem compatible {A : Type} (j : Option l.Label) (a a' : l.Label → F)
    (ha : ∀ i, j ≠ some i → a i = a' i)
    (f f' : Bool → A → ℝ) (b b' : F) (z : Bits (width l)) (x x' : l.Label → A)
    (child : ∀ i, j = some i → ∀ c : F,
      f (bitEquiv (b + a i + c)) (x i) = f' (bitEquiv (b' + a' i + c)) (x' i)) :
    Fixed.step l j f (bitEquiv b) (symbol l hl (z + offset l hl a), x) =
    Fixed.step l j f' (bitEquiv b') (symbol l hl (z + offset l hl a'), x') := by
  cases j with
  | none =>
    have : a = a' := funext fun i => ha i (by simp)
    simp [Fixed.step, this]
  | some i =>
    have he : (∑ k ∈ univ.erase i, a k • col l hl k) =
        ∑ k ∈ univ.erase i, a' k • col l hl k := by
      exact sum_congr rfl fun k hk => by
        rw [ha k (by simpa using (mem_erase.mp hk).1.symm)]
    have h₀ := child i rfl 0
    simp only [add_zero] at h₀
    rw [shift l hl a z i, shift l hl a' z i, he, continued, continued,
      child i rfl 1, h₀]

end Local
end CDS.Pulse

end

end Part

/- Pulse.Shift -/
section Part

/-!
# Translating the whole tree by the retrieval answers

Only masks along the continued path must be raw. All other answers at
a visited node can use transformed masks. For the last answer we may
supply any visible block, so choose a zero visible block at both
addresses. This incurs no terminal publication.
-/


noncomputable section

namespace CDS.Pulse.Local
open Independent Disclosure Finset
open Retrieval (Tape Chain visible)
open scoped BigOperators Classical

variable {n m c : ℕ} {w : ℕ → ℕ} {j : ℕ} {y y' : Bits n}

abbrev Bank (n : ℕ) (w : ℕ → ℕ) := ℕ → ℕ → Tape n w

def extend (j : ℕ) (ρ σ : Tape n w) : Tape n w := Function.update ρ j (σ j)

theorem prior (j : ℕ) (ρ σ : Tape n w) : Before j ρ (extend j ρ σ) := by
  intro i hi
  simp [extend, hi.ne]

theorem next {ρ ρ' σ σ' : Tape n w} (hp : Before j ρ ρ') (h : σ j = σ' j) :
    Before (j+1) (extend j ρ σ) (extend j ρ' σ') := by
  intro i hi
  rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hlt
  · simp [extend, h]
  · simp [extend, hlt.ne, hp i hlt]

variable (a : Chain n m c) (g : Bits n → F)

def answer (y : Bits n) (j : ℕ) (ρ σ : Tape n a.w) : F :=
  ans a g y (extend j ρ σ) j

theorem advance (y : Bits n) (j : ℕ) (ρ σ : Tape n a.w) :
    rest a g y (extend j ρ σ) (j+1) = rest a g y ρ j + answer a g y j ρ σ := by
  rw [rest_cons, ← rest_eq (a := a) g y (prior j ρ σ), zsub]
  simp [answer]

theorem same {ρ ρ' σ σ' : Tape n a.w} (hp : Before j ρ ρ')
    (h : visible (a.C j) y (σ j) = visible (a.C j) y' (σ' j)) :
    answer a g y j ρ σ = answer a g y' j ρ' σ' := by
  apply ans_eq
  · intro i hi
    simp [extend, hi.ne, hp i hi]
  · simpa [extend] using h

/-- The residual is independent of the address once only one answer
remains. This works even for an abstract chain with a nonconstant last
answer function on its full mask space. -/
theorem finish {ρ ρ' : Tape n a.w} (hp : Before j ρ ρ') (hm : m = j+1)
    (y y' : Bits n) : rest a g y ρ j = rest a g y' ρ' j := by
  subst m
  let z (x : Bits n) : Tape n a.w := fun _ => (x, 0)
  have he (σ : Tape n a.w) (x : Bits n) :
      rest a g x σ j = answer a g x j σ (z x) := by
    have hz : rest a g x (extend j σ (z x)) (j+1) = 0 := sub_eq_zero.mpr (a.sum g x _).symm
    rw [advance, ← zsub] at hz
    exact sub_eq_zero.mp hz
  rw [he ρ y, he ρ' y']
  apply same a g hp
  apply Prod.ext
  · simp [z, visible, double_zero]
  · funext i
    simp [z, visible, zadd]

/-- On a stop all answer blocks are visible. If exactly one block is
raw, its index is the path's next label. -/
def SafePath (y y' : Bits n) (R R' : Bank n a.w) :
    (ls : List Level) → ℕ → Path ls → Prop
  | [], _, _ => True
  | l :: ls, j, z =>
    (∀ i : l.Label, Safe a y y' (R j i.val) (R' j i.val) j (z.1 ≠ some i)) ∧
    SafePath y y' R R' ls (j+1) z.2

def translate (y : Bits n) (R : Bank n a.w) :
    (ls : List Level) → Legal ls → ℕ → Tape n a.w → Word ls
  | [], _, _, _ => 0
  | l :: ls, h, j, ρ =>
    (offset l ((legal_cons l ls).mp h).1 (fun i => answer a g y j ρ (R j i.val)),
      fun i => translate y R ls ((legal_cons l ls).mp h).2 (j+1) (extend j ρ (R j i.val)))

theorem agree (R R' : Bank n a.w) (ls : List Level) (h : Legal ls)
    (d : ℕ) (z : Path ls) (v : Word ls) {ρ ρ' : Tape n a.w} (hp : Before j ρ ρ')
    (hm : m = j + ls.length + 1) (hs : SafePath a y y' R R' ls j z) (b : F) :
    Fixed.run ls d z (bitEquiv (rest a g y ρ j + b))
        (unpack ls h (v + translate a g y R ls h j ρ)) =
      Fixed.run ls d z (bitEquiv (rest a g y' ρ' j + b))
        (unpack ls h (v + translate a g y' R' ls h j ρ')) := by
  induction ls generalizing j d ρ ρ' b with
  | nil =>
    rw [finish a g hp (by simpa using hm) y y']
    rfl
  | cons l ls ih =>
    cases d with
    | zero => rw [Fixed.run_zero, Fixed.run_zero]
    | succ d =>
      have ht := ((legal_cons l ls).mp h).2
      let x (y : Bits n) (R : Bank n a.w) (ρ : Tape n a.w) (i : l.Label) :=
        unpack ls ht (v.2 i + translate a g y R ls ht (j+1) (extend j ρ (R j i.val)))
      refine compatible l ((legal_cons l ls).mp h).1 z.1
        (fun i => answer a g y j ρ (R j i.val)) (fun i => answer a g y' j ρ' (R' j i.val))
        ?_ (Fixed.run ls d z.2) (Fixed.run ls d z.2)
        (rest a g y ρ j + b) (rest a g y' ρ' j + b) v.1 (x y R ρ) (x y' R' ρ') ?_
      · intro i hi
        exact same a g hp (by simpa only [Safe, if_pos hi] using hs.1 i)
      · intro i hi t
        have hn := next (σ := R j i.val) (σ' := R' j i.val) hp
          (by simpa only [Safe, if_neg (not_not.mpr hi)] using hs.1 i)
        have he := ih ht d z.2 (v.2 i) hn (by simp only [List.length_cons] at hm; omega)
          hs.2 (b+t)
        rw [advance, advance, ← add_assoc _ b t, ← add_assoc _ b t, add_right_comm (rest a g y ρ j) _ b,
          add_right_comm (rest a g y' ρ' j) _ b] at he
        exact he

def root (y : Bits n) (ρ : Tape n a.w) (R : Bank n a.w)
    (ls : List Level) (h : Legal ls) : TreeWord ls :=
  (ans a g y ρ 0, translate a g y R ls h 1 ρ)

theorem fixed_agree (R R' : Bank n a.w) (ls : List Level) (h : Legal ls)
    (cut : ℕ) (u : ℝ) (s entry : Bool) (z : Path ls) (v : TreeWord ls)
    {ρ ρ' : Tape n a.w} (hp : Safe a y y' ρ ρ' 0 (entry = false))
    (hm : m = ls.length + 2) (hs : SafePath a y y' R R' ls 1 z) :
    Fixed.fixed ls cut u s (bitEquiv (g y)) z entry
        (unfoldTree ls h (v + root a g y ρ R ls h)) =
      Fixed.fixed ls cut u s (bitEquiv (g y')) z entry
        (unfoldTree ls h (v + root a g y' ρ' R' ls h)) := by
  cases entry with
  | false =>
    have he := ans_eq (a := a) g (ρ := ρ) (ρ' := ρ') (j := 0)
      (fun i hi => by omega) (y := y) (y' := y') (by simpa [Safe] using hp)
    simp [Fixed.fixed, unfoldTree, root, he]
  | true =>
    have hb : Before 1 ρ ρ' := by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [Safe] using hp
    have he (d : ℕ) := agree a g R R' ls h d z v.2 hb (by omega) hs v.1
    have step (x : Bits n) (m : Tape n a.w) :
        g x + (v.1 + ans a g x m 0) = rest a g x m 1 + v.1 := by
      simp only [rest, sum_range_one, zsub]
      ac_rfl
    simp only [Fixed.fixed, ite_true, unfoldTree, root, Equiv.prodCongr_apply, Prod.map,
      lead, step, Fixed.suffix, he]

end CDS.Pulse.Local

end

end Part

/- Pulse.Masks -/
section Part

/-!
# A mask for each batch and nonzero column

The decision for a column at a given level depends on that level's
ticket alone. This is the only restriction on the control law besides
normalization. In particular admission can depend on the entire future.
-/


noncomputable section

namespace CDS.Pulse
open Independent Disclosure Finset
open Retrieval (Tape Chain)
open scoped BigOperators Classical

/-- Which raw block is required at an absolute depth and column? -/
def raw : (ls : List Level) → Path ls → ℕ → ℕ → Prop
  | [], _, _, _ => False
  | l :: ls, z, j, i =>
    match j with
    | 0 => ∃ k : l.Label, k.val = i ∧ z.1 = some k
    | j+1 => raw ls z.2 j i

variable {n m c d t k : ℕ} {ls : List Level} {I X : Type}

def Separated (L : Law (Fin d) t ls) : Prop :=
  ∀ (j : Fin d) (i : ℕ) (z z' : Draw (Fin d) t), z j = z' j →
    (raw ls (L.path z) j.val i ↔ raw ls (L.path z') j.val i)

namespace Masks

variable (a : Chain n m c) (b : Batches (Fin d) I) (L : Law (Fin d) t ls)

abbrev Message (k t : ℕ) :=
  (I → Pack Unit n (a.w 0)) ×
    ((j : Fin d) → Fin 7 → Fin (b.groups j) → Pack (Term k t) n (a.w (j.val+1)))

def publish (x : Control b k) (y : Bits n) : Equiv.Perm (Message a b k t) :=
  Equiv.prodCongr
    (Equiv.piCongrRight (fun i =>
      sendBlock (a.C 0) y (fun _ : Unit => if x.2 i = false then 1 else 0)))
    (Equiv.piCongrRight (fun j => Equiv.piCongrRight (fun _ : Fin 7 =>
      Equiv.piCongrRight (fun g => sendBlock (a.C (j.val+1)) y (coefficient (x.1 j g))))))

def front (q : Message a b k t) (i : I) : Tape n a.w :=
  onTape a 0 (readBlock (fun _ => 1) (q.1 i))

theorem front_safe (x : Control b k) (y y' : Bits n) (q : Message a b k t) (i : I) :
    Safe a y y' (front a b (publish a b x y q) i) (front a b (publish a b x y' q) i)
      0 (x.2 i = false) :=
  packed_safe a 0 (q.1 i) y y' (fun _ => 1)
    (fun _ => if x.2 i = false then 1 else 0) _ (by simp)

def indicator (j : Fin d) (u : ℕ) (v : Bits t) : F :=
  if ¬ raw ls (L.path (fun _ => v)) j.val u then 1 else 0

def blocks (p : Design (Fin d) I k t) (q : Message a b k t) (i : I) : Local.Bank n a.w
  | 0, _ => 0
  | j+1, u =>
    if hj : j < d then
      if hu : u < 7 then
        let r : Fin d := ⟨j,hj⟩
        onTape a (j+1) (readBlock (feature (p r i) (indicator L r u))
          (q.2 r ⟨u,hu⟩ (b.bucket r i)))
      else 0
    else 0

theorem block_safe (hL : Separated L) (p : Design (Fin d) I k t)
    (x : Control b k) (y y' : Bits n) (q : Message a b k t) (i : I)
    (j : Fin d) (u : Fin 7) :
    Safe a y y' (blocks a b L p (publish a b x y q) i (j.val+1) u.val)
      (blocks a b L p (publish a b x y' q) i (j.val+1) u.val)
      (j.val+1) (¬raw ls (L.path (b.draw p x.1 i)) j.val u.val) := by
  simp only [blocks, dif_pos j.isLt, dif_pos u.isLt]
  refine packed_safe a (j.val+1) (q.2 j u (b.bucket j i)) y y'
    (feature (p j i) (indicator L j u.val)) (coefficient (x.1 j (b.bucket j i))) _ ?_
  rw [feature_sum, indicator]
  have h := hL j u.val (fun _ => ticket (p j i) (x.1 j (b.bucket j i))) (b.draw p x.1 i) rfl
  simp only [h]
  split <;> simp_all

theorem path_of_safe {y y' : Bits n} {R R' : Local.Bank n a.w}
    (ls : List Level) (hl : Legal ls) (z : Path ls) (j : ℕ)
    (hs : ∀ l < ls.length, ∀ u : Fin 7, Safe a y y' (R (j+l) u.val)
        (R' (j+l) u.val) (j+l) (¬ raw ls z l u.val)) :
    Local.SafePath a y y' R R' ls j z := by
  induction ls generalizing j with
  | nil => trivial
  | cons l ls ih =>
    obtain ⟨h,ht⟩ := (legal_cons l ls).mp hl
    constructor
    · intro i
      have hi : i.val < 7 := i.isLt.trans_le (show l.r ≤ 7 by omega)
      have hr : raw (l::ls) z 0 i.val ↔ z.1 = some i := by
        simp only [raw, ← Fin.ext_iff, exists_eq_left]
      simpa only [add_zero, hr, ne_eq] using hs 0 (by simp) ⟨i.val,hi⟩
    · apply ih ht z.2 (j+1)
      intro l hl u
      rw [show j+1+l = j+(l+1) by omega]
      exact hs (l+1) (by simp [hl]) u

def toRow (f : X → Input n → Bool) (x : X) (v : Bits n) : F :=
  Trial.asBit (f x (fun i => decide (v i = 1)))

theorem input_eq (f : X → Input n → Bool) (x : X) (y : Input n) :
    bitEquiv (toRow f x (address y)) = f x y := by
  have he : (fun i => decide (address y i = 1)) = y := by
    funext i
    cases hv : y i <;> simp [address, hv]
  unfold toRow
  rw [he]
  exact bitEquiv.apply_symm_apply _

variable [Fintype I] [DecidableEq I]

def access (hd : d = ls.length) (hm : m = ls.length + 2)
    (hl : Legal ls) (hL : Separated L) (cut : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (p : Design (Fin d) I k t) (f : X → Input n → Bool) :
    Trial.Access (L.trial hl cut hu hu') b p f (Message a b k t) where
  publish x y := publish a b x (address y)
  shift x y q i := Local.root a (toRow f x) (address y) (front a b q i)
    (blocks a b L p q i) ls hl
  agrees x s r q z y y' := by
    apply prod_congr rfl
    intro i _
    have hs := Local.fixed_agree a (toRow f x)
      (blocks a b L p (publish a b r (address y) q) i)
      (blocks a b L p (publish a b r (address y') q) i)
      ls hl cut u s (r.2 i) (L.path (b.draw p r.1 i)) (z i)
      (front_safe a b r (address y) (address y') q i) hm
    rw [input_eq, input_eq] at hs
    apply hs
    apply path_of_safe a ls hl _ 1
    intro j hj v
    rw [add_comm 1 j]
    exact block_safe a b L hL p r (address y) (address y') q i ⟨j,by omega⟩ v

def bits (k t : ℕ) : ℕ :=
  n * (1 + a.w 0) * Fintype.card I +
    ∑ j : Fin d, n * (Fintype.card (Term k t) + Fintype.card (Term k t)^2 * a.w (j.val+1))
      * b.groups j * 7

set_option synthInstance.maxSize 8192 in
theorem card (k t : ℕ) : Fintype.card (Message a b k t) = 2 ^ bits a b k t := by
  unfold Message bits
  rw [Fintype.card_prod, Fintype.card_fun, card_pack, Fintype.card_unit, Fintype.card_pi,
    ← pow_mul, pow_add, ← prod_pow_eq_pow_sum]
  simp only [one_pow, one_mul]
  refine congrArg (Nat.mul _) ?_
  apply prod_congr rfl
  intro j _
  simp only [Fintype.card_fun, Fintype.card_fin, card_pack, ← pow_mul]

end Masks
end CDS.Pulse

end

end Part

/- Pulse.Rates.Products -/
section Part

/-!
# Products in the independent and packed experiments

Taking binary logarithms turns the continuation, survival and moment
products into linear combinations of the three cumulative costs. These
identities hold for every list of levels, even partial blocks.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent Real

def total (φ : Level → ℝ) (ls : List Level) : ℝ := (ls.map φ).sum

@[simp] theorem total_nil (φ : Level → ℝ) : total φ [] = 0 := rfl
@[simp] theorem total_cons (φ : Level → ℝ) (l : Level) (ls : List Level) :
    total φ (l :: ls) = φ l + total φ ls := by simp [total]

theorem total_append (φ : Level → ℝ) (ls rs : List Level) :
    total φ (ls ++ rs) = total φ ls + total φ rs := by simp [total]

theorem total_replicate (φ : Level → ℝ) (n : ℕ) (l : Level) :
    total φ (List.replicate n l) = n * φ l := by
  simp [total, List.sum_replicate, nsmul_eq_mul]

theorem total_repeat (φ : Level → ℝ) (n : ℕ) (ls : List Level) :
    total φ (List.replicate n ls).flatten = n * total φ ls := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,total_append,ih,Nat.cast_succ]
    ring

private theorem product_formula {μ : Level → ℝ} (hμ : ∀ l, 0 < μ l)
    (F : List Level → ℝ) (h₀ : F [] = 0)
    (h : ∀ l ls, logb 2 (μ l) + F ls = F (l :: ls)) (ls : List Level) :
    (ls.map μ).prod = (2:ℝ)^(F ls) := by
  induction ls with
  | nil => simp [h₀]
  | cons l ls ih =>
    rw [List.map_cons,List.prod_cons,ih,← h,rpow_add (by norm_num),
      rpow_logb (by norm_num) (by norm_num) (hμ l)]

theorem beta_product (ls : List Level) :
    (ls.map Level.q).prod = (2:ℝ)^(-total xCost ls) := by
  refine product_formula (fun l => l.hq) (fun u => -total xCost u) (by simp) ?_ ls
  intro l rs
  rw [total_cons]
  unfold xCost
  ring

theorem V_product (ls : List Level) :
    V ls = (2:ℝ)^(-((ls.length:ℝ) + total xCost ls)) := by
  refine product_formula (μ:=Level.v) (fun l => l.v_pos)
    (fun u => -((u.length:ℝ) + total xCost u)) (by simp) ?_ ls
  intro l rs
  rw [total_cons, Level.v, logb_div l.hq.ne' (by norm_num), log_two, List.length_cons]
  push_cast
  unfold xCost
  ring

theorem rho_product (ls : List Level) :
    ρ ls = (2:ℝ)^(-total bCost ls) := by
  refine product_formula (μ:=Level.Q) (fun l => l.Q_pos) (fun u => -total bCost u) (by simp) ?_ ls
  intro l rs
  rw [total_cons]
  unfold bCost
  ring

theorem inverse_product (ls : List Level) :
    (ls.map fun l => l.Q / l.c).prod =
      (2:ℝ)^((ls.length:ℝ) - 2*total bCost ls + total xCost ls) := by
  refine product_formula (μ:=fun l => l.Q / l.c) (fun l => div_pos l.Q_pos l.c_pos)
    (fun u => (u.length:ℝ) - 2*total bCost u + total xCost u) (by simp) ?_ ls
  intro l rs
  rw [logb_div l.Q_pos.ne' l.c_pos.ne', Level.c,
    logb_div l.hq.ne' (mul_pos (by norm_num) l.Q_pos).ne',
    logb_mul (by norm_num) l.Q_pos.ne', log_two, total_cons, total_cons, List.length_cons]
  push_cast
  unfold bCost xCost
  ring

theorem square_product (ls : List Level) :
    (ls.map fun l => 2 * l.Q * l.c^2).prod =
      (2:ℝ)^(-((ls.length:ℝ) - total bCost ls + 2*total xCost ls)) := by
  refine product_formula (μ:=fun l => 2*l.Q*l.c^2)
    (fun l => mul_pos (mul_pos (by norm_num) l.Q_pos) (pow_pos l.c_pos _))
    (fun u => -((u.length:ℝ) - total bCost u + 2*total xCost u)) (by simp) ?_ ls
  intro l rs
  rw [logb_mul (mul_pos (by norm_num) l.Q_pos).ne' (pow_pos l.c_pos _).ne',
    logb_pow, logb_mul (by norm_num) l.Q_pos.ne', log_two, Level.c,
    logb_div l.hq.ne' (mul_pos (by norm_num) l.Q_pos).ne',
    logb_mul (by norm_num) l.Q_pos.ne', log_two, total_cons, total_cons, List.length_cons]
  push_cast
  unfold bCost xCost
  ring

theorem frozen_product (ls : List Level) :
    (ls.map fun l => l.M*l.q^2 / (2*d)).prod =
      (2:ℝ)^(total sCost ls - 2*total xCost ls + η*ls.length) := by
  refine product_formula (μ:=fun l => l.M*l.q^2 / (2*d))
    (fun l => div_pos (mul_pos l.M_pos (pow_pos l.hq _)) (mul_pos (by norm_num) d_pos))
    (fun u => total sCost u - 2*total xCost u + η*u.length) (by simp) ?_ ls
  intro l rs
  rw [logb_div (mul_pos l.M_pos (pow_pos l.hq _)).ne' (mul_pos (by norm_num) d_pos).ne',
    logb_mul l.M_pos.ne' (pow_pos l.hq _).ne', logb_pow,
    logb_mul (by norm_num) d_pos.ne', log_two, total_cons, total_cons, List.length_cons]
  push_cast
  unfold sCost xCost η
  ring

theorem Legal.total_bound {ls : List Level} (h : ∀ l ∈ ls, Legal l) :
    0.00001 * ls.length ≤ total xCost ls := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have h₁ := (h l (by simp)).2.2
    have h₂ := ih (fun a ha => h a (by simp [ha]))
    rw [total_cons, List.length_cons, Nat.cast_succ]
    linarith only [h₁,h₂]

/-- Every legal block of the original proposed length or longer has
sufficiently small survival probability for the backward weights. -/
theorem beta_bound {ls : List Level} (h : ∀ l ∈ ls, Legal l) (hl : 2500000 ≤ ls.length) :
    (ls.map Level.q).prod ≤ ((2:ℝ)^25)⁻¹ := by
  rw [beta_product, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hc : (2500000:ℝ) ≤ ls.length := by exact_mod_cast hl
  norm_num
  linarith only [Legal.total_bound h, hc]

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.Blocks -/
section Part

/-!
# Four exact finite periods

The proof allows any sufficiently long block. We take three times
2,500,000, so that one block implements every mixture exactly. No
estimate here expands a replicated list into its individual entries.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent

def W : ℕ := 100000000

def firstBlock : List Level :=
  List.replicate 93289979 small ++ List.replicate 6710021 large
def secondBlock : List Level := List.replicate W small
def thirdBlock : List Level :=
  List.replicate 14525299 thirdTwo ++ List.replicate 85474701 thirdFour
def lastBlock : List Level :=
  List.replicate 35923993 lastTwo ++ List.replicate 64076007 lastFour

theorem W_pos : 0 < W := by decide
theorem W_pos_real : (0:ℝ) < W := by exact_mod_cast W_pos

theorem both {P : Level → Prop} {α β : Level} (ha : P α) (hb : P β) (m n : ℕ) :
    ∀ l ∈ List.replicate m α ++ List.replicate n β, P l := by
  intro l hl
  rcases List.mem_append.mp hl with ha' | hb'
  · exact (List.mem_replicate.mp ha').2.symm ▸ ha
  · exact (List.mem_replicate.mp hb').2.symm ▸ hb

theorem first_legal : ∀ l ∈ firstBlock, Legal l := both small_legal large_legal _ _
theorem second_legal : ∀ l ∈ secondBlock, Legal l := by
  intro l hl
  exact (List.mem_replicate.mp hl).2.symm ▸ small_legal
theorem third_legal : ∀ l ∈ thirdBlock, Legal l := both thirdTwo_legal thirdFour_legal _ _
theorem last_legal : ∀ l ∈ lastBlock, Legal l := both lastTwo_legal lastFour_legal _ _

theorem first_balanced : Balanced firstBlock :=
  both (P:=fun l => l.q = l.Q) small_eq large_eq _ _

theorem second_balanced : Balanced secondBlock := by
  intro l hl
  exact (List.mem_replicate.mp hl).2.symm ▸ small_eq

structure HasRates (ls : List Level) (s b x : ℝ) : Prop where
  len : ls.length = W
  alphabet : total sCost ls = W*s
  uniform : total bCost ls = W*b
  ordinary : total xCost ls = W*x

theorem first_rates : HasRates firstBlock (1.06710021) x₁ x₁ := by
  constructor
  · rw [firstBlock, List.length_append, List.length_replicate, List.length_replicate]
    rfl
  · rw [firstBlock, total_append, total_replicate, total_replicate, small_costs.1, large_costs.1]
    norm_num [W]
  · rw [firstBlock, total_append, total_replicate, total_replicate,
      small_costs.2.1, large_costs.2.1]
    norm_num [W,x₁]
    ring
  · rw [firstBlock, total_append, total_replicate, total_replicate,
      small_costs.2.2, large_costs.2.2]
    norm_num [W,x₁]
    ring

theorem second_rates : HasRates secondBlock 1 x₂ x₂ := by
  constructor
  · exact List.length_replicate
  · rw [secondBlock, total_replicate, small_costs.1]
  · rw [secondBlock, total_replicate, small_costs.2.1, x₂]
  · rw [secondBlock, total_replicate, small_costs.2.2, x₂]

theorem third_rates : HasRates thirdBlock f (1-f*c) x₃ := by
  constructor
  · rw [thirdBlock, List.length_append, List.length_replicate, List.length_replicate]
    rfl
  · rw [thirdBlock, total_append, total_replicate, total_replicate,
      thirdTwo_costs.1, thirdFour_costs.1]
    norm_num [W,f]
  · rw [thirdBlock, total_append, total_replicate, total_replicate,
      thirdTwo_costs.2.1, thirdFour_costs.2.1]
    norm_num [W,f]
    ring
  · rw [thirdBlock, total_append, total_replicate, total_replicate,
      thirdTwo_costs.2.2, thirdFour_costs.2.2]
    norm_num [W]
    ring

theorem last_rates : HasRates lastBlock g (1-g*c) x₄ := by
  constructor
  · rw [lastBlock, List.length_append, List.length_replicate, List.length_replicate]
    rfl
  · rw [lastBlock, total_append, total_replicate, total_replicate,
      lastTwo_costs.1, lastFour_costs.1]
    norm_num [W,g]
  · rw [lastBlock, total_append, total_replicate, total_replicate,
      lastTwo_costs.2.1, lastFour_costs.2.1]
    norm_num [W,g]
    ring
  · rw [lastBlock, total_append, total_replicate, total_replicate,
      lastTwo_costs.2.2, lastFour_costs.2.2]
    norm_num [W]
    ring

/-- Both ordinary moment recurrences contract over a whole tail block.
The inverse recurrence need not contract at every individual level. -/
theorem HasRates.contract {ls : List Level} {s b x : ℝ} (h : HasRates ls s b x)
    (hx : 0 < x) (hb : b ≤ 1) (hm : 1 + x < 2*b) :
    (ls.map fun l => l.Q/l.c).prod < 1 ∧
    (ls.map fun l => 2*l.Q*l.c^2).prod < 1 := by
  rw [inverse_product, square_product, h.ordinary, h.uniform, h.len]
  constructor
  · apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith only [mul_lt_mul_of_pos_left hm W_pos_real]
  · apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hb W_pos_real.le, mul_pos W_pos_real hx]

theorem third_contract :
    (thirdBlock.map fun l => l.Q/l.c).prod < 1 ∧
    (thirdBlock.map fun l => 2*l.Q*l.c^2).prod < 1 := by
  apply third_rates.contract tail_slopes.1.1
  · unfold f
    linarith only [c_bounds.1]
  · linarith only [tail_slopes.1.2.2]

theorem last_contract :
    (lastBlock.map fun l => l.Q/l.c).prod < 1 ∧
    (lastBlock.map fun l => 2*l.Q*l.c^2).prod < 1 := by
  apply last_rates.contract tail_slopes.2.1
  · unfold g
    linarith only [c_bounds.1]
  · linarith only [tail_slopes.2.2.2]

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.Chain -/
section Part

/-!
# An integral realization of the schedule

One scale unit contains 100,000,000 blocks. Repeating that unit h times
scales all four phase lengths by h while preserving the exact ratios.
The total number of levels exceeds the address logarithm by at most
one fixed period. This changes only the asymptotic constant.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent

def prefixBlocks (h : ℕ) : List (List Level) :=
  List.replicate (38078680*h) firstBlock ++ List.replicate (55037830*h) secondBlock
def tailBlocks (h : ℕ) : List (List Level) :=
  List.replicate (6883490*h) thirdBlock ++ List.replicate (247330439*h) lastBlock

def prefixLevels (h : ℕ) : List Level := (prefixBlocks h).flatten
def tailLevels (h : ℕ) : List Level := (tailBlocks h).flatten
def blocks (h : ℕ) : List (List Level) := prefixBlocks h ++ tailBlocks h
def levels (h : ℕ) : List Level := (blocks h).flatten

def scale (h : ℕ) : ℝ := 100000000 * W * h
def period : ℕ := 347330439 * W
def copies (n : ℕ) : ℕ := Nat.log 2 (n+1) / period + 1

theorem period_pos : 0 < period := Nat.mul_pos (by decide) W_pos
theorem copies_pos (n : ℕ) : 0 < copies n := Nat.succ_pos _
theorem scale_pos {h : ℕ} (hh : 0 < h) : 0 < scale h := by
  have hw := W_pos
  unfold scale
  positivity

theorem levels_eq (h : ℕ) : levels h = prefixLevels h ++ tailLevels h := by
  rw [levels,blocks,List.flatten_append]
  rfl

theorem prefixLevels_eq (h : ℕ) : prefixLevels h =
    (List.replicate (38078680*h) firstBlock).flatten ++
    (List.replicate (55037830*h) secondBlock).flatten := by
  rw [prefixLevels, prefixBlocks, List.flatten_append]

theorem tailLevels_eq (h : ℕ) : tailLevels h =
    (List.replicate (6883490*h) thirdBlock).flatten ++
    (List.replicate (247330439*h) lastBlock).flatten := by
  rw [tailLevels, tailBlocks, List.flatten_append]

theorem prefix_balanced (h : ℕ) : Balanced (prefixLevels h) := by
  intro l hl
  obtain ⟨ls,hls,hmem⟩ := List.mem_flatten.mp hl
  rcases List.mem_append.mp hls with hs | hs
  · rw [(List.mem_replicate.mp hs).2] at hmem
    exact first_balanced _ hmem
  · rw [(List.mem_replicate.mp hs).2] at hmem
    exact second_balanced _ hmem

theorem block_valid {h : ℕ} {ls : List Level} (hl : ls ∈ blocks h) :
    ls.length = W ∧ ∀ l ∈ ls, Legal l := by
  rcases List.mem_append.mp hl with hp | ht
  · rcases List.mem_append.mp hp with h₁ | h₂
    · rw [(List.mem_replicate.mp h₁).2]
      exact ⟨first_rates.len,first_legal⟩
    · rw [(List.mem_replicate.mp h₂).2]
      exact ⟨second_rates.len,second_legal⟩
  · rcases List.mem_append.mp ht with h₃ | h₄
    · rw [(List.mem_replicate.mp h₃).2]
      exact ⟨third_rates.len,third_legal⟩
    · rw [(List.mem_replicate.mp h₄).2]
      exact ⟨last_rates.len,last_legal⟩

theorem block_survival {h : ℕ} {ls : List Level} (hl : ls ∈ blocks h) :
    (ls.map Level.q).prod ≤ ((2:ℝ)^25)⁻¹ :=
  beta_bound (block_valid hl).2 (by rw [(block_valid hl).1]; decide)

theorem legal {h : ℕ} {l : Level} (hl : l ∈ levels h) : Legal l := by
  obtain ⟨ls,hls,hmem⟩ := List.mem_flatten.mp hl
  exact (block_valid hls).2 l hmem

theorem length_prefix (h : ℕ) : (prefixLevels h).length = 93116510 * W * h := by
  rw [prefixLevels_eq,List.length_append,List.length_flatten,List.length_flatten,
    List.map_replicate,List.map_replicate,List.sum_replicate_nat,List.sum_replicate_nat,
    first_rates.len,second_rates.len]
  ring

theorem length_tail (h : ℕ) : (tailLevels h).length = 254213929 * W * h := by
  rw [tailLevels_eq,List.length_append,List.length_flatten,List.length_flatten,
    List.map_replicate,List.map_replicate,List.sum_replicate_nat,List.sum_replicate_nat,
    third_rates.len,last_rates.len]
  ring

theorem length_eq (h : ℕ) : (levels h).length = period * h := by
  rw [levels_eq,List.length_append,length_prefix,length_tail,period]
  ring

theorem length_scaled (h : ℕ) : ((levels h).length:ℝ) = scale h * K := by
  rw [length_eq,period,scale,K]
  push_cast
  ring

theorem length_prefix_scaled (h : ℕ) : ((prefixLevels h).length:ℝ) = scale h * p := by
  rw [length_prefix,scale,p]
  push_cast
  ring

theorem length_bounds (n : ℕ) :
    Nat.log 2 (n+1) + 1 ≤ (levels (copies n)).length ∧
    (levels (copies n)).length ≤ Nat.log 2 (n+1) + period := by
  rw [length_eq,copies]
  exact ⟨Nat.lt_mul_div_succ _ period_pos,
    by rw [Nat.mul_add,Nat.mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _⟩

theorem length_log (n : ℕ) :
    (levels (copies n)).length + 1 ≤ (period + 2) * Nat.log 2 (n+2) := by
  have hm := Nat.log_mono_right (b:=2) (by omega : n+1 ≤ n+2)
  have hl : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hu := (length_bounds n).2
  nlinarith only [hm,hl,hu,Nat.le_mul_of_pos_right period hl]

theorem prefix_cost (h : ℕ) : total xCost (prefixLevels h) = scale h * B p := by
  rw [prefixLevels_eq,total_append,total_repeat,total_repeat,
    first_rates.ordinary,second_rates.ordinary,B,acc_second a_lt_p.le le_rfl]
  unfold scale a p
  push_cast
  ring

theorem tail_cost (h : ℕ) : total bCost (tailLevels h) = scale h * (B K - B p) := by
  rw [tailLevels_eq,total_append,total_repeat,total_repeat,
    third_rates.uniform,last_rates.uniform,B,acc_fourth one_lt_K.le,acc_second a_lt_p.le le_rfl]
  unfold scale a p K
  push_cast
  ring

/-- The probability factors governing the trial count have exactly
the exponent in the continuous calculation, without a rounding loss. -/
theorem trial_rate (h : ℕ) :
    V (prefixLevels h) * (ρ (tailLevels h))^2 =
      (2:ℝ)^(-((1+D/K) * (levels h).length)) := by
  rw [V_product,rho_product,prefix_cost,tail_cost,length_prefix_scaled,length_scaled,
    ← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  have hk := K_pos.ne'
  unfold D
  field_simp
  ring

theorem trial_exponent : 1 < 1+D/K ∧ 1+D/K < 1.287910346 := by
  constructor <;> linarith only [overhead.1,overhead.2]

end CDS.Pulse.Rates

end

end Part

/- Pulse.Tickets -/
section Part

/-!
# The proposal and its conditional weights

A ticket is zero with probability 2⁻²⁴. Its remaining values divide
equally among the nonzero columns. The proposed path depends on one
ticket per level. Weighting admission at the leading bit changes the
effective continuation and stopping probabilities.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Independent Disclosure Finset
open Rates (d d_pos d_lt d_eq)
open scoped BigOperators Classical

abbrev Levels := List Level

def abc (l : Level) (h : Rates.Alphabet l) :
    Ticket ≃ Option (l.Label × Fin ((2^24 - 1) / l.r)) :=
  Fintype.equivOfCardEq (by
    rw [card_bits, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.mul_div_cancel' h.divides]
    decide)

def pick (l : Level) (b : Ticket) : Option l.Label :=
  if h : Rates.Alphabet l then (abc l h b).map Prod.fst else none

theorem pick_avg (l : Level) (h : Rates.Alphabet l) (f : Option l.Label → ℝ) :
    (𝔼 b : Ticket, f (pick l b)) =
      (1-d)*f none + d/(l.r:ℝ) * ∑ i, f (some i) := by
  rw [Fintype.expect_equiv (abc l h) _ (fun o => f (o.map Prod.fst))
    (fun b => by simp [pick,h]), Fintype.expect_eq_sum_div_card, Fintype.sum_option,
    Fintype.sum_prod_type, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  let R := (2^24 - 1) / l.r
  have he : l.r * R = 2^24 - 1 := Nat.mul_div_cancel' h.divides
  change _ / (↑(l.r * R + 1) : ℝ) = _
  rw [he, d_eq]
  have hr : (0:ℝ) < l.r := l.r_pos
  have er : (R:ℝ) = (2^24 - 1) / (l.r:ℝ) := by
    rw [eq_div_iff hr.ne',mul_comm]
    have hc : l.r * R = 16777215 := by simpa using he
    norm_num
    exact_mod_cast hc
  simp only [Option.map_none, Option.map_some, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  change (f none + (R:ℝ) * ∑ i, f (some i)) / _ = _
  rw [er]
  norm_num
  field_simp

def path : (ls : Levels) → Tape → Path ls
  | [], _ => ()
  | l :: ls, z => (pick l (z 0), path ls (drop 1 z))

theorem same_raw (ls : Levels) (z z' : Tape) (j i : ℕ) (h : z j = z' j) :
    raw ls (path ls z) j i ↔ raw ls (path ls z') j i := by
  induction ls generalizing z z' j with
  | nil => exact Iff.rfl
  | cons l ls ih =>
    cases j with
    | zero => simp [raw, path, h]
    | succ j => exact ih (drop 1 z) (drop 1 z') j h

def β (ls : Levels) := (ls.map Level.q).prod

@[simp] theorem beta_empty : β [] = 1 := rfl
@[simp] theorem beta_cons (l : Level) (ls : Levels) : β (l::ls) = l.q * β ls :=
  List.prod_cons
theorem beta_append (A B : Levels) : β (A++B) = β A * β B := by simp [β]

theorem beta_pos (ls : Levels) : 0 < β ls := by
  induction ls with
  | nil => exact zero_lt_one
  | cons l ls ih => exact mul_pos l.hq ih

theorem beta_le (ls : Levels) : β ls ≤ 1 := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih =>
    exact (mul_le_of_le_one_left (beta_pos ls).le l.hq'.le).trans ih

def Valid (bs : List Levels) : Prop :=
  ∀ B ∈ bs, B.length = Rates.W ∧ (∀ l ∈ B, Rates.Legal l) ∧ β B ≤ ((2:ℝ)^25)⁻¹

theorem valid (h : ℕ) : Valid (Rates.blocks h) :=
  fun _ hb => ⟨(Rates.block_valid hb).1,(Rates.block_valid hb).2,Rates.block_survival hb⟩

theorem valid_cons (B : Levels) (bs : List Levels) :
    Valid (B::bs) ↔ (B.length = Rates.W ∧ (∀ l ∈ B, Rates.Legal l) ∧
      β B ≤ ((2:ℝ)^25)⁻¹) ∧ Valid bs := by simp [Valid]

theorem valid_legal {bs : List Levels} (h : Valid bs) : ∀ l ∈ bs.flatten, Rates.Legal l := by
  intro l hl
  obtain ⟨B,hB,hl⟩ := List.mem_flatten.mp hl
  exact (h B hB).2.1 l hl

/-- x is the correction on first stop, y the weight on passing
the block. Neither depends on the proposal within this block. -/
def ratio : Levels → ℝ → ℝ → Tape → ℝ
  | [], _, y, _ => y
  | l::ls, x, y, z =>
    match pick l (z 0) with
    | none => (1-l.q)/(1-d)*x
    | some _ => (l.q/d) * ratio ls x y (drop 1 z)

def factor (B : Levels) (y : ℝ) : ℝ := (1-β B*y)/(1-β B)

def weight : List Levels → Tape → ℝ
  | [], _ => 1
  | B :: bs, z =>
    let y := weight bs (drop B.length z)
    ratio B (factor B y) y z

theorem factor_bounds {B : Levels} (hb : β B ≤ ((2:ℝ)^25)⁻¹)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (2^24)) :
    factor B y ∈ Set.Icc (0:ℝ) 2 := by
  have h := beta_pos B
  have he : 0 < 1-β B := by linarith
  have h₁ := mul_le_mul hb hy.2 hy.1 (by positivity)
  have h₂ := mul_nonneg h.le hy.1
  exact ⟨div_nonneg (by linarith) he.le, (div_le_iff₀ he).mpr (by linarith)⟩

theorem ratio_bounds {ls : Levels} (h : ∀ l ∈ ls, Rates.Legal l)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 2) (hy : y ∈ Set.Icc (0:ℝ) (2^24)) (z : Tape) :
    ratio ls x y z ∈ Set.Icc (0:ℝ) (2^24) := by
  induction ls generalizing z with
  | nil => exact hy
  | cons l ls ih =>
    have hl := h l (by simp)
    rw [ratio]
    split
    · have hq := hl.2.1
      have hh : (1-l.q)/(1-d) ≤ 2^23 := by
        rw [div_le_iff₀ (sub_pos.mpr d_lt),d_eq]
        linarith
      have hp := div_nonneg (sub_nonneg.mpr l.hq'.le) (sub_nonneg.mpr d_lt.le)
      exact ⟨mul_nonneg hp hx.1, (mul_le_mul hh hx.2 hx.1 (by positivity)).trans (by norm_num)⟩
    · have hv := ih (fun i hi => h i (by simp [hi])) (drop 1 z)
      have hd := (div_le_one d_pos).mpr hl.q_lt.le
      exact ⟨mul_nonneg (div_nonneg l.hq.le d_pos.le) hv.1,
        (mul_le_of_le_one_left hv.1 hd).trans hv.2⟩

theorem weight_bounds {bs : List Levels} (h : Valid bs) (z : Tape) :
    weight bs z ∈ Set.Icc (0:ℝ) (2^24) := by
  induction bs generalizing z with
  | nil => norm_num [weight]
  | cons B bs ih =>
    obtain ⟨⟨_,hl,hb⟩,ht⟩ := (valid_cons B bs).mp h
    exact ratio_bounds hl (factor_bounds hb (ih ht _)) (ih ht _) z

def law {bs : List Levels} (hv : Valid bs) : Law (Fin bs.flatten.length) 24 bs.flatten where
  entryWeight z := ((2:ℝ)^25)⁻¹ * weight bs (pad z)
  range z := by
    have h := weight_bounds hv (pad z)
    exact ⟨mul_nonneg (by positivity) h.1, by linarith [h.2]⟩
  path z := path bs.flatten (pad z)

theorem separated {bs : List Levels} (hv : Valid bs) : Separated (law hv) := by
  intro j i z z' he
  exact same_raw _ (pad z) (pad z') j.val i (by simp [he])

end CDS.Pulse.Roll

end

end Part

/- Pulse.Weight -/
section Part

/-!
# Backward weights and the first-stop law

Averaging a complete block normalizes admission even at a fixed future.
If the future itself has mean weight one, any test that cannot inspect
tickets after its first stop sees the ordinary continuation weights
through the block. Iterating gives the comparison at a block boundary.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Independent Disclosure Finset
open Rates (d d_pos d_lt d_eq)
open scoped BigOperators Classical

/-- Two choices of the stop multiplier agree on the prefix law whenever
their averages agree. The all-pass multiplier may depend on the future. -/
def prefixRatio (A : Levels) (x y : Tape → ℝ) (v : Tape) :=
  ratio A (x (drop A.length v)) (y (drop A.length v)) v

theorem prefix_push (l : Level) (ls : Levels) (x y : Tape → ℝ) (t : Ticket) (v : Tape) :
    prefixRatio (l::ls) x y (push t v) =
    match pick l t with
    | none => (1-l.q)/(1-d) * x (drop ls.length v)
    | some _ => l.q/d * prefixRatio ls x y v := by
  simp only [prefixRatio, ratio, List.length_cons, drop_push, push]
  rfl

theorem pick_two (l : Level) (hl : Rates.Alphabet l) (x y : ℝ) :
    (𝔼 b : Ticket,
      (match pick l b with
        | none => (1-l.q)/(1-d)*x
        | some _ => l.q/d*y)) = (1-l.q)*x + l.q*y := by
  rw [pick_avg l hl (fun o => match o with
    | none => (1-l.q)/(1-d)*x
    | some _ => l.q/d*y)]
  have hp := l.r_pos
  have hd := d_pos
  have hs := sub_pos.mpr d_lt
  simp only [sum_const,card_univ,Level.Label,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem av_drop_only (m n : ℕ) (f : Tape → ℝ) (z : Tape) :
    av (m+n) (fun v => f (drop m v)) z = av n f z := by
  rw [av_append]
  congr 1
  funext u
  exact (av_ext m u (g := fun _ => f u) (fun v hv => by rw [hv])).trans (av_const ..)

theorem prefix_mean {A : Levels} (ha : ∀ l ∈ A, Rates.Legal l) (x y : Tape → ℝ)
    (n : ℕ) (z : Tape) :
    av (A.length+n) (prefixRatio A x y) z =
    (1-β A)*av n x z + β A*av n y z := by
  induction A with
  | nil => simp; rfl
  | cons l ls ih =>
    rw [List.length_cons, Nat.succ_add, av]
    have he (b : Ticket) :
        av (ls.length+n) (fun v => prefixRatio (l::ls) x y (push b v)) z =
        match pick l b with
        | none => (1-l.q)/(1-d)*av n x z
        | some _ => l.q/d*av (ls.length+n) (prefixRatio ls x y) z := by
      simp only [prefix_push]
      cases pick l b <;> simp only [av_mul, av_drop_only]
    simp_rw [he]
    rw [pick_two l (ha l (by simp)).1, ih (fun i hi => ha i (by simp [hi])), beta_cons]
    ring

theorem weight_cons (B : Levels) (bs : List Levels) :
    weight (B::bs) = prefixRatio B (fun v => factor B (weight bs v)) (weight bs) := by
  funext v
  rfl

theorem factor_avg (B : Levels) (n : ℕ) (f : Tape → ℝ) (z : Tape) :
    av n (fun v => factor B (f v)) z = factor B (av n f z) := by
  simp only [factor, div_eq_mul_inv, av_mul', av_sub, av_const, av_mul]

theorem normalized {B : Levels} {bs : List Levels} (h : Valid (B::bs))
    (n : ℕ) (z : Tape) : av (B.length+n) (weight (B::bs)) z = 1 := by
  obtain ⟨_,hl,hb⟩ := h B (by simp)
  have hp : 0 < 1 - β B := by linarith
  rw [weight_cons, prefix_mean hl, factor_avg, factor]
  field_simp
  ring

def Stops : Levels → (Tape → ℝ) → Prop
  | [], _ => True
  | l::ls, f => ∀ b : Ticket, match pick l b with
    | none => ∀ v, f (push b v) = f (push b 0)
    | some _ => Stops ls (fun v => f (push b v))

theorem stops_const (A : Levels) (c : ℝ) : Stops A (fun _ => c) := by
  induction A with
  | nil => trivial
  | cons l ls ih =>
    intro b
    split
    · exact fun _ => rfl
    · exact ih

theorem stops_mul (A : Levels) (c : ℝ) {f : Tape → ℝ} (hf : Stops A f) :
    Stops A (fun z => c * f z) := by
  induction A generalizing f with
  | nil => trivial
  | cons l ls ih =>
    intro b
    have h := hf b
    cases he : pick l b <;> simp only [he] at h ⊢
    · exact fun v => congrArg (c * ·) (h v)
    · exact ih h

theorem stops_run (A B : Levels) (k : ℕ) (h : Bool) (w : Sample (A++B)) :
    Stops A (fun v => Fixed.run (A++B) k (path (A++B) v) h w) := by
  induction A generalizing h k with
  | nil => trivial
  | cons l ls ih =>
    cases k with
    | zero =>
      simp only [Fixed.run_zero]
      exact stops_const _ _
    | succ k =>
      intro b
      change (match pick l b with
        | none => _
        | some _ => _)
      cases he : pick l b with
      | none =>
        intro v
        simp only [List.cons_append, path, push, Fixed.run, Fixed.step, he]
      | some i =>
        change Stops ls (fun v => Fixed.step l (pick l b)
          (Fixed.run (ls++B) k (path (ls++B) v)) h w)
        rw [he]
        simp only [Fixed.step]
        split_ifs <;> first | exact stops_const _ _ | exact stops_mul _ _ (ih ..)

theorem swap_stop {A : Levels} {x x' y f : Tape → ℝ} {n : ℕ} {z : Tape}
    (hx : av n x z = av n x' z) (hf : Stops A f) :
    av (A.length+n) (fun v => prefixRatio A x y v * f v) z =
    av (A.length+n) (fun v => prefixRatio A x' y v * f v) z := by
  induction A generalizing f with
  | nil => rfl
  | cons l ls ih =>
    rw [List.length_cons, Nat.succ_add, av, av]
    apply avg_ext
    intro b
    have h := hf b
    cases he : pick l b <;> simp only [he, prefix_push] at h ⊢
    · simp only [h, av_mul', av_mul, av_drop_only, hx]
    · simp only [mul_assoc, av_mul]
      rw [ih h]


theorem stops_take (A B : Levels) {f : Tape → ℝ} (hf : Stops (A++B) f) : Stops A f := by
  induction A generalizing f with
  | nil => trivial
  | cons l ls ih =>
    intro b
    have h := hf b
    cases he : pick l b <;> simp only [he] at h ⊢
    · exact h
    · exact ih h

theorem swap_future {A B : Levels} {x y y' f : Tape → ℝ} {n : ℕ} {z : Tape}
    (hf : Stops (A++B) f) (hy : ∀ g : Tape → ℝ, Stops B g →
      av n (fun v => y v * g v) z = av n (fun v => y' v * g v) z) :
    av (A.length+n) (fun v => prefixRatio A x y v * f v) z =
    av (A.length+n) (fun v => prefixRatio A x y' v * f v) z := by
  induction A generalizing f with
  | nil =>
    rw [List.length_nil, Nat.zero_add]
    exact hy _ hf
  | cons l ls ih =>
    rw [List.length_cons, Nat.succ_add, av, av]
    apply avg_ext
    intro b
    have h := hf b
    cases he : pick l b <;> simp only [he, prefix_push] at h ⊢
    simp only [mul_assoc, av_mul]
    rw [ih h]

def plain (A : Levels) (y : Tape → ℝ) := prefixRatio A (fun _ => 1) y

theorem plain_append (A B : Levels) (y : Tape → ℝ) :
    plain (A++B) y = plain A (plain B y) := by
  induction A with
  | nil => rfl
  | cons l ls ih =>
    funext v
    have hv : v = push (v 0) (drop 1 v) := by ext1 i; cases i <;> rfl
    have hp (A : Levels) (y : Tape → ℝ) (t : Ticket) (z : Tape) :
        plain (l::A) y (push t z) =
        match pick l t with
        | none => (1-l.q)/(1-d)*1
        | some _ => l.q/d * plain A y z := prefix_push ..
    rw [hv, List.cons_append, hp, hp, ih]

theorem plain_mean {A : Levels} (h : ∀ l ∈ A, Rates.Legal l)
    {y : Tape → ℝ} {n : ℕ} {z : Tape} (hy : av n y z = 1) :
    av (A.length+n) (plain A y) z = 1 := by
  rw [plain, prefix_mean h, av_const, hy]
  ring

/-- After an intervening block has been averaged, even a fixed later
suffix has weight one. Thus admissible tests see independent choices
through the entire preceding segment. -/
theorem flatten {P Q : List Levels} (hv : Valid (P++Q))
    {n : ℕ} {z : Tape} (hn : av n (weight Q) z = 1) (f : Tape → ℝ)
    (hf : Stops P.flatten f) :
    av (P.flatten.length+n) (fun v => weight (P++Q) v * f v) z =
    av (P.flatten.length+n) (fun v => plain P.flatten (weight Q) v * f v) z := by
  induction P generalizing f with
  | nil => rfl
  | cons B P ih =>
    obtain ⟨⟨_,_,hb⟩,ht⟩ := (valid_cons B (P++Q)).mp hv
    have hy : av (P.flatten.length+n) (weight (P++Q)) z = 1 := by
      cases P with
      | nil => simpa using hn
      | cons C P =>
        rw [List.flatten_cons,List.length_append, Nat.add_assoc]
        exact normalized ht _ _
    have hx : av (P.flatten.length+n) (fun v => factor B (weight (P++Q) v)) z =
        av (P.flatten.length+n) (fun _ => 1) z := by
      rw [factor_avg, hy, av_const, factor, mul_one, div_self (by linarith : 1-β B ≠ 0)]
    rw [List.flatten_cons, List.length_append, Nat.add_assoc, List.cons_append, weight_cons,
      plain_append, swap_stop hx (stops_take B P.flatten hf)]
    exact swap_future (A:=B) (B:=P.flatten) hf (ih ht)

end CDS.Pulse.Roll

end

end Part

/- Pulse.Monotone -/
section Part

/-!
# Resampling is cheaper after more tickets have been averaged

A comparison at an aligned block boundary suffices for every intermediate
set of previously averaged tickets. We prove joint convexity on the
relevant support, including points where both densities vanish.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Disclosure Finset
open scoped BigOperators Classical

theorem dual {x y : ℝ} (hy : 0 ≤ y) (hz : y = 0 → x = 0) (t : ℝ) :
    2*t*(x-y) - t^2*y ≤ (x-y)^2/y := by
  rcases hy.eq_or_lt with he|he
  · rw [hz he.symm, ← he]
    norm_num
  rw [le_div_iff₀ he]
  nlinarith only [sq_nonneg ((x-y) - t*y)]

theorem convex {A : Type} [Fintype A] (x y : A → ℝ)
    (hy : ∀ a, 0 ≤ y a) (hz : ∀ a, y a = 0 → x a = 0) :
    ((𝔼 a, x a) - (𝔼 a, y a))^2 / (𝔼 a, y a) ≤ 𝔼 a, (x a-y a)^2 / y a := by
  let t := ((𝔼 a, x a) - (𝔼 a, y a)) / (𝔼 a, y a)
  have he := avg_le fun a => dual (hy a) (hz a) t
  rw [expect_sub_distrib, ← mul_expect, ← mul_expect, expect_sub_distrib] at he
  refine le_trans (le_of_eq ?_) he
  unfold t
  by_cases h : (𝔼 a, y a) = 0
  · simp [h]
  field_simp
  ring

variable {J W : Type} [Fintype J] [DecidableEq J] [Fintype W] {k : ℕ}
    (f : (J → Bits k) → W → ℝ) (hn : ∀ z w, 0 ≤ f z w)
    {E H : Finset J} {j i : J}

include hn

omit [Fintype W] in
theorem mix_nn (E : Finset J) (z : J → Bits k) (w : W) :
    0 ≤ mix f E z w := expect_nonneg fun _ _ => hn ..

omit [Fintype W] in
theorem mix_cap (hj : j ∉ E) (z : J → Bits k) (w : W) :
    mix f E z w ≤ (2:ℝ)^k * mix f (insert j E) z w := by
  rw [← mix_insert f E j hj, Fintype.expect_eq_sum_div_card, card_bits,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  simpa only [Function.update_eq_self] using
    (single_le_sum (f := fun t => mix f E (Function.update z j t) w)
      (fun t _ => mix_nn f hn ..) (mem_univ (z j)))

theorem oneStep_insert (hj : j ∉ E) (hi : i ∉ E) (hne : i ≠ j) :
    oneStep f (insert i E) j ≤ oneStep f E j := by
  unfold oneStep
  rw [← resample_const i (fun z : J → Bits k =>
    𝔼 w, (mix f E z w - mix f (insert j E) z w)^2 / mix f (insert j E) z w)]
  apply avg_le
  intro z
  rw [expect_comm (univ : Finset (Bits k)) (univ : Finset W)]
  apply avg_le
  intro w
  rw [insert_comm, ← mix_insert f E i hi, ← mix_insert f (insert j E) i
    (by simp [hne,hi])]
  refine convex _ _ (fun t => mix_nn f hn ..) ?_
  intro t he
  have hh := mix_cap f hn hj (Function.update z i t) w
  rw [he,mul_zero] at hh
  exact le_antisymm hh (mix_nn f hn ..)

theorem oneStep_mono (h : H ⊆ E) (hj : j ∉ E) :
    oneStep f E j ≤ oneStep f H j := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : E ⊆ H
    · exact le_of_eq (by rw [Subset.antisymm he h])
    obtain ⟨i,hi,hih⟩ := not_subset.mp he
    have hu := ih (E.erase i) (erase_ssubset hi) (subset_erase.mpr ⟨h,hih⟩)
      (fun h => hj (mem_of_mem_erase h))
    have hv := oneStep_insert f hn (E := E.erase i) (j:=j) (fun h => hj (mem_of_mem_erase h))
      (notMem_erase i E) (show i ≠ j from fun e => hj (e ▸ hi))
    rw [insert_erase hi] at hv
    exact hv.trans hu

theorem oneStep_basic (hm : ∀ z, (𝔼 w, f z w) = 1) (hj : j ∉ E) :
    oneStep f E j ≤ ((2:ℝ)^k + 1)^2 := by
  refine avg_bound fun z => ?_
  have hmean : (𝔼 w, mix f (insert j E) z w) = 1 := by
    unfold mix
    rw [expect_comm]
    simp only [hm, Fintype.expect_const]
  refine le_trans (b := 𝔼 w, ((2:ℝ)^k+1)^2 * mix f (insert j E) z w)
    (avg_le fun w => ?_) (by rw [← mul_expect, hmean, mul_one])
  let a := mix f E z w
  let b := mix f (insert j E) z w
  have ha : 0 ≤ a := mix_nn f hn ..
  have hb : 0 ≤ b := mix_nn f hn ..
  have h : a ≤ 2^k*b := mix_cap f hn hj z w
  change (a-b)^2 / b ≤ _ * b
  rcases hb.eq_or_lt with he|he
  · rw [← he, div_zero, mul_zero]
  have h' : |a-b| ≤ (2^k+1)*b := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) hb]
  rw [div_le_iff₀ he, mul_assoc, ← sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h' _

end CDS.Pulse.Roll

end

end Part

/- Pulse.Boundary -/
section Part

/-!
# From a finite ticket hybrid to a stream average

Conditioning on the suffix preserves the independent uniform law of the
earlier tickets. Resampling coordinate j then only changes suffix position j-m.
-/

noncomputable section

namespace CDS.Pulse.Roll
open Disclosure Finset
open scoped BigOperators Classical

variable {n m : ℕ}

def early (n m : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < m)

theorem initial (h : m ≤ n) (e : (Fin m → Ticket) → ℝ) :
    (𝔼 b : Fin n → Ticket, e (fun i => b (Fin.castLE h i))) = 𝔼 u, e u := by
  rw [← av_full n 0 (fun b => e (fun i => b (Fin.castLE h i)))]
  change av n (fun v => e (fun i => v i.val)) 0 = _
  have H := av_append m (n-m) (fun v => e (fun i => v i.val)) 0
  rw [Nat.add_sub_of_le h] at H
  rw [H]
  have hx : av m (fun v => e (fun i => v i.val)) = fun _ => 𝔼 u, e u :=
    funext fun z => av_full m z e
  rw [hx,av_const]

theorem reshape (h : m ≤ n) (b z : Fin n → Ticket) :
    pad (fun i => if i ∈ early n m then b i else z i) =
    stick (fun i => b (Fin.castLE h i)) (drop m (pad z)) := by
  ext1 i
  by_cases hi : i < m
  · have hin := hi.trans_le h
    simp [pad,stick,hin,hi,early]
  · simp only [stick, dif_neg hi, drop, Nat.sub_add_cancel (le_of_not_gt hi)]
    by_cases hn : i < n <;> simp [pad,stick,hn,hi,early]

theorem drop_update (z : Tape) (j : ℕ) (hj : m ≤ j) (t : Ticket) :
    drop m (Function.update z j t) = Function.update (drop m z) (j-m) t := by
  ext1 i
  by_cases hi : i = j-m
  · subst i
    simp [drop,Nat.sub_add_cancel hj]
  · have h : i+m ≠ j := by omega
    simp [drop, Function.update_of_ne h, Function.update_of_ne hi]

variable {U V : Type} [Fintype U] [Fintype V] (f : U → Tape → ℝ)

omit [Fintype U] in
theorem mix_early (h : m ≤ n) (z : Fin n → Ticket) (w : U) :
    mix (fun b w => f w (pad b)) (early n m) z w = av m (f w) (drop m (pad z)) := by
  rw [av_fin, ← initial h (fun u => f w (stick u (drop m (pad z))))]
  apply avg_ext
  intro b
  exact congrArg (f w) (reshape h b z)

def score (m r i : ℕ) : ℝ :=
  let F := fun w => av m (f w)
  let G := fun w z => 𝔼 t, F w (Function.update z i t)
  av r (fun z => 𝔼 w, (F w z - G w z)^2 / G w z) 0

theorem boundary (g : (Fin n → Ticket) → V → ℝ) (e : V ≃ U)
    (hg : ∀ z w, g z w = f (e w) (pad z)) (j : Fin n) (h : m ≤ j.val) :
    oneStep g (early n m) j = score f m (n-m) (j.val-m) := by
  have hn := h.trans j.isLt.le
  have h0 : j ∉ early n m := by simp [early,not_lt.mpr h]
  have hx (z : Fin n → Ticket) (w : V) :
      mix g (early n m) z w = av m (f (e w)) (drop m (pad z)) := by
    rw [show g = (fun z w => f (e w) (pad z)) by funext z w; exact hg z w]
    exact mix_early (fun v => f (e v)) hn z w
  have hy (z : Fin n → Ticket) (w : V) :
      mix g (insert j (early n m)) z w =
      𝔼 t, av m (f (e w)) (Function.update (drop m (pad z)) (j.val-m) t) := by
    rw [← mix_insert g _ _ h0]
    apply avg_ext
    intro t
    rw [hx,pad,stick_update,drop_update _ _ h]
    rfl
  unfold score
  dsimp only
  rw [← av_drop_only m, Nat.add_sub_of_le hn, av_fin]
  unfold oneStep
  apply avg_ext
  intro z
  apply Fintype.expect_equiv e
  intro w
  rw [hx,hy]
  rfl

end CDS.Pulse.Roll

end

end Part

/- Pulse.Independent.Lift -/
section Part

/-!
# Ordinary continuation above arbitrary conditional kernels

`lift` averages the ordinary controls in a prefix, retaining every visible
shift. It is affine because each stopped path has a fixed law. `through`
allows an additional common law, including a pulse whose location is in
the averaged prefix, and puts back the leading bit.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

def lift : (pre tail : List Level) → (Bool → Sample tail → ℝ) →
    Bool → Sample (pre ++ tail) → ℝ
  | [], _, f => f
  | l :: ls, tail, f => l.node (lift ls tail f)

def through (pre tail : List Level) (γ u : ℝ)
    (H : Bool → Sample (pre ++ tail) → ℝ) (f : Bool → Sample tail → ℝ)
    (h : Bool) (x : Full (pre ++ tail)) : ℝ :=
  enter γ (fun b z => (1-u) * lift pre tail f b z + u * H b z) h x

variable {tail : List Level} {f g : Bool → Sample tail → ℝ} {R : ℝ}

theorem lift_mean (pre : List Level) (hf : ∀ h, (𝔼 x, f h x) = 1) (h : Bool) :
    (𝔼 x, lift pre tail f h x) = 1 := by
  induction pre generalizing h with
  | nil => exact hf h
  | cons l ls ih => exact l.node_mean ih h

theorem lift_nn (pre : List Level) (hf : ∀ h x, 0 ≤ f h x) (h : Bool)
    (x : Sample (pre ++ tail)) : 0 ≤ lift pre tail f h x := by
  induction pre generalizing h with
  | nil => exact hf h x
  | cons l ls ih => exact l.node_nonneg ih h x

theorem lift_ratio (pre : List Level) (hr : 1 ≤ R) (hf : ∀ h x, f h x ≤ R * g h x)
    (h : Bool) (x : Sample (pre ++ tail)) :
    lift pre tail f h x ≤ R * lift pre tail g h x := by
  induction pre generalizing h with
  | nil => exact hf h x
  | cons l ls ih =>
    change l.node (lift ls tail f) h x ≤ R * l.node (lift ls tail g) h x
    rcases x with ⟨_ | j,z⟩
    · simp only [Level.node]
      have hsum := sum_le_sum (s := univ) (fun j _ => ih (!h) (z j))
      rw [← mul_sum] at hsum
      linarith only [mul_le_mul_of_nonneg_left hsum l.c_pos.le,
        mul_le_mul_of_nonneg_right hr l.stop_pos.le]
    · simp only [Level.node]
      linarith only [mul_le_mul_of_nonneg_left (ih h (z j)) l.c_pos.le]

theorem through_nn {pre tail : List Level} {γ u : ℝ}
    {H : Bool → Sample (pre ++ tail) → ℝ} {f : Bool → Sample tail → ℝ}
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hH : ∀ b z, 0 ≤ H b z) (hf : ∀ b z, 0 ≤ f b z)
    (h : Bool) (x : Full (pre ++ tail)) : 0 ≤ through pre tail γ u H f h x := by
  have p (b : Bool) : 0 ≤ (1-u) * lift pre tail f b x.2 + u * H b x.2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (lift_nn pre hf b _)) (mul_nonneg hu (hH _ _))
  unfold through enter
  split
  · exact mul_nonneg hg (p _)
  · exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hg')) (mul_nonneg hg (p _))

theorem through_ratio {pre tail : List Level} {γ u : ℝ}
    {H : Bool → Sample (pre ++ tail) → ℝ} {f g : Bool → Sample tail → ℝ}
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hH : ∀ b z, 0 ≤ H b z) (hr : 1 ≤ R) (hf : ∀ b z, f b z ≤ R * g b z)
    (h : Bool) (x : Full (pre ++ tail)) :
    through pre tail γ u H f h x ≤ R * through pre tail γ u H g h x := by
  have p (b : Bool) : γ * ((1-u) * lift pre tail f b x.2 + u * H b x.2) ≤
      R * (γ * ((1-u) * lift pre tail g b x.2 + u * H b x.2)) := by
    linarith only [mul_le_mul_of_nonneg_left (lift_ratio pre hr hf b x.2)
      (mul_nonneg hg (sub_nonneg.mpr hu')), mul_le_mul_of_nonneg_right hr
        (mul_nonneg hg (mul_nonneg hu (hH b x.2)))]
  unfold through enter
  split
  · exact p h
  · linarith only [p (!h), mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hg')]

theorem lift_mix (pre tail : List Level) (u : ℝ) (f g : Bool → Sample tail → ℝ)
    (h : Bool) (x : Sample (pre ++ tail)) :
    lift pre tail (fun b z => (1-u) * f b z + u * g b z) h x =
      (1-u) * lift pre tail f h x + u * lift pre tail g h x := by
  induction pre generalizing h with
  | nil => rfl
  | cons l ls ih =>
    change l.node (lift ls tail _) h x =
      (1-u) * l.node (lift ls tail f) h x + u * l.node (lift ls tail g) h x
    rcases x with ⟨_ | j,z⟩ <;>
      simp only [Level.node, ih, sum_add_distrib, ← mul_sum] <;> ring

theorem lift_sum {I : Type} (pre tail : List Level) (t : Finset I) (w : I → ℝ)
    (hw : ∑ i ∈ t, w i = 1) (F : I → Bool → Sample tail → ℝ)
    (h : Bool) (x : Sample (pre ++ tail)) :
    lift pre tail (fun b z => ∑ i ∈ t, w i * F i b z) h x =
      ∑ i ∈ t, w i * lift pre tail (F i) h x := by
  induction pre generalizing h with
  | nil => rfl
  | cons l ls ih =>
    change l.node (lift ls tail _) h x = ∑ i ∈ t, w i * l.node (lift ls tail (F i)) h x
    rcases x with ⟨_ | j,z⟩
    · simp only [Level.node, ih, mul_add, sum_add_distrib, ← sum_mul, hw, one_mul]
      rw [sum_comm]
      simp only [← mul_sum, mul_left_comm (w _) l.c]
    · simp only [Level.node, ih, mul_sum, mul_left_comm l.c (w _)]

theorem lift_avg {I : Type} [Fintype I] [Nonempty I] (pre tail : List Level)
    (F : I → Bool → Sample tail → ℝ) (h : Bool) (x : Sample (pre ++ tail)) :
    lift pre tail (fun b z => 𝔼 i, F i b z) h x =
      𝔼 i, lift pre tail (F i) h x := by
  have he : ∑ _ : I, (Fintype.card I : ℝ)⁻¹ = 1 := by
    simp [Fintype.card_ne_zero]
  simpa only [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using
    lift_sum pre tail univ (fun _ => (Fintype.card I : ℝ)⁻¹) he F h x

theorem cast_cons (l : Level) {ls ms : List Level} (e : ls = ms)
    (x : Sample (l :: ls)) :
    cast (congrArg Sample (congrArg (List.cons l) e)) x =
      ((x : l.Sample (Sample ls)).1, fun j =>
        cast (congrArg Sample e) ((x : l.Sample (Sample ls)).2 j)) := by
  subst e
  rfl

theorem lift_append (pre mid tail : List Level) (f : Bool → Sample tail → ℝ)
    (h : Bool) (x : Sample (pre ++ (mid ++ tail))) :
    lift pre (mid ++ tail) (lift mid tail f) h x =
      lift (pre ++ mid) tail f h
        (cast (congrArg Sample (List.append_assoc pre mid tail).symm) x) := by
  induction pre generalizing h with
  | nil => rfl
  | cons l ls ih =>
    let e := (List.append_assoc ls mid tail).symm
    change l.node (lift ls (mid ++ tail) _) h x =
      l.node (lift (ls ++ mid) tail f) h
        (cast (congrArg Sample (congrArg (List.cons l) e)) x)
    erw [cast_cons l e x]
    rcases x with ⟨_ | j,z⟩ <;> simp only [Level.node, ih]

end CDS.Pulse.Independent

end

end Part

/- Pulse.Averaged -/
section Part

/-!
# Marginal law through a completed prefix

Average the ordinary tilted path down to an arbitrary cut. The result
is the ordinary node recursion above the first unaveraged level, or
an earlier truncation of that recursion, with no table dependence.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Independent Disclosure Finset
open Rates (d d_pos d_lt d_eq)
open scoped BigOperators Classical

/-- At a cut only the observed prefix has a nonconstant density. -/
def limited : (A B : Levels) → ℕ → (Bool → Sample B → ℝ) → Bool → Sample (A++B) → ℝ
  | [], _, _, f => f
  | l::ls, B, k, f => match k with
    | 0 => fun _ _ => 1
    | r+1 => l.node (limited ls B r f)

theorem limited_lift (A B : Levels) {k : ℕ} (hk : A.length ≤ k)
    (f : Bool → Sample B → ℝ) : limited A B k f = lift A B f := by
  induction A generalizing k with
  | nil => rfl
  | cons l ls ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [limited, lift, ih (by simpa using hk : ls.length ≤ k)]

theorem limited_nn (A B : Levels) (k : ℕ) {f : Bool → Sample B → ℝ}
    (hf : ∀ b x, 0 ≤ f b x) (b : Bool) (x : Sample (A++B)) :
    0 ≤ limited A B k f b x := by
  induction A generalizing k b with
  | nil => exact hf b x
  | cons l ls ih =>
    cases k with
    | zero => exact zero_le_one
    | succ k => exact l.node_nonneg (ih k) b x

/-- The suffix kernel can contain arbitrary dependencies on the later
tickets. It is averaged together with its weight. -/
def kernel (B : Levels) (cut n : ℕ) (y : Tape → ℝ) (z : Tape) (b : Bool)
    (w : Sample B) : ℝ :=
  av n (fun v => y v * Fixed.run B cut (path B v) b w) z

theorem kernel_mean (B : Levels) (cut n : ℕ) (y : Tape → ℝ) (z : Tape)
    (hy : av n y z = 1) (b : Bool) :
    (𝔼 w, kernel B cut n y z b w) = 1 := by
  unfold kernel
  rw [← av_expect]
  simp only [← mul_expect, Fixed.run_avg, mul_one, hy]

theorem kernel_nn (B : Levels) (cut n : ℕ) (y : Tape → ℝ) (z : Tape)
    (hy : ∀ v, 0 ≤ y v) (b : Bool) (w : Sample B) :
    0 ≤ kernel B cut n y z b w := by
  rw [← av_const n z 0]
  exact av_le _ _ fun v => mul_nonneg (hy _) (Fixed.run_nn ..)

theorem kernel_zero (B : Levels) (n : ℕ) (y : Tape → ℝ) (z : Tape)
    (hy : av n y z = 1) : kernel B 0 n y z = fun _ _ => 1 := by
  funext b w
  simp [kernel,Fixed.run_zero,hy]

def stepWeight (l : Level) : Option l.Label → ℝ
  | none => (1-l.q)/(1-d)
  | some _ => l.q/d

theorem node_mean (l : Level) (hl : Rates.Alphabet l) {A : Type}
    (f : Bool → A → ℝ) (b : Bool) (w : l.Sample A) :
    (𝔼 t : Ticket, stepWeight l (pick l t) * Fixed.step l (pick l t) f b w) =
    l.node f b w := by
  rw [pick_avg l hl (fun o => stepWeight l o * Fixed.step l o f b w)]
  have hp := l.r_pos
  have hm := l.M_pos
  have hd := d_pos
  have hs := sub_pos.mpr d_lt
  rcases w with ⟨_ | i,x⟩
  · simp only [Fixed.step, stepWeight, ite_true, ← mul_sum, Level.node, Level.stop,
      Level.c, Level.Q]
    field_simp
  · simp [Fixed.step, stepWeight, Level.node, Level.c, Level.Q, mul_ite]
    field_simp

theorem kernel_step (l : Level) (hl : Rates.Alphabet l) (ls : Levels)
    (k n : ℕ) (y : Tape → ℝ) (z : Tape)
    (b : Bool) (w : Sample (l::ls)) :
    kernel (l::ls) (k+1) (n+1) (plain [l] y) z b w =
      l.node (kernel ls k n y z) b w := by
  refine Eq.trans ?_ (node_mean l hl (kernel ls k n y z) b w)
  unfold kernel
  rw [av]
  refine avg_ext fun t => ?_
  have h (v : Tape) : plain [l] y (push t v) =
      match pick l t with
      | none => (1-l.q)/(1-d)*1
      | some _ => l.q/d * y v := prefix_push ..
  change (av n (fun v => plain [l] y (push t v) *
    Fixed.step l (pick l t) (Fixed.run ls k (path ls v)) b w) z) = _
  simp_rw [h]
  cases he : pick l t with
  | none => simp only [Fixed.step, stepWeight, mul_one, av_const]
  | some i =>
    simp only [Fixed.step, stepWeight]
    split_ifs
    · simp only [mul_assoc, mul_left_comm (y _) (l.M/2), av_mul]
    · simp only [mul_assoc, mul_left_comm (y _) (l.M/2), av_mul]
    · simp

theorem marginal {A : Levels} (ha : ∀ l ∈ A, Rates.Legal l) (B : Levels)
    (k n : ℕ) (y : Tape → ℝ) (z : Tape) (hy : av n y z = 1) (b : Bool)
    (w : Sample (A++B)) :
    kernel (A++B) k (A.length+n) (plain A y) z b w =
      limited A B k (kernel B (k-A.length) n y z) b w := by
  induction A generalizing k b with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Nat.sub_zero]
    rfl
  | cons l ls ih =>
    cases k with
    | zero =>
      rw [kernel_zero _ _ _ _ (plain_mean ha hy)]
      rfl
    | succ k =>
      have ht : ∀ i ∈ ls, Rates.Legal i := fun i hi => ha i (by simp [hi])
      have h := funext fun a => funext (ih ht k a)
      have he : plain (l::ls) y = plain [l] (plain ls y) := plain_append [l] ls y
      rw [List.length_cons, Nat.succ_add, he, Nat.succ_sub_succ_eq_sub]
      exact (kernel_step l (ha l (by simp)).1 (ls++B) k (ls.length+n) (plain ls y)
        z b w).trans (congrArg (fun f => l.node f b w) h)

theorem average_block {P Q : List Levels} (hv : Valid (P++Q))
    {n : ℕ} {z : Tape} (hn : av n (weight Q) z = 1) (k : ℕ) (b : Bool)
    (w : Sample (P.flatten++Q.flatten)) :
    kernel (P.flatten++Q.flatten) k (P.flatten.length+n) (weight (P++Q)) z b w =
      limited P.flatten Q.flatten k
        (kernel Q.flatten (k-P.flatten.length) n (weight Q) z) b w := by
  have ht : Valid P := fun B hB => hv B (List.mem_append_left _ hB)
  refine Eq.trans ?_ (marginal (valid_legal ht) _ k n (weight Q) z hn b w)
  exact flatten hv hn _ (stops_run P.flatten Q.flatten k b w)

end CDS.Pulse.Roll

end

end Part

/- Pulse.Rates.Absorb -/
section Part

/-!
# Absorbing the logarithmic implementation costs

Only the strict inequality between the raw and target exponents matters.
This version works for every address length and both message widths.
-/



namespace CDS.Pulse.Rates

/-- Every positive margin in the exponent absorbs any fixed power of
the binary address logarithm, uniformly in the input length. -/
theorem absorb {u v : ℝ} (hu : u < v) (C k : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ,
      C * (n + 1 : ℝ) ^ u * (Nat.log 2 (n+2) : ℝ)^k ≤ D * (n + 1 : ℝ) ^ v := by
  let δ := (v - u) / (k + 1 : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hu) (by positivity)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := (2:ℝ)^δ / (δ * Real.log 2)
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨D,hD⟩ := exists_nat_gt ((C:ℝ) * A^k)
  refine ⟨D, fun n => ?_⟩
  have hn : (1:ℝ) ≤ n+1 := by simp
  have hlog : (Nat.log 2 (n+2) : ℝ) ≤ A * (n + 1 : ℝ)^δ := by
    have hc : (2:ℝ)^(Nat.log 2 (n+2)) ≤ 2 * (n + 1 : ℝ) := by
      exact_mod_cast ((Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)).trans
        (by omega : n + 2 ≤ 2 * (n+1)))
    have hd := Real.rpow_le_rpow (by positivity) hc hδ.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hd
    have he := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos (by positivity : 0 < (2:ℝ)^(Nat.log 2 (n+2))) δ)
    rw [Real.log_rpow (by positivity), Real.log_pow] at he
    unfold A
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [he, hd]
  have hk : u + δ * (k : ℝ) ≤ v := by
    have hh : δ * (k + 1 : ℝ) = v-u := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hδ]
  calc
    _ ≤ (C : ℝ) * (n+1:ℝ)^u * (A * (n+1:ℝ)^δ)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog _) (by positivity)
    _ = (C:ℝ) * A^k * (n+1:ℝ) ^ (u + δ * (k:ℝ)) := by
      rw [mul_pow, Real.rpow_add (by positivity), Real.rpow_mul_natCast (by positivity)]
      ring
    _ ≤ _ := mul_le_mul hD.le (Real.rpow_le_rpow_of_exponent_le hn hk)
      (by positivity) (by positivity)

end CDS.Pulse.Rates

end Part

/- Pulse.Rates.TrialCost -/
section Part

/-!
# Size of the independent trial family

For h scale units the reciprocal probability factor is
2^((1 + D/K) times the number of levels). Rounding h up to a whole
unit costs at most one fixed period. All input lengths use the same
multiplicative constant.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent Real

def factor (h : ℕ) : ℝ := (2:ℝ)^((1+D/K) * (levels h).length)

theorem factor_inv (h : ℕ) : (factor h)⁻¹ = V (prefixLevels h) * (ρ (tailLevels h))^2 := by
  rw [trial_rate, factor, Real.rpow_neg (by norm_num)]

theorem factor_pos (h : ℕ) : 0 < factor h := Real.rpow_pos_of_pos (by norm_num) _

theorem factor_lower (h : ℕ) : (2:ℝ)^(levels h).length ≤ factor h := by
  rw [← Real.rpow_natCast, factor]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact le_mul_of_one_le_left (by positivity) trial_exponent.1.le

/-- Fixed overhead from taking whole periods. -/
def padding : ℝ := (2:ℝ)^(1.287910346 * (period:ℝ))

theorem padding_pos : 0 < padding := Real.rpow_pos_of_pos (by norm_num) _
theorem padding_one : 1 ≤ padding :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem factor_upper (n : ℕ) :
    factor (copies n) ≤ padding * (n+1:ℝ) ^ (1.287910346:ℝ) := by
  have hc : (2:ℝ)^(Nat.log 2 (n+1)) ≤ n+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hl : ((levels (copies n)).length:ℝ) ≤ (Nat.log 2 (n+1):ℝ) + period := by
    exact_mod_cast (length_bounds n).2
  calc
    _ ≤ (2:ℝ)^(1.287910346 * ((Nat.log 2 (n+1):ℝ) + period)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul trial_exponent.2.le hl (by positivity) (by norm_num))
    _ = padding * ((2:ℝ)^(Nat.log 2 (n+1)))^(1.287910346:ℝ) := by
      rw [padding, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc (by norm_num))
      padding_pos.le

theorem lower_trials {h T : ℕ} (ht : 1 ≤ (T:ℝ) * V (prefixLevels h) * (ρ (tailLevels h))^2) :
    2 ^ (levels h).length ≤ T := by
  rw [mul_assoc, ← factor_inv, ← div_eq_mul_inv, one_le_div (factor_pos _)] at ht
  exact_mod_cast (factor_lower h).trans ht

/-- One constant bounds the dyadic pulse width and the trial count. -/
theorem implementation {C : ℝ} (hc : 1 ≤ C) :
    ∃ A : ℕ, period ≤ A ∧ ∀ n b T : ℕ,
      let h := copies n
      (T:ℝ) * V (prefixLevels h) * (ρ (tailLevels h))^2 ≤
        C * ((prefixLevels h).length + 1:ℝ) →
      (b:ℝ) ≤ C * ((prefixLevels h).length + (tailLevels h).length + 1:ℝ) →
      b ≤ A * Nat.log 2 (n+2) ∧
      (T:ℝ) ≤ A * (n+1:ℝ)^(1.287910346:ℝ) * (Nat.log 2 (n+2):ℝ) := by
  let L : ℝ := C * (period+2:ℝ)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (L * padding)
  let A' := A + period
  have ha : L * padding ≤ A' := hA.le.trans (by unfold A'; simp)
  have ha' := (le_mul_of_one_le_right hL.le padding_one).trans ha
  refine ⟨A', Nat.le_add_left _ _, ?_⟩
  intro n b T h ht hb
  have hl : ((prefixLevels h).length:ℝ) + (tailLevels h).length + 1 ≤
      (period+2:ℝ) * (Nat.log 2 (n+2):ℝ) := by
    have hh := length_log n
    rw [levels_eq,List.length_append] at hh
    exact_mod_cast hh
  have hu : C * ((prefixLevels h).length + (tailLevels h).length + 1:ℝ) ≤
      L * (Nat.log 2 (n+2):ℝ) := by
    unfold L
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hC.le
  refine ⟨?_, ?_⟩
  · have hh := (hb.trans hu).trans (mul_le_mul_of_nonneg_right ha'
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2))))
    exact_mod_cast hh
  rw [mul_assoc, ← factor_inv, ← div_eq_mul_inv, div_le_iff₀ (factor_pos _)] at ht
  have hp := (mul_le_mul_of_nonneg_left
    (show ((prefixLevels h).length:ℝ) + 1 ≤
      (prefixLevels h).length + (tailLevels h).length + 1 by simp)
    hC.le).trans hu
  calc
    _ ≤ _ := ht
    _ ≤ L * (Nat.log 2 (n+2):ℝ) * (padding * (n+1:ℝ)^(1.287910346:ℝ)) :=
      mul_le_mul hp (factor_upper n) (factor_pos _).le (mul_nonneg hL.le (Nat.cast_nonneg _))
    _ = L * padding * (n+1:ℝ)^(1.287910346:ℝ) * (Nat.log 2 (n+2):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity))
      (by positivity)

/-- Trial counts multiplied by any fixed power of the logarithm have
ordinary exponent 1.28791035. Multiplying by n or n² gives the two budgets
2.28791035 and 3.28791035. -/
theorem absorb_trial_cost (C k : ℕ) (u : ℝ) :
    ∃ A : ℕ, ∀ n : ℕ,
      C * (n + 1 : ℝ) ^ (u+1.287910346) * (Nat.log 2 (n+2) : ℝ)^k ≤
        A * (n + 1 : ℝ) ^ (u+1.28791035) :=
  absorb (by linarith) C k

end CDS.Pulse.Rates

end

end Part

/- Pulse.Independent.Periods -/
section Part

/-!
# Uniform tail bounds for two periodic phases

The multiplier on a single level may exceed one. It suffices that the
product over each period be strictly below one, separately for the
inverse and variance recursions.
-/



noncomputable section

namespace CDS.Pulse.Independent

def invFactor (l : Level) := l.Q / l.c
def varFactor (l : Level) := 2 * l.Q * l.c^2

theorem invFactor_pos (l : Level) : 0 < invFactor l := div_pos l.Q_pos l.c_pos

theorem varFactor_pos (l : Level) : 0 < varFactor l :=
  mul_pos (mul_pos (by norm_num) l.Q_pos) (sq_pos_of_pos l.c_pos)

theorem invFactor_eq (l : Level) : invFactor l = 2 * l.Q^2 / l.q := by
  unfold invFactor Level.c
  have := l.Q_pos
  have := l.hq
  field_simp

theorem varFactor_eq (l : Level) : varFactor l = l.q^2 / (2 * l.Q) := by
  unfold varFactor Level.c
  have := l.Q_pos
  field_simp

theorem inverse_append (ls tail : List Level) :
    inverse (ls ++ tail) = inverse ls + (ls.map invFactor).prod * (inverse tail - 1) := by
  induction ls with
  | nil => simp [inverse]
  | cons l ls ih =>
    rw [List.cons_append, inverse, inverse, ih, List.map_cons, List.prod_cons, invFactor]
    ring

theorem variance_append (ls tail : List Level) :
    variance (ls ++ tail) = variance ls + (ls.map varFactor).prod * (variance tail - 1) := by
  induction ls with
  | nil => simp [variance]
  | cons l ls ih =>
    rw [List.cons_append, variance, variance, ih, List.map_cons, List.prod_cons, varFactor]
    ring

theorem periodic_bound (W : List Level → ℝ) (d : Level → ℝ) (hd : ∀ l, 0 < d l)
    (hW : ∀ ls tail, W (ls ++ tail) = W ls + (ls.map d).prod * (W tail - 1))
    (α : List Level) (ha : (α.map d).prod < 1)
    {C : ℝ} (hc : W α / (1 - (α.map d).prod) ≤ C)
    (m : ℕ) {tail : List Level} (ht : W tail ≤ C) :
    W ((List.replicate m α).flatten ++ tail) ≤ C := by
  have hd' : 0 < (α.map d).prod := List.prod_pos fun _ hy => by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hy
    exact hd l
  have hc' := (div_le_iff₀ (sub_pos.mpr ha)).mp hc
  induction m with
  | zero => simpa using ht
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, hW]
    linarith [mul_le_mul_of_nonneg_left ih hd'.le]

theorem periodic_pair (W : List Level → ℝ) (d : Level → ℝ) (hd : ∀ l, 0 < d l)
    (hW : ∀ ls tail, W (ls ++ tail) = W ls + (ls.map d).prod * (W tail - 1))
    (α β : List Level) (ha : (α.map d).prod < 1) (hb : (β.map d).prod < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ,
      W ((List.replicate m α).flatten ++ (List.replicate n β).flatten) ≤ C := by
  let a := W α / (1 - (α.map d).prod)
  let b := W β / (1 - (β.map d).prod)
  let C := max (max 1 (W [])) (max a b)
  refine ⟨C, le_max_of_le_left (le_max_left _ _), fun m n => ?_⟩
  have h₀ : W [] ≤ C := le_max_of_le_left (le_max_right _ _)
  have h₁ : a ≤ C := le_max_of_le_right (le_max_left _ _)
  have h₂ : b ≤ C := le_max_of_le_right (le_max_right _ _)
  refine periodic_bound W d hd hW α ha h₁ m ?_
  simpa only [List.append_nil] using periodic_bound W d hd hW β hb h₂ n h₀

theorem periodic_tail (α β : List Level)
    (ha : (α.map fun l => l.Q / l.c).prod < 1)
    (hb : (β.map fun l => l.Q / l.c).prod < 1)
    (ha' : (α.map fun l => 2 * l.Q * l.c^2).prod < 1)
    (hb' : (β.map fun l => 2 * l.Q * l.c^2).prod < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ,
      let tail := (List.replicate m α).flatten ++ (List.replicate n β).flatten
      inverse tail ≤ C ∧ variance tail ≤ C := by
  obtain ⟨a,hac,hal⟩ := periodic_pair inverse invFactor invFactor_pos inverse_append α β ha hb
  obtain ⟨b,_,hbl⟩ := periodic_pair variance varFactor varFactor_pos variance_append α β ha' hb'
  exact ⟨max a b, hac.trans (le_max_left _ _), fun m n =>
    ⟨(hal m n).trans (le_max_left _ _), (hbl m n).trans (le_max_right _ _)⟩⟩

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Hit -/
section Part

/-!
# Exact hit probability on true inputs

For an ordinary continuation the reader follows the true label with
probability `q/2`. A pulse instead leaves the field uniform, so that
the chance of following some label is `Q`. These factors need not agree.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

def test (b : Bool) : ℝ := if b then 1 else 0

theorem Level.hit_uniform (l : Level) {A : Type} [Fintype A] [Nonempty A] (g : A → Bool) :
    (𝔼 w, test (l.read g w)) = l.Q * (𝔼 a, test (g a)) := by
  rw [l.avg]
  simp only [read, show test false = 0 by rfl, Fintype.expect_const, zero_add]
  have e (i : l.Label) := Tree.avg_coord i (fun a => test (g a))
  simp only [e, sum_const, card_univ, Label, Fintype.card_fin, nsmul_eq_mul, Q]
  ring

theorem Level.hit_ordinary (l : Level) {A : Type} [Fintype A] [Nonempty A]
    (f : Bool → A → ℝ) (g : A → Bool) :
    (𝔼 w, l.node f true w * test (l.read g w)) =
      l.v * (𝔼 a, f true a * test (g a)) := by
  rw [l.avg]
  simp only [read, show test false = 0 by rfl, mul_zero, Fintype.expect_const, zero_add,
    node, mul_assoc, ← mul_expect]
  have e (i : l.Label) := Tree.avg_coord i (fun a => f true a * test (g a))
  simp only [e, sum_const, card_univ, Label, Fintype.card_fin, nsmul_eq_mul]
  rw [← l.Q_c, Q]
  ring

theorem hit_uniform (tail : List Level) :
    (𝔼 x, test (hit tail x)) = ρ tail / 2 := by
  induction tail with
  | nil =>
    change (𝔼 x, test x) = 1 / 2
    rw [avg_bool]
    norm_num [test]
  | cons l ls ih =>
    rw [ρ_cons]
    exact (l.hit_uniform (hit ls)).trans (by rw [ih]; ring)

theorem hit_ordinary (ls : List Level) :
    (𝔼 x, density ls true x * test (hit ls x)) = 0 := by
  induction ls with
  | nil =>
    change (𝔼 x, terminal true x * test x) = 0
    rw [avg_bool]
    norm_num [terminal, test]
  | cons l ls ih =>
    exact (l.hit_ordinary (density ls) (hit ls)).trans (by rw [ih,mul_zero])

theorem hit_active (pre tail : List Level) (u : ℝ) :
    (𝔼 x, active pre tail u true x * test (hit (pre ++ tail) x)) =
      V pre * u * ρ tail / 2 := by
  induction pre with
  | nil =>
    change (𝔼 x, ((1 - u) * density tail true x + u) * test (hit tail x)) =
      1 * u * ρ tail / 2
    simp only [add_mul, mul_assoc, expect_add_distrib, ← mul_expect, hit_ordinary, hit_uniform]
    ring
  | cons l ls ih =>
    rw [V_cons]
    exact (l.hit_ordinary (active ls tail u) (hit (ls ++ tail))).trans (by rw [ih]; ring)

theorem single_hit (pre tail : List Level) (γ u : ℝ) (s : Bool) :
    (𝔼 w, single pre tail γ u s true w * test (accepts (pre ++ tail) w)) =
      if s then signal pre tail γ u else 0 := by
  rw [Tree.avg_prod, avg_bool]
  cases s <;>
    simp only [single, enter, accepts, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ite_false, ite_true, show test false = 0 by rfl,
      mul_zero, Fintype.expect_const, mul_assoc, ← mul_expect,
      hit_ordinary, hit_active, signal] <;> ring

variable {A : Type} [Fintype A]

theorem miss_avg (f : A → ℝ) (g : A → Bool) (T : ℕ) :
    (𝔼 w : Fin T → A, (∏ i, f (w i)) *
      (if (∃ i, g (w i) = true) then 0 else 1)) =
    ((𝔼 a, f a) - (𝔼 a, f a * test (g a))) ^ T := by
  have he (w : Fin T → A) :
      (∏ i, f (w i)) * (if (∃ i, g (w i) = true) then 0 else 1) =
        ∏ i, (f (w i) - f (w i) * test (g (w i))) := by
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      rw [mul_zero, prod_eq_zero (mem_univ i) (by simp [test,hi])]
    · rename_i h
      push Not at h
      simp [test, h]
  simp_rw [he, Tree.avg_pi (fun (_ : Fin T) a => f a - f a * test (g a)),
    expect_sub_distrib, prod_const, card_univ, Fintype.card_fin]

theorem no_false_positive (pre tail : List Level) (γ u : ℝ) (T : ℕ) :
    (𝔼 w : Fin T → Full (pre ++ tail),
      (∏ i, single pre tail γ u false true (w i)) *
      (if (decide (∃ i, accepts (pre ++ tail) (w i) = true)) = false then 0 else 1)) = 0 := by
  let f := single pre tail γ u false true
  let g := accepts (pre ++ tail)
  have he (w : Fin T → Full (pre ++ tail)) :
      (∏ i, f (w i)) * (if decide (∃ i, g (w i) = true) = false then 0 else 1) =
        (∏ i, f (w i)) - (∏ i, f (w i)) * (if (∃ i, g (w i) = true) then 0 else 1) := by
    by_cases hw : ∃ i, g (w i) = true <;> simp [hw]
  refine (Tree.avg_congr he).trans ?_
  rw [expect_sub_distrib, miss_avg, Tree.avg_pi (fun (_ : Fin T) => f)]
  simp [f,g,single_mean,single_hit]

theorem miss_rate (pre tail : List Level) (γ u : ℝ) (T : ℕ) :
    (𝔼 w : Fin T → Full (pre ++ tail),
      (∏ i, single pre tail γ u true true (w i)) *
      (if (decide (∃ i, accepts (pre ++ tail) (w i) = true)) = true then 0 else 1)) =
      (1 - signal pre tail γ u)^T := by
  simp only [decide_eq_true_eq, miss_avg, single_mean, single_hit, ite_true]

theorem signal_le_one (pre tail : List Level) {γ u : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : signal pre tail γ u ≤ 1 := by
  have he := single_hit pre tail γ u true
  rw [if_pos rfl] at he
  rw [← he]
  refine (Tree.avg_le (g := single pre tail γ u true true) (fun w => ?_)).trans_eq
    (single_mean _ _ _ _ _ _)
  have := single_nonneg pre tail hg hg' hu hu' true true w
  unfold test
  split <;> simp [this]

theorem miss_exp {p : ℝ} (hp : p ≤ 1) (T : ℕ) :
    (1 - p)^T ≤ Real.exp (-(T * p)) := by
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith [Real.add_one_le_exp (-p)]) _

theorem correct {pre tail : List Level} {γ u : ℝ} {T : ℕ}
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : 10000 ≤ T * signal pre tail γ u) : Correct pre tail γ u T := by
  intro s
  cases s
  · rw [no_false_positive]
    norm_num
  · rw [miss_rate]
    refine (miss_exp (signal_le_one pre tail hg hg' hu hu') T).trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [Real.add_one_le_exp (T * signal pre tail γ u)])

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Tail -/
section Part

/-!
# Ordinary tail moments

We bound the variance directly, retaining the exact additive cost of the
different means at zero and nonzero syndromes. The cross terms vanish only
after averaging the visible independent child shifts. For inverse moments
we use the stop contribution at zero before taking any averages.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

variable {A : Type} [Fintype A] [Nonempty A]

theorem affine_sq (f : A → ℝ) (hf : (𝔼 a, f a) = 0) (a b : ℝ) :
    (𝔼 x, (a + b * f x)^2) = a^2 + b^2 * (𝔼 x, f x ^ 2) := by
  simp only [add_sq, mul_pow, expect_add_distrib, Fintype.expect_const,
    ← mul_expect, hf, mul_zero, add_zero]

theorem affine_sum_sq {I : Type} [Fintype I] [DecidableEq I]
    (f : A → ℝ) (hf : (𝔼 a, f a) = 0) (a b : ℝ) :
    (𝔼 z : I → A, (a + b * ∑ i, f (z i))^2) =
      a^2 + b^2 * ((Fintype.card I : ℝ) * (𝔼 x, f x ^ 2)) := by
  have h : (𝔼 z : I → A, ∑ i, f (z i)) = 0 := by
    simp only [expect_sum_comm, Tree.avg_coord, hf, sum_const_zero]
  rw [affine_sq (fun z : I → A => ∑ i, f (z i)) h, mean_sum_sq f hf]

namespace Level

variable (l : Level) {f : Bool → A → ℝ}

theorem variance_zero (hf : ∀ h, (𝔼 a, f h a) = 1) (h : Bool) :
    (𝔼 z, (1 - l.node f h (none, z))^2) =
      (l.r * (1 - l.c))^2 + l.c^2 * (l.r * (𝔼 a, (1 - f (!h) a)^2)) := by
  have hmean : (𝔼 a, (1 - f (!h) a)) = 0 := by
    rw [expect_sub_distrib, Fintype.expect_const, hf, sub_self]
  have e (z : l.Label → A) :
      1 - l.node f h (none, z) =
        -(l.r * (1 - l.c)) + l.c * ∑ j, (1 - f (!h) (z j)) := by
    simp only [node, sum_sub_distrib, sum_const, card_univ, Label, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith [l.center]
  simp_rw [e]
  simpa only [Label, Fintype.card_fin, neg_sq] using
    affine_sum_sq (I := l.Label) (fun a => 1 - f (!h) a) hmean (-(l.r * (1 - l.c))) l.c

theorem variance_some (hf : ∀ h, (𝔼 a, f h a) = 1) (h : Bool) (i : l.Label) :
    (𝔼 z, (1 - l.node f h (some i, z))^2) =
      (1 - l.c)^2 + l.c^2 * (𝔼 a, (1 - f h a)^2) := by
  have hmean : (𝔼 a, (1 - f h a)) = 0 := by
    rw [expect_sub_distrib, Fintype.expect_const, hf, sub_self]
  have e (z : l.Label → A) :
      1 - l.node f h (some i, z) = 1 - l.c + l.c * (1 - f h (z i)) := by
    simp only [node]
    ring
  simp_rw [e]
  exact (Tree.avg_coord i (fun x => (1 - l.c + l.c * (1 - f h x))^2)).trans
    (affine_sq (fun x => 1 - f h x) hmean _ _)

theorem variance_step (hf : ∀ h, (𝔼 a, f h a) = 1) {D : ℝ}
    (hd : ∀ h, (𝔼 x, (1 - f h x)^2) ≤ D) (h : Bool) :
    (𝔼 w, (1 - l.node f h w)^2) ≤ l.r * (1 - l.c)^2 + (2 * l.Q * l.c^2) * D := by
  have h₀ : (𝔼 z, (1 - l.node f h (none, z))^2) ≤
      (l.r * (1 - l.c))^2 + l.c^2 * (l.r * D) := by
    rw [l.variance_zero hf]
    gcongr
    exact hd _
  have h₁ (i : l.Label) : (𝔼 z, (1 - l.node f h (some i, z))^2) ≤
      (1 - l.c)^2 + l.c^2 * D := by
    rw [l.variance_some hf]
    gcongr
    exact hd _
  refine (l.avg_le h₀ h₁).trans_eq ?_
  have hp := l.M_pos
  unfold Q
  field_simp
  unfold M
  ring

theorem inverse_step (hf : ∀ h a, 0 ≤ f h a) :
    (𝔼 w, 1 / l.node f false w) ≤
      1 / (l.M * l.stop) + (l.Q / l.c) * (𝔼 a, 1 / f false a) := by
  have h₀ : (𝔼 z, 1 / l.node f false (none, z)) ≤ 1 / l.stop := by
    refine expect_le univ_nonempty (fun z _ => ?_)
    refine one_div_le_one_div_of_le l.stop_pos ?_
    exact le_add_of_nonneg_right
      (mul_nonneg l.c_pos.le (sum_nonneg fun _ _ => hf _ _))
  have h₁ (i : l.Label) : (𝔼 z, 1 / l.node f false (some i, z)) ≤
      (1 / l.c) * (𝔼 a, 1 / f false a) := by
    refine le_of_eq ?_
    refine (Tree.avg_coord i (fun x => 1 / (l.c * f false x))).trans ?_
    rw [mul_expect]
    apply Tree.avg_congr
    intro x
    rw [div_mul_div_comm, one_mul]
  refine (l.avg_le h₀ h₁).trans_eq ?_
  unfold Q
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Level

theorem variance_bound (tail : List Level) (h : Bool) :
    (𝔼 x, (1 - density tail h x)^2) ≤ variance tail := by
  induction tail generalizing h with
  | nil =>
    change (𝔼 x, (1 - terminal h x)^2) ≤ 1
    rw [avg_bool]
    cases h <;> norm_num [terminal]
  | cons l ls ih => exact l.variance_step (density_mean ls) ih h

theorem inverse_bound (tail : List Level) :
    (𝔼 x, 1 / density tail false x) ≤ inverse tail := by
  induction tail with
  | nil =>
    change (𝔼 _ : Bool, (1 : ℝ) / 1) ≤ 1
    simp
  | cons l ls ih =>
    refine (l.inverse_step (density_nonneg ls)).trans ?_
    rw [inverse]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih
      (div_pos l.Q_pos l.c_pos).le)

theorem tail_change (tail : List Level) :
    (𝔼 x, (1 - density tail false x)^2 / density tail false x) ≤ inverse tail - 1 := by
  have he (x : Sample tail) :
      (1 - density tail false x)^2 / density tail false x =
        1 / density tail false x - 2 + density tail false x := by
    have := density_pos tail x
    field_simp
    ring
  simp_rw [he, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, density_mean]
  linarith [inverse_bound tail]

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Prefix -/
section Part

/-!
# Transport of centered changes through the prefix

Before the first zero the inverse density cancels one factor of the
ordinary continuation coefficient. At zero we use the stop contribution,
then propagate the unweighted square. The two propagation factors agree
when the ordinary continuation probability equals the nonzero fraction.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

variable {A : Type} [Fintype A] [Nonempty A]

namespace Level

variable (l : Level) {f g : Bool → A → ℝ}

theorem diff_zero (hf : ∀ h, (𝔼 x, f h x) = 1) (hg : ∀ h, (𝔼 x, g h x) = 1)
    (h : Bool) :
    (𝔼 z, (l.node f h (none, z) - l.node g h (none, z))^2) =
      l.c^2 * (l.r * (𝔼 a, (f (!h) a - g (!h) a)^2)) := by
  have hc : (𝔼 x, (f (!h) x - g (!h) x)) = 0 := by
    rw [expect_sub_distrib, hf, hg, sub_self]
  have e (z : l.Label → A) :
      l.node f h (none, z) - l.node g h (none, z) =
        l.c * ∑ j, (f (!h) (z j) - g (!h) (z j)) := by
    simp only [node, sum_sub_distrib]
    ring
  simp_rw [e, mul_pow, ← mul_expect]
  rw [mean_sum_sq (fun a => f (!h) a - g (!h) a) hc, Fintype.card_fin]

theorem diff_some (h : Bool) (i : l.Label) :
    (𝔼 z, (l.node f h (some i, z) - l.node g h (some i, z))^2) =
      l.c^2 * (𝔼 a, (f h a - g h a)^2) := by
  simp only [node, ← mul_sub, mul_pow, ← mul_expect]
  rw [Tree.avg_coord i (fun x => (f h x - g h x)^2)]

theorem diff_sq (hf : ∀ h, (𝔼 x, f h x) = 1) (hg : ∀ h, (𝔼 x, g h x) = 1)
    {D : ℝ} (hd : ∀ h, (𝔼 x, (f h x - g h x)^2) ≤ D) (h : Bool) :
    (𝔼 w, (l.node f h w - l.node g h w)^2) ≤ (2 * l.Q * l.c^2) * D := by
  have h₀ : (𝔼 z, (l.node f h (none, z) - l.node g h (none, z))^2) ≤
      l.c^2 * (l.r * D) := by
    rw [l.diff_zero hf hg]
    gcongr
    exact hd _
  have h₁ (i : l.Label) :
      (𝔼 z, (l.node f h (some i, z) - l.node g h (some i, z))^2) ≤ l.c^2 * D := by
    rw [l.diff_some]
    gcongr
    exact hd _
  refine (l.avg_le h₀ h₁).trans_eq ?_
  unfold Q
  ring

theorem weighted_zero (hf : ∀ h, (𝔼 x, f h x) = 1) (hg : ∀ h, (𝔼 x, g h x) = 1)
    (hn : ∀ h a, 0 ≤ g h a) (h : Bool) :
    (𝔼 z, (l.node f h (none, z) - l.node g h (none, z))^2 / l.node g h (none, z)) ≤
      l.c^2 * (l.r * (𝔼 a, (f (!h) a - g (!h) a)^2)) / l.stop := by
  rw [← l.diff_zero hf hg, ← Tree.avg_div_const]
  refine Tree.avg_le fun z => div_le_div_of_nonneg_left (sq_nonneg _) l.stop_pos ?_
  exact le_add_of_nonneg_right
    (mul_nonneg l.c_pos.le (sum_nonneg fun _ _ => hn _ _))

theorem weighted_some (h : Bool) (i : l.Label) :
    (𝔼 z, (l.node f h (some i, z) - l.node g h (some i, z))^2 / l.node g h (some i, z)) =
      l.c * (𝔼 a, (f h a - g h a)^2 / g h a) := by
  rw [← Tree.avg_coord i (fun a => (f h a - g h a)^2 / g h a), mul_expect]
  refine Tree.avg_congr fun z => ?_
  simp only [node, ← mul_sub, mul_pow, div_eq_mul_inv, mul_inv]
  have := l.c_pos
  field_simp

theorem weighted_step (hf : ∀ h, (𝔼 x, f h x) = 1) (hg : ∀ h, (𝔼 x, g h x) = 1)
    (hn : ∀ h a, 0 ≤ g h a) (h : Bool) :
    (𝔼 w, (l.node f h w - l.node g h w)^2 / l.node g h w) ≤
      l.v * (𝔼 a, (f h a - g h a)^2 / g h a) +
      l.Q * l.c^2 / l.stop * (𝔼 a, (f (!h) a - g (!h) a)^2) := by
  refine (l.avg_le (l.weighted_zero hf hg hn h)
    (fun i => (l.weighted_some (f := f) (g := g) h i).le)).trans_eq ?_
  rw [← l.Q_c, Q]
  ring

theorem balanced_sq (hb : l.q = l.Q) : 2 * l.Q * l.c^2 = l.v := by
  rw [l.balanced_c hb, v, hb]
  ring

theorem balanced_price (hb : l.q = l.Q) : l.Q * l.c^2 / l.stop = l.v / 2 := by
  rw [l.balanced_c hb, l.balanced_stop hb, v, hb]
  ring

end Level

variable {pre : List Level}

theorem unweighted (hb : Balanced pre) (tail : List Level) (u : ℝ) (h : Bool) :
    (𝔼 x, (active pre tail u h x - density (pre ++ tail) h x)^2) ≤
      u^2 * V pre * variance tail := by
  induction pre generalizing h with
  | nil =>
    change (𝔼 x, ((1 - u) * density tail h x + u - density tail h x)^2) ≤
      u^2 * 1 * variance tail
    have e (a : ℝ) : (1 - u) * a + u - a = u * (1 - a) := by ring
    simp only [e, mul_pow, ← mul_expect, mul_one]
    exact mul_le_mul_of_nonneg_left (variance_bound tail h) (sq_nonneg _)
  | cons l ls ih =>
    obtain ⟨hl,hs⟩ := hb.cons
    refine (l.diff_sq (active_mean ls tail u) (density_mean (ls ++ tail)) (ih hs) h).trans_eq ?_
    rw [l.balanced_sq hl, V_cons]
    ring

theorem weighted (hb : Balanced pre) (tail : List Level) (u : ℝ) :
    (𝔼 x, (active pre tail u false x - density (pre ++ tail) false x)^2 /
      density (pre ++ tail) false x) ≤
      u^2 * V pre * (inverse tail - 1 + pre.length / 2 * variance tail) := by
  induction pre with
  | nil =>
    change (𝔼 x, ((1 - u) * density tail false x + u - density tail false x)^2 /
      density tail false x) ≤ u^2 * 1 * (inverse tail - 1 + ((0 : ℕ) : ℝ) / 2 * variance tail)
    have e (a : ℝ) : (1 - u) * a + u - a = u * (1 - a) := by ring
    simp only [e, mul_pow, mul_div_assoc, ← mul_expect, mul_one, Nat.cast_zero, zero_div,
      zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (tail_change tail) (sq_nonneg _)
  | cons l ls ih =>
    obtain ⟨hl,hs⟩ := hb.cons
    refine (l.weighted_step (active_mean ls tail u) (density_mean (ls ++ tail))
      (density_nonneg (ls ++ tail)) false).trans ?_
    rw [l.balanced_price hl]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hs) l.v_pos.le)
      (mul_le_mul_of_nonneg_left (unweighted hs tail u (!false)) (half_pos l.v_pos).le)).trans_eq ?_
    rw [V_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Privacy -/
section Part

/-!
# Privacy of independent trials

The false-input ordinary density is positive on the whole reference space.
Its inverse moment at a leading match distinguishes the two secrets. At a
mismatch the rejection floor suffices. We tensorize the second likelihood
moment exactly and use Cauchy–Schwarz once, on the full product transcript.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

variable {A : Type} [Fintype A]

def chi (f g : A → ℝ) : ℝ := 𝔼 x, (f x - g x)^2 / g x

theorem leading {f g : Bool → A → ℝ} (hn : ∀ h a, 0 ≤ g h a)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/2) :
    chi (enter γ f false) (enter γ g false) ≤
      (γ * (𝔼 x, (f true x - g true x)^2) + γ * chi (f false) (g false)) / 2 := by
  unfold chi
  rw [Tree.avg_prod, avg_bool]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
  · rw [mul_expect]
    refine Tree.avg_le fun x => ?_
    simp only [enter, Bool.false_eq_true, ite_false, Bool.not_false]
    have h : γ ≤ 2 * (1 - γ) + γ * g true x := by
      linarith [mul_nonneg hg.le (hn true x)]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) hg h).trans_eq ?_
    field_simp
    ring
  · rw [mul_expect]
    refine le_of_eq (Tree.avg_congr fun x => ?_)
    simp only [enter, ite_true, ← mul_sub, mul_pow, div_eq_mul_inv, mul_inv]
    field_simp

theorem price_bound {pre : List Level} (hb : Balanced pre) (tail : List Level)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/2) (u : ℝ) :
    chi (single pre tail γ u true false) (single pre tail γ u false false) ≤
      price pre tail γ u := by
  refine (leading (f := active pre tail u) (density_nonneg (pre ++ tail)) hg hg').trans ?_
  refine (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (unweighted hb tail u true) hg.le)
      (mul_le_mul_of_nonneg_left (weighted hb tail u) hg.le)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  unfold price
  have hp := V_pos pre
  have hi := inverse_pos tail
  have hv := variance_pos tail
  have h : 0 ≤ γ * u^2 * V pre *
      (inverse tail + 1 + (3 * pre.length / 2 + 1 : ℝ) * variance tail) := by positivity
  linarith

theorem chi_nonneg (f g : A → ℝ) (hg : ∀ x, 0 < g x) : 0 ≤ chi f g :=
  Tree.avg_nonneg (fun x => div_nonneg (sq_nonneg _) (hg x).le)

theorem chi_mean {f g : A → ℝ} (hf : (𝔼 a, f a) = 1) (hg : (𝔼 a, g a) = 1)
    (hp : ∀ a, 0 < g a) : 1 + chi f g = 𝔼 a, (f a)^2 / g a := by
  have he (a : A) : (f a - g a)^2 / g a = (f a)^2 / g a - 2 * f a + g a := by
    have := hp a
    field_simp
    ring
  unfold chi
  simp_rw [he, expect_add_distrib, expect_sub_distrib, ← mul_expect, hf, hg]
  ring

theorem chi_product {f g : A → ℝ} (hf : (𝔼 a, f a) = 1) (hg : (𝔼 a, g a) = 1)
    (hp : ∀ a, 0 < g a) (T : ℕ) :
    1 + chi (fun w : Fin T → A => ∏ i, f (w i)) (fun w => ∏ i, g (w i)) =
      (1 + chi f g)^T := by
  have hF : (𝔼 w : Fin T → A, ∏ i, f (w i)) = 1 := by
    rw [Tree.avg_pi (fun (_ : Fin T) => f)]
    simp [hf]
  have hG : (𝔼 w : Fin T → A, ∏ i, g (w i)) = 1 := by
    rw [Tree.avg_pi (fun (_ : Fin T) => g)]
    simp [hg]
  rw [chi_mean hF hG (fun w => prod_pos fun _ _ => hp _), chi_mean hf hg hp]
  simp only [← prod_pow, ← prod_div_distrib]
  rw [Tree.avg_pi (fun (_ : Fin T) a => f a ^ 2 / g a), prod_const,
    card_univ, Fintype.card_fin]

variable [Nonempty A]

theorem l1_sq {f g : A → ℝ} (hg : (𝔼 a, g a) = 1) (hp : ∀ a, 0 < g a) :
    (𝔼 a, |g a - f a|)^2 ≤ chi f g := by
  have h := Tree.avg_sq_div (fun a => |g a - f a|) g (fun a => (hp a).le)
    (fun a he => False.elim ((hp a).ne' he))
  simp only [hg, div_one, sq_abs, sub_sq_comm (g _) (f _)] at h
  exact h

/-- Bernoulli's inequality on `1-p` controls the reciprocal of the tiny
positive change in the product second moment. -/
theorem small_product {p : ℝ} {T : ℕ} (h : 0 ≤ p) (hT : (T : ℝ) * p ≤ 1/100000000) :
    (1 + p)^T ≤ 1 + (1/5000 : ℝ)^2 := by
  by_cases ht : T = 0
  · subst T; norm_num
  have hp : p ≤ 1 := by
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    nlinarith
  have hleft : 1 - (T : ℝ) * p ≤ (1 - p)^T := by
    simpa only [mul_neg, sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -p) T
  have hprod : (1 - (T : ℝ) * p) * (1 + p)^T ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hleft (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  nlinarith

theorem l1_product {f g : A → ℝ} (hf : (𝔼 a, f a) = 1) (hg : (𝔼 a, g a) = 1)
    (hp : ∀ a, 0 < g a) {T : ℕ} (h : T * chi f g ≤ 1/100000000) :
    (𝔼 w : Fin T → A, |(∏ i, g (w i)) - (∏ i, f (w i))|) ≤ 1/5000 := by
  have hG : (𝔼 w : Fin T → A, ∏ i, g (w i)) = 1 := by
    rw [Tree.avg_pi (fun (_ : Fin T) => g)]
    simp [hg]
  have h1 := l1_sq (f := fun w : Fin T → A => ∏ i, f (w i)) hG
    (fun w => prod_pos fun _ _ => hp _)
  have h2 := small_product (chi_nonneg f g hp) h
  rw [← chi_product hf hg hp] at h2
  nlinarith

theorem privacy {pre tail : List Level} {γ u : ℝ} {T : ℕ}
    (hb : Balanced pre) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hp : T * price pre tail γ u ≤ 1/100000000) :
    Private pre tail γ u T := by
  refine l1_product (single_mean _ _ _ _ _ _) (single_mean _ _ _ _ _ _)
    (single_pos _ _ _ hg (by linarith)) ?_
  exact (mul_le_mul_of_nonneg_left (price_bound hb tail hg hg' u)
    (by positivity : 0 ≤ (T : ℝ))).trans hp

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Errors -/
section Part

/-! # Finite sufficient conditions for both errors in the independent experiment -/



namespace CDS.Pulse.Independent

theorem independent_errors {pre tail : List Level} {γ u : ℝ} {T : ℕ}
    (hbal : Balanced pre) (hg : 0 < γ) (hg' : γ ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : 10000 ≤ T * signal pre tail γ u)
    (hp : T * price pre tail γ u ≤ 1/100000000) :
    Correct pre tail γ u T ∧ Private pre tail γ u T :=
  ⟨correct hg.le (by linarith) hu hu' hs, privacy hbal hg hg' hp⟩

end CDS.Pulse.Independent

end Part

/- Pulse.Independent.PulseSize -/
section Part

/-!
# A finite pulse probability and trial count

Choose the pulse by bracketing the desired reciprocal between consecutive
powers of two. This needs only a linear number of fair bits in the depth.
The trial count is the ceiling of a constant divided by the signal.
-/



noncomputable section

namespace CDS.Pulse.Independent

theorem Level.half_le_Q (l : Level) : 1/2 ≤ l.Q := by
  have hr : (1:ℝ) ≤ l.r := by exact_mod_cast l.hr
  rw [Level.Q, le_div_iff₀ l.M_pos, M]
  linarith

theorem rho_le_one (tail : List Level) : ρ tail ≤ 1 := by
  induction tail with
  | nil => exact le_rfl
  | cons l ls ih =>
    rw [ρ_cons]
    exact (mul_le_of_le_one_left (ρ_pos ls).le l.Q_lt.le).trans ih

theorem rho_lower (tail : List Level) : 1 ≤ 2 ^ tail.length * ρ tail := by
  induction tail with
  | nil => norm_num [ρ]
  | cons l ls ih =>
    rw [ρ_cons, List.length_cons, pow_succ]
    have h : (1 : ℝ) ≤ 2 * l.Q := by linarith [l.half_le_Q]
    have he := mul_le_mul h ih zero_le_one (mul_pos (by norm_num) l.Q_pos).le
    linarith

theorem power_bracket (n : ℕ) {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 2^n) :
    ∃ b : ℕ, b ≤ n ∧ z ≤ 2^b ∧ 2^b ≤ 2*z := by
  induction n with
  | zero => exact ⟨0, le_rfl, hz', by norm_num; linarith⟩
  | succ n ih =>
    by_cases h : z ≤ 2^n
    · obtain ⟨b,hb,hb',hb''⟩ := ih h
      exact ⟨b,Nat.le_succ_of_le hb,hb',hb''⟩
    · exact ⟨n+1,le_rfl,hz',by rw [pow_succ]; linarith⟩

theorem nat_pow (m : ℕ) : (m:ℝ)+1 ≤ 2^m := by
  simpa only [one_add_one_eq_two, mul_one, add_comm] using
    one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) m

theorem dyadic_pulse (pre tail : List Level) {D : ℝ} (hd : 1 ≤ D) :
    ∃ b : ℕ, let u := ((2:ℝ)^b)⁻¹
      b ≤ ⌈D⌉₊ + pre.length + tail.length ∧
      0 < u ∧ u ≤ ρ tail ∧
      u * (D * (pre.length + 1 : ℝ)) ≤ ρ tail ∧
      ρ tail ≤ 2 * u * (D * (pre.length + 1 : ℝ)) := by
  have hp := ρ_pos tail
  have hD : 0 < D := by linarith
  let d := D * (pre.length + 1 : ℝ)
  have hd' : 1 ≤ d := by
    exact one_le_mul_of_one_le_of_one_le hd (by simp)
  have hz : 1 ≤ d / ρ tail := by
    exact (one_le_div hp).mpr ((rho_le_one tail).trans hd')
  have hz' : d / ρ tail ≤ 2 ^ (⌈D⌉₊ + pre.length + tail.length) := by
    rw [div_le_iff₀ hp, pow_add, pow_add, mul_assoc]
    have h : D ≤ (2:ℝ)^⌈D⌉₊ := by linarith [Nat.le_ceil D, nat_pow ⌈D⌉₊]
    exact (mul_le_mul h (nat_pow pre.length) (by positivity) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (rho_lower tail))
  obtain ⟨b,hb,hb',hb''⟩ := power_bracket _ hz hz'
  have hu : ((2:ℝ)^b)⁻¹ * d ≤ ρ tail := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^b)]
    exact (div_le_iff₀ hp).mp hb'
  refine ⟨b,hb,by positivity,?_,hu,?_⟩
  · exact (le_mul_of_one_le_right (by positivity) hd').trans hu
  · rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [← mul_div_assoc, le_div_iff₀ hp] at hb''
    exact (mul_comm _ _).le.trans hb''

theorem round_trials {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ T : ℕ, 0 < T ∧ 10000 ≤ T * s ∧ T * s ≤ 10001 := by
  let T := ⌈10000 / s⌉₊
  have h₀ : 10000 ≤ T * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have h₁ : T * s ≤ 10001 := by
    have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000 / s)
    change (T : ℝ) < _ at hu
    have hu' := mul_lt_mul_of_pos_right hu hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at hu'
    linarith
  refine ⟨T, Nat.pos_of_ne_zero ?_, h₀, h₁⟩
  intro h
  norm_num [h] at h₀

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Trials -/
section Part

/-! # Choosing the pulse and trial count from a common moment bound -/



noncomputable section

namespace CDS.Pulse.Independent

private theorem price_small {pre tail : List Level} {γ u M : ℝ} {T : ℕ}
    (hg : 0 < γ) (hu : 0 < u) (hm : 1 ≤ M)
    (hi : inverse tail ≤ M) (hv : variance tail ≤ M)
    (hu' : u * (10^13 * M * (pre.length + 1 : ℝ)) ≤ ρ tail)
    (ht : T * signal pre tail γ u ≤ 10001) :
    T * price pre tail γ u ≤ 1/100000000 := by
  have hw : inverse tail + (pre.length + 1 : ℝ) * variance tail ≤
      2 * M * (pre.length + 1 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (pre.length + 1 : ℝ))
    linarith [mul_nonneg (by positivity : 0 ≤ (pre.length : ℝ)) (by linarith : 0 ≤ M)]
  have hp := V_pos pre
  have h : 10^13 * price pre tail γ u ≤ 8 * signal pre tail γ u := by
    unfold price signal
    linarith only [mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ γ * u^2 * V pre), mul_le_mul_of_nonneg_left hu'
      (by positivity : 0 ≤ γ * u * V pre)]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T : ℝ)), ht]

private theorem trial_lower {pre tail : List Level} {γ u : ℝ} {T : ℕ}
    (hg : 0 < γ) (hg' : γ ≤ 1/2) (hu : u ≤ ρ tail)
    (ht : 10000 ≤ T * signal pre tail γ u) :
    1 ≤ T * V pre * (ρ tail)^2 := by
  have hp := V_pos pre
  have hr := ρ_pos tail
  unfold signal at ht
  linarith only [ht,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ T * γ * V pre * ρ tail),
    mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ T * V pre * (ρ tail)^2)]

private theorem trial_upper {pre tail : List Level} {γ u D : ℝ} {T : ℕ}
    (hg : 0 < γ) (hd : 1 ≤ D)
    (hu : ρ tail ≤ 2 * u * (D * (pre.length + 1 : ℝ)))
    (ht : T * signal pre tail γ u ≤ 10001) :
    T * V pre * (ρ tail)^2 ≤ 80008 * D / γ * (pre.length + 1 : ℝ) := by
  have hp := V_pos pre
  have hr := ρ_pos tail
  have hd' : 0 < D := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hg]
  unfold signal at ht
  linarith only [mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ T * γ * V pre * ρ tail),
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ D * (pre.length + 1 : ℝ))]

/-- The selected dyadic pulse and the integer number of independent trials
meet the simultaneous signal and privacy tests. The same constant works
for every prefix and tail satisfying the two moment bounds. -/
theorem trials {γ M : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/2) (hm : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ pre tail : List Level,
      Balanced pre → inverse tail ≤ M → variance tail ≤ M →
      ∃ b T : ℕ, let u := ((2:ℝ)^b)⁻¹
        0 < T ∧ 1 ≤ (T:ℝ) * V pre * (ρ tail)^2 ∧
        (T:ℝ) * V pre * (ρ tail)^2 ≤ C * (pre.length+1:ℝ) ∧
        (b:ℝ) ≤ C * (pre.length + tail.length + 1:ℝ) ∧
        Correct pre tail γ u T ∧ Private pre tail γ u T := by
  let D := 10^13 * M
  let C := max ((⌈D⌉₊:ℝ) + 1) (80008 * D / γ)
  have hc : (⌈D⌉₊:ℝ) + 1 ≤ C := le_max_left _ _
  have hd : 1 ≤ D := by unfold D; linarith
  refine ⟨C, (by linarith [show (0:ℝ) ≤ ⌈D⌉₊ by positivity]), ?_⟩
  intro pre tail hb hi hv
  obtain ⟨b,hb',hu,hur,hu',hu''⟩ := dyadic_pulse pre tail hd
  let u := ((2:ℝ)^b)⁻¹
  have hu₁ : u ≤ 1 := hur.trans (rho_le_one tail)
  have hp := V_pos pre
  have hr := ρ_pos tail
  have hs : 0 < signal pre tail γ u :=
    div_pos (mul_pos (mul_pos (mul_pos hg hp) hu) hr) (by norm_num)
  obtain ⟨T,ht,ht₀,ht₁⟩ := round_trials hs
    (signal_le_one pre tail hg.le (by linarith) hu.le hu₁)
  have hprice := price_small hg hu hm hi hv hu' ht₁
  refine ⟨b,T,ht,trial_lower hg hg' hur ht₀,?_,?_,
    independent_errors hb hg hg' hu.le hu₁ ht₀ hprice⟩
  · exact (trial_upper hg hd hu'' ht₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hb'' : (b:ℝ) ≤ ⌈D⌉₊ + (pre.length:ℝ) + tail.length := by exact_mod_cast hb'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    linarith [mul_nonneg (by positivity : (0:ℝ) ≤ ⌈D⌉₊)
      (by positivity : (0:ℝ) ≤ (pre.length:ℝ) + tail.length)]

end CDS.Pulse.Independent

end

end Part

/- Pulse.Rates.Schedule -/
section Part

/-!
# An actual independent experiment for every address length

The prefix and tail here are the same finite lists used to estimate
packed tickets. The pulse uses a dyadic probability. This result is
about the experiment before packing the tickets or sending messages.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent

def γ : ℝ := ((2:ℝ)^25)⁻¹
theorem γ_pos : 0 < γ := by norm_num [γ]
theorem γ_half : γ ≤ 1/2 := by norm_num [γ]

theorem uniform_moments :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ h : ℕ, inverse (tailLevels h) ≤ M ∧ variance (tailLevels h) ≤ M := by
  obtain ⟨M,hM,ht⟩ := periodic_tail thirdBlock lastBlock third_contract.1
    last_contract.1 third_contract.2 last_contract.2
  refine ⟨M,hM, fun h => ?_⟩
  rw [tailLevels_eq]
  exact ht _ _

/-- Keeping the levels explicit allows the packed experiment to use
the very same parameters and number of trials. -/
theorem schedule_at :
    ∃ C : ℕ, period ≤ C ∧ ∀ n : ℕ,
      let h := copies n
      let pre := prefixLevels h
      let tail := tailLevels h
      ∃ b T : ℕ, 0 < T ∧ 2^(pre.length + tail.length) ≤ T ∧
        b ≤ C * Nat.log 2 (n+2) ∧
        (T:ℝ) ≤ C * (n+1:ℝ)^(1.287910346:ℝ) * (Nat.log 2 (n+2):ℝ) ∧
        Correct pre tail γ ((2:ℝ)^b)⁻¹ T ∧ Private pre tail γ ((2:ℝ)^b)⁻¹ T := by
  obtain ⟨M,hM,hmom⟩ := uniform_moments
  obtain ⟨A,hA,htr⟩ := trials γ_pos γ_half hM
  obtain ⟨C,hC,hcost⟩ := implementation hA
  refine ⟨C,hC,fun n => ?_⟩
  let h := copies n
  obtain ⟨b,T,hT,hl,hu,hb,hcorrect,hprivate⟩ :=
    htr _ _ (prefix_balanced h) (hmom h).1 (hmom h).2
  obtain ⟨hbits,htotal⟩ := hcost n b T hu hb
  have hh := lower_trials hl
  rw [levels_eq,List.length_append] at hh
  exact ⟨b,T,hT,hh,hbits,htotal,hcorrect,hprivate⟩

/-- Independent fixed-error trials at the strict four-phase rate. -/
theorem schedule :
    ∃ C k : ℕ, ∀ n : ℕ, ∃ (pre tail : List Level) (b T : ℕ),
      Balanced pre ∧
      (∀ l ∈ pre ++ tail, (l.r = 1 ∨ l.r = 3 ∨ l.r = 7) ∧
        1/2 ≤ l.q ∧ l.q ≤ 1 - ((2:ℝ)^24)⁻¹) ∧
      Nat.log 2 (n+1) + 1 ≤ pre.length + tail.length ∧
      pre.length + tail.length ≤ Nat.log 2 (n+2) + C ∧
      0 < T ∧ 2^(pre.length + tail.length) ≤ T ∧
      b ≤ C * Nat.log 2 (n+2) ∧
      (T:ℝ) ≤ C * (n+1:ℝ)^(1.287910346:ℝ) * (Nat.log 2 (n+2):ℝ)^k ∧
      Correct pre tail ((2:ℝ)^25)⁻¹ ((2:ℝ)^b)⁻¹ T ∧
      Private pre tail ((2:ℝ)^25)⁻¹ ((2:ℝ)^b)⁻¹ T := by
  obtain ⟨C,hC,h⟩ := schedule_at
  refine ⟨C,1,fun n => ?_⟩
  obtain ⟨b,T,hT,hl,hb,hu,hcorrect,hprivate⟩ := h n
  have hlen := length_bounds n
  rw [levels_eq,List.length_append] at hlen
  refine ⟨_,_,b,T,prefix_balanced (copies n),?_,hlen.1,
    hlen.2.trans (Nat.add_le_add (Nat.log_mono_right (by omega)) hC),
    hT,hl,hb,by rw [pow_one]; exact hu,hcorrect,hprivate⟩
  intro l hl'
  rw [← levels_eq] at hl'
  have hv := legal hl'
  exact ⟨hv.1,hv.2.1,hv.q_lt.le.trans_eq d_eq⟩

end CDS.Pulse.Rates

end

end Part

/- Pulse.Mix -/
section Part

/-!
# Where the pulse enters a ticket comparison

If the junction lies in the averaged prefix, its contribution is
identical for both choices of the ticket. Otherwise it belongs to
the remaining kernel. This representation also gives the independent
trial law by averaging every ticket.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Independent Disclosure Finset
open Rates (γ γ_pos γ_half)
open scoped BigOperators Classical

/-- A kernel with a pulse of probability p. At p=0 the ordinary
density is used. At p=1 the density is cut at the junction. -/
def blend (B : Levels) (cut : ℕ) (p : ℝ) (n : ℕ) (y : Tape → ℝ) (z : Tape)
    (b : Bool) (x : Sample B) : ℝ :=
  (1-p)*kernel B (B.length+1) n y z b x + p*kernel B cut n y z b x

theorem blend_mean (B : Levels) (cut : ℕ) (p : ℝ) (n : ℕ) (y : Tape → ℝ) (z : Tape)
    (hy : av n y z = 1) (b : Bool) :
    (𝔼 w, blend B cut p n y z b w) = 1 := by
  simp only [blend, expect_add_distrib, ← mul_expect, kernel_mean B _ _ _ _ hy]
  ring

theorem blend_nn (B : Levels) (cut : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (y : Tape → ℝ) (z : Tape) (hy : ∀ v, 0 ≤ y v)
    (b : Bool) (x : Sample B) : 0 ≤ blend B cut p n y z b x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (kernel_nn _ _ _ _ _ hy ..))
    (mul_nonneg hp.1 (kernel_nn _ _ _ _ _ hy ..))

def fire (ls : Levels) (cut : ℕ) (p : ℝ) (y : Tape → ℝ) (b : Bool) (w : Full ls)
    (v : Tape) : ℝ :=
  let f := fun h x => (1-p)*Fixed.run ls (ls.length+1) (path ls v) h x +
    p*Fixed.run ls cut (path ls v) h x
  enter (γ * y v) f b w

theorem fire_avg (ls : Levels) (cut : ℕ) (p : ℝ) (y : Tape → ℝ) (b : Bool) (w : Full ls)
    {n : ℕ} {z : Tape} (hy : av n y z = 1) :
    av n (fire ls cut p y b w) z = enter γ (blend ls cut p n y z) b w := by
  have hh (h : Bool) :
      av n (fun v => γ*y v*((1-p)*Fixed.run ls (ls.length+1) (path ls v) h w.2 +
        p*Fixed.run ls cut (path ls v) h w.2)) z = γ*blend ls cut p n y z h w.2 := by
    simp only [blend, kernel, mul_assoc, mul_add, mul_left_comm (y _) (1-p),
      mul_left_comm (y _) p, av_mul, av_add]
  unfold fire
  cases h : w.1 <;> simp only [enter, h, Bool.false_eq_true, ↓reduceIte, av_add, hh]
  rw [av_mul, av_sub, av_const, av_mul, hy, mul_one]

def outer (A : Levels) (cut : ℕ) (p : ℝ) := if cut < A.length then p else 0
def inner (A : Levels) (cut : ℕ) (p : ℝ) := if cut < A.length then 0 else p

def common (A B : Levels) (cut : ℕ) := limited A B cut (fun _ _ => 1)

theorem common_nn (A B : Levels) (cut : ℕ) (b : Bool) (x : Sample (A++B)) :
    0 ≤ common A B cut b x := limited_nn _ _ _ (fun _ _ => zero_le_one) b x

theorem mass_split {P Q : List Levels} (hv : Valid (P++Q))
    {n : ℕ} {z : Tape} (hn : av n (weight Q) z = 1) :
    av (P.flatten.length+n) (weight (P++Q)) z = 1 := by
  cases P with
  | nil => simpa using hn
  | cons B P =>
    rw [List.flatten_cons,List.length_append, Nat.add_assoc]
    exact normalized hv _ _

theorem blend_split {P Q : List Levels} (hv : Valid (P++Q))
    {n : ℕ} {z : Tape} (hn : av n (weight Q) z = 1) (cut : ℕ) (p : ℝ) (b : Bool)
    (x : Sample (P.flatten++Q.flatten)) :
    blend (P.flatten++Q.flatten) cut p (P.flatten.length+n) (weight (P++Q)) z b x =
      (1-outer P.flatten cut p) * lift P.flatten Q.flatten
        (blend Q.flatten (cut-P.flatten.length) (inner P.flatten cut p) n (weight Q) z) b x +
        outer P.flatten cut p * common P.flatten Q.flatten cut b x := by
  unfold blend
  rw [average_block hv hn, average_block hv hn,
    limited_lift _ _ (show P.flatten.length ≤ (P.flatten ++ Q.flatten).length+1 by rw [List.length_append]; omega),
    List.length_append, show P.flatten.length + Q.flatten.length + 1 - P.flatten.length =
      Q.flatten.length+1 by omega, lift_mix]
  by_cases hc : cut < P.flatten.length
  · rw [Nat.sub_eq_zero_of_le hc.le, kernel_zero _ _ _ _ hn]
    simp only [inner, outer, if_pos hc, common, sub_zero, one_mul, zero_mul, add_zero]
  · rw [limited_lift _ _ (le_of_not_gt hc)]
    simp only [inner, outer, if_neg hc, sub_zero, one_mul, zero_mul, add_zero]

theorem fire_split {P Q : List Levels} (hv : Valid (P++Q))
    {n : ℕ} {z : Tape} (hn : av n (weight Q) z = 1) (cut : ℕ) (p : ℝ) (b : Bool)
    (w : Full (P.flatten++Q.flatten)) :
    av (P.flatten.length+n) (fire (P.flatten++Q.flatten) cut p (weight (P++Q)) b w) z =
    through P.flatten Q.flatten γ (outer P.flatten cut p) (common P.flatten Q.flatten cut)
      (blend Q.flatten (cut-P.flatten.length) (inner P.flatten cut p) n (weight Q) z) b w := by
  rw [fire_avg _ _ _ _ _ _ (mass_split hv hn)]
  unfold through enter
  simp only [blend_split hv hn]

/-- Every ticket averaged, before reintroducing the leading slot. -/
theorem whole {bs : List Levels} (hv : Valid bs) (cut : ℕ) (z : Tape)
    (b : Bool) (x : Sample bs.flatten) :
    kernel bs.flatten cut bs.flatten.length (weight bs) z b x =
      kernel bs.flatten cut bs.flatten.length (plain bs.flatten (fun _ => 1)) z b x := by
  have hs : ∀ (ls : Levels) (w : Sample ls),
      Stops ls (fun v => Fixed.run ls cut (path ls v) b w) := by
    intro ls w
    have h := stops_run ls [] cut b
    rw [List.append_nil] at h
    exact h w
  have he := flatten (P:=bs) (Q:=[]) (by simpa using hv) (n:=0) (z:=z) rfl _
    (hs _ x)
  rw [List.append_nil] at he
  exact he

theorem total_mass {bs : List Levels} (hv : Valid bs) (z : Tape) :
    av bs.flatten.length (weight bs) z = 1 := by
  cases bs with
  | nil => rfl
  | cons B bs =>
    rw [List.flatten_cons, List.length_append]
    exact normalized hv _ _

theorem plain_full (ls : Levels) (hl : ∀ l ∈ ls, Rates.Legal l) (z : Tape) :
    kernel ls (ls.length + 1) ls.length (plain ls (fun _ => 1)) z = density ls := by
  induction ls with
  | nil => funext b w; exact one_mul _
  | cons l ls ih =>
    funext b w
    have he : plain (l::ls) (fun _ => 1) = plain [l] (plain ls (fun _ => 1)) :=
      plain_append [l] ls _
    rw [he]
    exact (kernel_step l (hl l (by simp)).1 ls (ls.length+1) ls.length
      (plain ls (fun _ => 1)) z b w).trans (congrArg (fun f => l.node f b w) (ih (fun l h => hl l (by simp [h]))))

end CDS.Pulse.Roll

end

end Part

/- Pulse.Fresh -/
section Part

/-!
# Independent tickets realize the claimed pulse

Full averaging recovers the node recursion on all histories. This
identifies the conditional experiment with the independent error proof,
both on the hit event and on the complete shifted word.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Independent Disclosure Finset
open Rates (γ)
open scoped BigOperators Classical

theorem plain_cut (A B : Levels) (hl : ∀ l ∈ A++B, Rates.Legal l) (z : Tape) :
    kernel (A++B) A.length (A++B).length (plain (A++B) (fun _ => 1)) z =
      lift A B (fun _ _ => 1) := by
  have ha : ∀ l ∈ A, Rates.Legal l := fun l h => hl l (List.mem_append_left _ h)
  have hb : ∀ l ∈ B, Rates.Legal l := fun l h => hl l (List.mem_append_right _ h)
  have h : av B.length (plain B (fun _ => 1)) z = 1 :=
    plain_mean (n := 0) hb rfl
  funext b w
  rw [List.length_append, plain_append, marginal ha _ _ _ _ _ h, Nat.sub_self,
    kernel_zero _ _ _ _ h, limited_lift _ _ le_rfl]

theorem active_lift (A B : Levels) (u : ℝ) :
    active A B u = lift A B (fun b x => (1-u)*density B b x + u*1) := by
  induction A with
  | nil => simp [active,lift]
  | cons l A ih => rw [active,lift,ih]

theorem density_lift (A B : Levels) : density (A++B) = lift A B (density B) := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    change l.node (density (A++B)) = l.node (lift A B (density B))
    rw [ih]

theorem independent_law (A B : Levels) (hl : ∀ l ∈ A++B, Rates.Legal l) (z : Tape)
    (u : ℝ) (s : Bool) :
    blend (A++B) A.length (if s then u else 0) (A++B).length (plain (A++B) (fun _ => 1)) z =
    (if s then active A B u else density (A++B)) := by
  funext h w
  unfold blend
  rw [plain_full _ hl, plain_cut _ _ hl]
  cases s
  · simp
  · simp only [ite_true,active_lift, density_lift]
    exact (lift_mix A B u (density B) (fun _ _ => 1) h w).symm

theorem full_fire (A B : Levels) {bs : List Levels} (hv : Valid bs)
    (hs : bs.flatten = A++B) (u : ℝ) (s b : Bool) (w : Full (A++B)) :
    av (A++B).length (fire (A++B) A.length (if s then u else 0) (weight bs) b w) 0 =
      single A B γ u s b w := by
  have ht := total_mass hv 0
  have hh (k : ℕ) := funext fun a => funext (whole hv k 0 a)
  have hl := valid_legal hv
  rw [hs] at ht hl
  have he : ∀ k : ℕ, kernel (A++B) k (A++B).length (weight bs) 0 =
      kernel (A++B) k (A++B).length (plain (A++B) (fun _ => 1)) 0 := by
    intro k
    rw [hs] at hh
    exact hh k
  rw [fire_avg _ _ _ _ _ _ ht, single, ← independent_law A B hl 0]
  unfold blend
  simp only [he]

variable {bs : List Levels} (hv : Valid bs) (hl : Legal bs.flatten)
    (cut : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)

theorem signal_def (s b : Bool) (z : Draw (Fin bs.flatten.length) 24)
    (w : TreeWord bs.flatten) :
    ((law hv).trial hl cut hu hu').signal s b z w =
      fire bs.flatten cut (if s then u else 0) (weight bs) b
        (unfoldTree bs.flatten hl w) (pad z) := by
  rw [Trial.signal, Fintype.sum_bool]
  simp only [Law.trial,law,Fixed.fixed,Fixed.suffix,fire,enter,γ]
  cases s <;> cases h : (unfoldTree bs.flatten hl w).1 <;> simp <;> ring

def treeEquiv (A B : Levels) (hs : bs.flatten = A++B) : TreeWord bs.flatten ≃ Full (A++B) :=
  (unfoldTree bs.flatten hl).trans (Equiv.cast (congrArg Full hs))

theorem fresh_single (A B : Levels) (hs : bs.flatten = A++B) (s b : Bool)
    (w : TreeWord bs.flatten) :
    (𝔼 z, ((law hv).trial hl A.length hu hu').signal s b z w) =
    single A B γ u s b (treeEquiv hl A B hs w) := by
  simp_rw [signal_def]
  have hw (ls : Levels) (he : ls = A++B) (x : Full ls) :
      av ls.length (fire ls A.length (if s then u else 0) (weight bs) b x) 0 =
      single A B γ u s b (Equiv.cast (congrArg Full he) x) := by
    subst ls
    exact full_fire A B hv hs _ _ _ _
  refine Eq.trans ?_ (hw bs.flatten hs (unfoldTree bs.flatten hl w))
  rw [av_fin]
  rfl

theorem accept_eq (A B : Levels) (hs : bs.flatten = A++B) (w : TreeWord bs.flatten) :
    ((law hv).trial hl cut hu hu').accept w =
      accepts (A++B) (treeEquiv hl A B hs w) := by
  have h (ls : Levels) (he : ls = A++B) (x : Full ls) :
      accepts ls x = accepts (A++B) (Equiv.cast (congrArg Full he) x) := by
    subst ls
    rfl
  exact h _ hs _

theorem errors (A B : Levels) (hs : bs.flatten = A++B) {T : ℕ}
    (hc : Correct A B γ u T) (hp : Private A B γ u T) :
    ((law hv).trial hl A.length hu hu').IndependentErrors (Fin T) := by
  let e : (Fin T → TreeWord bs.flatten) ≃ (Fin T → Full (A++B)) :=
    Equiv.arrowCongr (Equiv.refl _) (treeEquiv hl A B hs)
  let P := (law hv).trial hl A.length hu hu'
  have ef (s b : Bool) (w : Fin T → TreeWord bs.flatten) :
      P.fresh s b w = ∏ i : Fin T, single A B γ u s b (e w i) :=
    prod_congr rfl fun i _ => fresh_single hv hl hu hu' A B hs s b (w i)
  constructor
  · refine le_trans (le_of_eq ?_) hp
    apply Fintype.expect_equiv e
    intro w
    change |P.fresh false false w - P.fresh true false w| = _
    rw [ef,ef]
  intro s
  refine le_trans (le_of_eq ?_) (hc s)
  apply Fintype.expect_equiv e
  intro w
  have hread : P.read w = decide (∃ i, accepts (A++B) (e w i) = true) := by
    have hu (i : Fin T) : P.accept (w i) = accepts (A++B) (e w i) :=
      accept_eq hv hl _ hu hu' A B hs (w i)
    simp only [Trial.read, hu]
  change P.fresh s true w * (if P.read w = s then 0 else 1) = _
  rw [ef,hread]

end CDS.Pulse.Roll

end

end Part

/- Pulse.Split -/
section Part

/-!
# Choosing a complete intervening block

A ticket within the first block costs a fixed constant. For every other
ticket choose a preceding block boundary between one and two widths back.
The fixed shift of the decay exponent changes only the constant.
-/

noncomputable section

namespace CDS.Pulse.Roll
open Disclosure Independent Finset
open Rates (W)
open scoped BigOperators Classical

theorem split_blocks {bs : List Levels} (hv : Valid bs) {j : ℕ}
    (hj : W ≤ j) (hj' : j < bs.flatten.length) :
    ∃ P Q : List Levels, P++Q = bs ∧ Q ≠ [] ∧
      P.flatten.length + W ≤ j ∧ j < P.flatten.length + 2 * W := by
  induction bs generalizing j with
  | nil => simp at hj'
  | cons B bs ih =>
    by_cases h : j < 2*W
    · exact ⟨[], B::bs, rfl, List.cons_ne_nil _ _, by simpa, by simpa⟩
    obtain ⟨⟨he,_⟩,ht⟩ := (valid_cons B bs).mp hv
    rw [List.flatten_cons,List.length_append,he] at hj'
    obtain ⟨P,Q,hp,hq,hl,hr⟩ := ih ht (j := j-W) (by omega) (by omega)
    refine ⟨B::P,Q,by rw [List.cons_append,hp],hq,?_,?_⟩ <;>
      rw [List.flatten_cons,List.length_append,he] <;> omega

def budget (r : ℕ) (C : ℝ) : ℝ := (((2:ℝ)^24+1)^2 + C) * 2^(2*r)

theorem scale_budget {r a j : ℕ} {C : ℝ} (hc : 1 ≤ C) (h : j < a+2*r) :
    C / 2^a ≤ budget r C / 2^j := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (2:ℝ)^j ≤ 2^(2*r+a) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at he
  rw [budget,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) he (by positivity)
    (add_nonneg (sq_nonneg _) (by linarith))

theorem first_budget {r j : ℕ} {C : ℝ} (hc : 1 ≤ C) (h : j < r) :
    ((2:ℝ)^24+1)^2 ≤ budget r C / 2^j := by
  rw [le_div_iff₀ (by positivity),budget]
  exact mul_le_mul (le_add_of_nonneg_right (by linarith)) (pow_le_pow_right₀ (by norm_num)
    (by omega)) (by positivity) (add_nonneg (sq_nonneg _) (by linarith))

end CDS.Pulse.Roll

end

end Part

/- Pulse.FrozenWeight -/
section Part

/-!
# An envelope for the backward weight at fixed tickets

Along a specified path the acceptance weight pays the factor `q/d` once
for each continued level up to the first stop. The stop costs only a
single constant, independent of the number of blocks crossed.
-/


noncomputable section

namespace CDS.Pulse.Roll.Frozen
open Independent Finset
open Rates (d d_pos d_lt d_eq)
open scoped BigOperators Classical

/-- Attenuation before the first stop. -/
def fade : Levels → Tape → ℝ
  | [], _ => 1
  | l :: ls, z => match pick l (z 0) with
    | none => 1
    | some _ => l.q/d * fade ls (drop 1 z)

theorem fade_nonneg (ls : Levels) (z : Tape) : 0 ≤ fade ls z := by
  induction ls generalizing z with
  | nil => exact zero_le_one
  | cons l ls ih =>
    rw [fade]; split
    · exact zero_le_one
    · exact mul_nonneg (div_pos l.hq d_pos).le (ih _)

theorem fade_le {ls : Levels} (hl : ∀ l ∈ ls, Rates.Legal l) (z : Tape) : fade ls z ≤ 1 := by
  induction ls generalizing z with
  | nil => exact le_rfl
  | cons l ls ih =>
    rw [fade]; split
    · exact le_rfl
    · have hq := (div_le_one d_pos).mpr (hl l (by simp)).q_lt.le
      exact (mul_le_of_le_one_left (fade_nonneg ls _) hq).trans
        (ih (fun i hi => hl i (by simp [hi])) _)

theorem ratio_le {A : Levels} (B : Levels) (h : ∀ l ∈ A, Rates.Legal l)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 2) (hy : y ∈ Set.Icc (0:ℝ) (2^24))
    (z : Tape) (hy' : y ≤ 2^24 * fade B (drop A.length z)) :
    ratio A x y z ≤ 2^24 * fade (A++B) z := by
  induction A generalizing z with
  | nil => exact hy'
  | cons l ls ih =>
    have hv := ratio_bounds h hx hy z
    rw [List.cons_append, fade]
    cases he : pick l (z 0) with
    | none => rw [mul_one]; exact hv.2
    | some i =>
      rw [ratio, he]
      have hdrop : drop ls.length (drop 1 z) = drop (l::ls).length z := by
        rw [drop_drop, List.length_cons, Nat.add_comm]
      rw [← hdrop] at hy'
      linarith only [mul_le_mul_of_nonneg_left
        (ih (fun j hj => h j (by simp [hj])) _ hy') (div_pos l.hq d_pos).le]

theorem weight_le {bs : List Levels} (hv : Valid bs) (z : Tape) :
    weight bs z ≤ 2^24 * fade bs.flatten z := by
  induction bs generalizing z with
  | nil => norm_num [weight, fade]
  | cons B bs ih =>
    obtain ⟨⟨_,hl,hb⟩,ht⟩ := (valid_cons B bs).mp hv
    have hy := weight_bounds ht (drop B.length z)
    exact ratio_le bs.flatten hl (factor_bounds hb hy) hy z (ih ht _)

/-- Successively average a quantity that reads only whether the first
proposal stops. Both branches use all remaining tickets. -/
theorem av_split (l : Level) (hl : Rates.Alphabet l) (n : ℕ) (f g : Tape → ℝ)
    (F : Tape → ℝ)
    (h : ∀ t v, F (push t v) = if pick l t = none then f v else g v)
    (z : Tape) : av (n+1) F z = (1-d) * av n f z + d * av n g z := by
  have he (t : Ticket) : av n (fun v => F (push t v)) z =
      if pick l t = none then av n f z else av n g z := by
    by_cases ht : pick l t = none <;> simp only [h, ht, ite_true, ite_false]
  rw [av]
  simp_rw [he]
  rw [pick_avg l hl (fun o => if o = none then av n f z else av n g z)]
  simp [Level.Label]
  have hp := l.r_pos
  field_simp

end CDS.Pulse.Roll.Frozen

end

end Part

/- Pulse.FrozenSquare -/
section Part

/-!
# A second moment for the frozen proposal

At any fixed proposal, the runner is a density of mean one. Its maximum
bounds the mean square without further averaging. This maximum costs
`M/2` at each continuing level until the first stop or the cutoff, and
at most eight at the next field. Multiplying by the squared envelope of
the admission weight gives precisely the frozen product in the rate test.
-/


noncomputable section

namespace CDS.Pulse.Roll.Frozen
open Independent Finset
open Rates (d d_pos d_lt d_eq)
open scoped BigOperators Classical

/-- A pointwise bound on a possibly shortened ordinary path. -/
def budget : Levels → ℕ → Tape → ℝ
  | [], _, _ => 8
  | _ :: _, 0, _ => 8
  | l :: ls, k+1, z => match pick l (z 0) with
    | none => 8
    | some _ => l.M / 2 * budget ls k (drop 1 z)

theorem one_budget (ls : Levels) (k : ℕ) (z : Tape) : 1 ≤ budget ls k z := by
  induction ls generalizing k z with
  | nil => norm_num [budget]
  | cons l ls ih =>
    cases k with
    | zero => norm_num [budget]
    | succ k =>
      rw [budget]
      split
      · norm_num
      · have hr : (1:ℝ) ≤ l.r := by exact_mod_cast l.hr
        exact one_le_mul_of_one_le_of_one_le (by unfold Level.M; linarith) (ih _ _)

theorem run_le {ls : Levels} (hl : ∀ l ∈ ls, Rates.Legal l) (cut k : ℕ)
    (hc : cut ≤ k ∨ k = ls.length)
    (z : Tape) (b : Bool) (x : Sample ls) :
    Fixed.run ls cut (path ls z) b x ≤ budget ls k z := by
  induction ls generalizing cut k z b with
  | nil =>
    change (if cut = 0 then fun _ _ => (1:ℝ) else terminal) b x ≤ 8
    split_ifs <;> simp [terminal]
    split_ifs <;> norm_num
  | cons l ls ih =>
    cases cut with
    | zero => rw [Fixed.run_zero]; exact one_budget _ _ _
    | succ cut =>
      have hm : l.M ≤ 8 := by
        have h := (hl l (by simp)).1
        unfold Rates.Alphabet at h
        have hr : (l.r:ℝ) ≤ 7 := by exact_mod_cast (show l.r ≤ 7 by omega)
        unfold Level.M
        linarith
      cases k with
      | zero => simp at hc
      | succ k =>
        have hc' : cut ≤ k ∨ k = ls.length := by simpa using hc
        have h (c : Bool) (y : Sample ls) :
            l.M / 2 * Fixed.run ls cut (path ls (drop 1 z)) c y ≤
              l.M / 2 * budget ls k (drop 1 z) :=
          mul_le_mul_of_nonneg_left (ih (fun i hi => hl i (by simp [hi])) cut k hc' _ c y)
            (half_pos l.M_pos).le
        have hp : 0 ≤ l.M / 2 * budget ls k (drop 1 z) :=
          mul_nonneg (half_pos l.M_pos).le (zero_le_one.trans (one_budget _ _ _))
        rw [Fixed.run, path, budget]
        cases pick l (z 0) <;> simp only [Fixed.step] <;> split_ifs <;>
          first | exact hm | exact hp | exact h _ _ | norm_num

theorem frozen_at {bs : List Levels} (hv : Valid bs) (cut k : ℕ)
    (hc : cut ≤ k ∨ k = bs.flatten.length) (z : Tape) (b : Bool) :
    (𝔼 w, (weight bs z * Fixed.run bs.flatten cut (path bs.flatten z) b w)^2) ≤
      (2^24)^2 * (fade bs.flatten z ^ 2 * budget bs.flatten k z) := by
  let f := Fixed.run bs.flatten cut (path bs.flatten z) b
  have hr : (𝔼 w, f w ^ 2) ≤ budget bs.flatten k z := by
    have h (w : Sample bs.flatten) : f w ^ 2 ≤ budget bs.flatten k z * f w :=
      (sq _).le.trans (mul_le_mul_of_nonneg_right
        (run_le (valid_legal hv) cut k hc z b w) (Fixed.run_nn ..))
    refine (Tree.avg_le h).trans_eq ?_
    rw [← mul_expect, show (𝔼 w, f w) = 1 from Fixed.run_avg .., mul_one]
  simp only [mul_pow, ← mul_expect]
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (weight_bounds hv z).1 (weight_le hv z) 2)
    hr (Tree.avg_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

def multiplier (l : Level) : ℝ := l.M*l.q^2/(2*d)

def total (ls : Levels) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ((ls.take i).map multiplier).prod

theorem total_zero (ls : Levels) : total ls 0 = 1 := by simp [total]

theorem total_step (l : Level) (ls : Levels) (k : ℕ) :
    total (l::ls) (k+1) = 1 + multiplier l * total ls k := by
  rw [total, total, sum_range_succ']
  simp [← mul_sum, add_comm]

theorem fade_budget {ls : Levels} (hl : ∀ l ∈ ls, Rates.Legal l) (k : ℕ)
    (hk : k ≤ ls.length) (z : Tape) :
    av ls.length (fun v => fade ls v ^ 2 * budget ls k v) z ≤ 8 * total ls k := by
  induction k generalizing ls with
  | zero =>
    rw [total_zero, mul_one]
    rw [← av_const ls.length z 8]
    refine av_le _ _ (fun v => ?_)
    have he : budget ls 0 v = 8 := by cases ls <;> rfl
    rw [he]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (fade_nonneg ls v) (fade_le hl v))
  | succ k ih =>
    cases ls with
    | nil => simp at hk
    | cons l ls =>
      let S (v : Tape) := fade ls v ^ 2 * budget ls k v
      have hh (t : Ticket) (v : Tape) :
          fade (l::ls) (push t v) ^ 2 * budget (l::ls) (k+1) (push t v) =
            if pick l t = none then 8 else ((l.q/d)^2 * (l.M / 2)) * S v := by
        rw [fade, budget]
        change (match pick l t with
          | none => 1
          | some _ => l.q/d * fade ls v)^2 * (match pick l t with
          | none => 8
          | some _ => l.M / 2 * budget ls k v) = _
        cases pick l t <;> simp [S]
        ring
      rw [List.length_cons, av_split l (hl l (by simp)).1 ls.length (fun _ => 8)
        (fun v => ((l.q/d)^2 * (l.M / 2)) * S v) _ hh, av_const, av_mul, total_step]
      have ht := ih (ls := ls) (fun i hi => hl i (by simp [hi])) (by simpa using hk)
      have hd : d * ((l.q/d)^2 * (l.M/2)) = multiplier l := by
        have := d_pos
        unfold multiplier
        field_simp
      rw [← mul_assoc d, hd]
      have hm : 0 ≤ multiplier l :=
        div_nonneg (mul_nonneg l.M_pos.le (sq_nonneg _)) (mul_pos (by norm_num) d_pos).le
      change av ls.length S z ≤ _ at ht
      linarith only [mul_le_mul_of_nonneg_left ht hm,d_pos]

theorem second {bs : List Levels} (hv : Valid bs) (cut k : ℕ)
    (hk : k ≤ bs.flatten.length) (hc : cut ≤ k ∨ k = bs.flatten.length)
    (z : Tape) (b : Bool) :
    av bs.flatten.length (fun v =>
      𝔼 w, (weight bs v * Fixed.run bs.flatten cut (path bs.flatten v) b w)^2) z ≤
        ((2^24)^2 * 8) * total bs.flatten k := by
  refine (av_le _ _ (fun v => frozen_at hv cut k hc v b)).trans ?_
  rw [av_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (fade_budget (valid_legal hv) k hk z) (by positivity)

end CDS.Pulse.Roll.Frozen

end

end Part

/- Pulse.Frozen -/
section Part

/-!
# Shortening frozen tickets

The fixed path and its truncation agree exactly when a stop precedes
the cutoff. When no such stop occurs, the envelope for the acceptance
weight contains every observed continuation factor. Their expectation
is the ordinary pass probability up to the cutoff. At the final level
we keep the terminal bit and there is no truncation error.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Independent Finset
open Rates (d d_pos d_lt d_eq)
open scoped BigOperators Classical

namespace Frozen

def survive : Levels → ℕ → Tape → ℝ
  | [], _, _ => 1
  | _ :: _, 0, _ => 1
  | l :: ls, k+1, z => match pick l (z 0) with
    | none => 0
    | some _ => l.q/d * survive ls k (drop 1 z)

theorem survive_nonneg (ls : Levels) (k : ℕ) (z : Tape) : 0 ≤ survive ls k z := by
  induction ls generalizing k z with
  | nil => exact zero_le_one
  | cons l ls ih =>
    cases k with
    | zero => exact zero_le_one
    | succ k =>
      rw [survive]
      split
      · exact le_rfl
      · exact mul_nonneg (div_pos l.hq d_pos).le (ih _ _)

theorem survive_mean {ls : Levels} (hl : ∀ l ∈ ls, Rates.Legal l) (k : ℕ)
    (z : Tape) :
    av ls.length (survive ls k) z = β (ls.take k) := by
  induction ls generalizing k with
  | nil => simp [survive, β]
  | cons l ls ih =>
    cases k with
    | zero =>
      have he : survive (l::ls) 0 = fun _ => 1 := rfl
      simp [he]
    | succ k =>
      have h (t : Ticket) (v : Tape) :
          survive (l::ls) (k+1) (push t v) =
            if pick l t = none then 0 else l.q/d * survive ls k v := by
        rw [survive]
        change (match pick l t with
          | none => 0
          | some _ => l.q/d * survive ls k v) = _
        cases pick l t <;> simp
      rw [List.length_cons, av_split l (hl l (by simp)).1 ls.length (fun _ => 0)
        (fun v => l.q/d * survive ls k v) _ h, av_const, av_mul,
        ih (fun i hi => hl i (by simp [hi])), List.take_succ_cons, beta_cons]
      have := d_pos
      field_simp
      ring

theorem eq_or_survive {ls : Levels} (hl : ∀ l ∈ ls, Rates.Legal l)
    (cut k : ℕ) (z : Tape) :
    Fixed.run ls cut (path ls z) = Fixed.run ls (min k cut) (path ls z) ∨
      fade ls z ≤ survive ls k z := by
  induction ls generalizing cut k z with
  | nil => exact Or.inr le_rfl
  | cons l ls ih =>
    cases k with
    | zero => exact Or.inr (fade_le hl z)
    | succ k =>
      cases cut with
      | zero => exact Or.inl rfl
      | succ cut =>
        rw [show min (k + 1) (cut + 1) = min k cut + 1 by omega, Fixed.run, Fixed.run, path, fade, survive]
        cases he : pick l (z 0) with
        | none =>
          left
          funext b w
          simp [Fixed.step]
        | some i =>
          rcases ih (fun j hj => hl j (by simp [hj])) cut k (drop 1 z) with heq | hle
          · left
            rw [heq]
          · exact Or.inr (mul_le_mul_of_nonneg_left hle (div_pos l.hq d_pos).le)

theorem shorten_at {bs : List Levels} (hv : Valid bs) (cut k : ℕ)
    (z : Tape) (b : Bool) :
    (𝔼 w, |weight bs z * (Fixed.run bs.flatten cut (path bs.flatten z) b w -
      Fixed.run bs.flatten (min k cut) (path bs.flatten z) b w)|) ≤
        (2^24 * 2) * survive bs.flatten k z := by
  rcases eq_or_survive (valid_legal hv) cut k z with he | hp
  · have := survive_nonneg bs.flatten k z
    simp only [he, sub_self, mul_zero, abs_zero, Fintype.expect_const]
    positivity
  · have h (w : Sample bs.flatten) :
        |weight bs z * (Fixed.run bs.flatten cut (path bs.flatten z) b w -
          Fixed.run bs.flatten (min k cut) (path bs.flatten z) b w)| ≤
        weight bs z * (Fixed.run bs.flatten cut (path bs.flatten z) b w +
          Fixed.run bs.flatten (min k cut) (path bs.flatten z) b w) := by
      rw [abs_mul, abs_of_nonneg (weight_bounds hv z).1]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (Fixed.run_nn ..), abs_of_nonneg (Fixed.run_nn ..)]))
        (weight_bounds hv z).1
    refine (Tree.avg_le h).trans ?_
    rw [← mul_expect, expect_add_distrib, Fixed.run_avg, Fixed.run_avg]
    linarith only [weight_le hv z,hp]

theorem shorten {bs : List Levels} (hv : Valid bs) (cut k : ℕ)
    (z : Tape) (b : Bool) :
    av bs.flatten.length (fun v => 𝔼 w, |weight bs v *
      (Fixed.run bs.flatten cut (path bs.flatten v) b w -
        Fixed.run bs.flatten (min k cut) (path bs.flatten v) b w)|) z ≤
        (2^24 * 2) * β (bs.flatten.take k) := by
  refine (av_le _ _ (fun v => shorten_at hv cut k v b)).trans_eq ?_
  rw [av_mul, survive_mean (valid_legal hv)]

end Frozen

/-- Uniform in the schedule, cutoff, pulse location and incoming state.
The first cost is a sum over all possible observed run lengths. -/
theorem frozen_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ bs : List Levels, Valid bs →
      ∀ cut k : ℕ, k ≤ bs.flatten.length → ∀ b : Bool,
        let ls := bs.flatten
        let cut' := if k = ls.length then cut else min k cut
        (av ls.length (fun v => 𝔼 w,
          (weight bs v * Fixed.run ls cut' (path ls v) b w)^2) 0 ≤
          C * ∑ i ∈ range (k+1), ((ls.take i).map fun l => l.M*l.q^2/(2*d)).prod) ∧
        (av ls.length (fun v => 𝔼 w, |weight bs v *
          (Fixed.run ls cut (path ls v) b w - Fixed.run ls cut' (path ls v) b w)|) 0 ≤
          if k = ls.length then 0 else C * β (ls.take k)) := by
  refine ⟨(2^24)^2 * 8, by norm_num, ?_⟩
  intro bs hv cut k hk b
  dsimp only
  constructor
  · refine Frozen.second hv _ k hk ?_ 0 b
    split
    · exact Or.inr (by assumption)
    · exact Or.inl (min_le_left _ _)
  · by_cases he : k = bs.flatten.length
    · simp [he]
    · rw [if_neg he, if_neg he]
      exact (Frozen.shorten hv cut k 0 b).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (beta_pos _).le)

end CDS.Pulse.Roll

end

end Part

/- Pulse.CompareLocal -/
section Part

/-!
# Local estimates after a partial ticket average

Averaging the intervening block normalizes the tail law for every fixed
suffix of the proposal. Jensen's inequality carries the two frozen
estimates over to the partial average. The estimates are uniform in the
pulse location, pulse probability and incoming state.
-/


noncomputable section

namespace CDS.Pulse.Roll.Compare
open Independent Finset
open Rates (W d)
open scoped BigOperators Classical

abbrev Column (B : Levels) := Tape → Bool → Sample B → ℝ

variable {B : Levels} {Q : List Levels} {p m e : ℝ} {k n : ℕ}

def clip (B : Levels) (k cut : ℕ) := if k = B.length then cut else min k cut

def partialLaw (Q : List Levels) (cut : ℕ) : Column Q.flatten :=
  kernel Q.flatten cut W (weight Q)

def localLaw (Q : List Levels) (cut : ℕ) (p : ℝ) : Column Q.flatten :=
  blend Q.flatten cut p W (weight Q)

def shortLaw (Q : List Levels) (cut : ℕ) (p : ℝ) (k : ℕ) : Column Q.flatten :=
  fun z b w =>
    (1-p)*partialLaw Q (clip Q.flatten k (Q.flatten.length+1)) z b w +
    p*partialLaw Q (clip Q.flatten k cut) z b w

def second (F : Column B) (b : Bool) (z : Tape) := 𝔼 w, (F z b w)^2
def loss (F S : Column B) (b : Bool) (z : Tape) := 𝔼 w, |F z b w - S z b w|

structure Estimate (n : ℕ) (F S : Column B) (m e : ℝ) : Prop where
  nn : ∀ z b w, 0 ≤ F z b w
  full : ∀ z b, (𝔼 w, F z b w) = 1
  short : ∀ z b, (𝔼 w, S z b w) = 1
  moment : ∀ b, av n (second S b) 0 ≤ m
  truncate : ∀ b, av n (loss F S b) 0 ≤ e

theorem normalized_tail (hv : Valid Q) (hq : Q ≠ []) (z : Tape) : av W (weight Q) z = 1 := by
  cases Q with
  | nil => contradiction
  | cons L Q =>
    have h := normalized hv 0 z
    rwa [(hv L (by simp)).1, Nat.add_zero] at h

theorem width_le (hv : Valid Q) (hq : Q ≠ []) : W ≤ Q.flatten.length := by
  cases Q with
  | nil => contradiction
  | cons L Q => rw [List.flatten_cons,List.length_append,(hv L (by simp)).1]; omega

theorem partial_mean (hv : Valid Q) (hq : Q ≠ []) (cut : ℕ) (z : Tape) (b : Bool) :
    (𝔼 w, partialLaw Q cut z b w) = 1 :=
  kernel_mean _ _ _ _ _ (normalized_tail hv hq z) _

theorem partial_second (hv : Valid Q) (hq : Q ≠ []) (cut : ℕ) (b : Bool) :
    av (Q.flatten.length-W) (second (partialLaw Q cut) b) 0 ≤
      av Q.flatten.length (fun v =>
        𝔼 w, (weight Q v * Fixed.run Q.flatten cut (path Q.flatten v) b w)^2) 0 := by
  let f (z : Tape) (w : Sample Q.flatten) :=
    weight Q z * Fixed.run Q.flatten cut (path Q.flatten z) b w
  have ht (z : Tape) : second (partialLaw Q cut) b z ≤ av W (fun v => 𝔼 w, (f v w)^2) z := by
    rw [av_expect]
    exact Tree.avg_le (fun w => av_sq W (fun v => f v w) z)
  refine (av_le _ _ ht).trans_eq ?_
  rw [← av_append, Nat.add_sub_of_le (width_le hv hq)]

theorem partial_loss (hv : Valid Q) (hq : Q ≠ []) (cut k : ℕ) (b : Bool) :
    av (Q.flatten.length-W) (loss (partialLaw Q cut) (partialLaw Q (clip Q.flatten k cut)) b) 0 ≤
      av Q.flatten.length (fun v => 𝔼 w, |weight Q v *
        (Fixed.run Q.flatten cut (path Q.flatten v) b w -
          Fixed.run Q.flatten (clip Q.flatten k cut) (path Q.flatten v) b w)|) 0 := by
  let f (z : Tape) (w : Sample Q.flatten) :=
    weight Q z * (Fixed.run Q.flatten cut (path Q.flatten z) b w -
      Fixed.run Q.flatten (clip Q.flatten k cut) (path Q.flatten z) b w)
  have ht (z : Tape) : loss (partialLaw Q cut) (partialLaw Q (clip Q.flatten k cut)) b z ≤
      av W (fun v => 𝔼 w, |f v w|) z := by
    rw [av_expect]
    refine Tree.avg_le (fun w => ?_)
    have h := av_abs W (fun v => f v w) z
    simp only [f, mul_sub, av_sub] at h
    simpa only [partialLaw, kernel, mul_sub, f] using h
  refine (av_le _ _ ht).trans_eq ?_
  rw [← av_append, Nat.add_sub_of_le (width_le hv hq)]

theorem mix_square (hp : p ∈ Set.Icc (0:ℝ) 1) (x y : ℝ) :
    ((1-p)*x + p*y)^2 ≤ (1-p)*x^2 + p*y^2 := by
  linarith only [mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg (x-y))]

theorem mix_loss (hp : p ∈ Set.Icc (0:ℝ) 1) (x y u v : ℝ) :
    |(1-p)*x + p*y - ((1-p)*u + p*v)| ≤ (1-p)*|x-u| + p*|y-v| := by
  rw [show (1-p)*x + p*y - ((1-p)*u + p*v) =
    (1-p)*(x-u) + p*(y-v) by ring]
  refine (abs_add_le ..).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2), abs_of_nonneg hp.1]

theorem mix_av (hp : p ∈ Set.Icc (0:ℝ) 1)
    {f g h : Tape → ℝ} (hf : av n f 0 ≤ m) (hg : av n g 0 ≤ m)
    (hh : ∀ z, h z ≤ (1-p)*f z + p*g z) :
    av n h 0 ≤ m := by
  refine (av_le n 0 hh).trans ?_
  rw [av_add, av_mul, av_mul]
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left hg hp.1]

theorem local_estimate (hv : Valid Q) (hq : Q ≠ []) (cut : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ c : ℕ, ∀ b : Bool,
      (av Q.flatten.length (fun v => 𝔼 w,
        (weight Q v * Fixed.run Q.flatten (clip Q.flatten k c) (path Q.flatten v) b w)^2) 0 ≤ m) ∧
      (av Q.flatten.length (fun v => 𝔼 w, |weight Q v *
        (Fixed.run Q.flatten c (path Q.flatten v) b w -
          Fixed.run Q.flatten (clip Q.flatten k c) (path Q.flatten v) b w)|) 0 ≤ e)) :
    Estimate (Q.flatten.length-W) (localLaw Q cut p) (shortLaw Q cut p k) m e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z b w
    exact blend_nn _ _ hp _ _ _ (fun v => (weight_bounds hv v).1) b w
  · intro z b
    exact blend_mean _ _ _ _ _ _ (normalized_tail hv hq z) b
  · intro z b
    simp only [shortLaw, expect_add_distrib, ← mul_expect, partial_mean hv hq]
    ring
  · intro b
    have hsq (c : ℕ) := (partial_second hv hq (clip Q.flatten k c) b).trans (h c b).1
    refine mix_av hp (hsq (Q.flatten.length+1)) (hsq cut) ?_
    intro z
    unfold second shortLaw
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact Tree.avg_le (fun w => mix_square hp _ _)
  · intro b
    have hab (c : ℕ) := (partial_loss hv hq c k b).trans (h c b).2
    refine mix_av hp (hab (Q.flatten.length+1)) (hab cut) ?_
    intro z
    unfold loss shortLaw
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    exact Tree.avg_le (fun w => mix_loss hp _ _ _ _)

end CDS.Pulse.Roll.Compare

end

end Part

/- Pulse.CompareUpdate -/
section Part

/-!
# Comparing one ticket with its fresh average

The resampled law dominates the actual law up to the number of tickets.
For each fixed suffix we bound the shortened square and the absolute
truncation error in both incoming states together. Averaging this bound
over all suffixes costs a constant because replacement of one uniform
coordinate preserves the product law.
-/


noncomputable section

namespace CDS.Pulse.Roll.Compare
open Independent Finset
open scoped BigOperators Classical

variable {B : Levels} {i n : ℕ} {m e : ℝ} {F S : Column B}

def fresh (i : ℕ) (F : Column B) : Column B :=
  fun z b w => 𝔼 t, F (Function.update z i t) b w

def delta (i : ℕ) (S : Column B) : Column B :=
  fun z b w => S z b w - fresh i S z b w

theorem fresh_mean (i : ℕ) (hf : ∀ z b, (𝔼 w, F z b w) = 1) (z : Tape) (b : Bool) :
    (𝔼 w, fresh i F z b w) = 1 := by
  unfold fresh
  rw [expect_comm]
  simp only [hf, Fintype.expect_const]

theorem fresh_nn (i : ℕ) (hf : ∀ z b w, 0 ≤ F z b w) (z : Tape) (b : Bool)
    (w : Sample B) : 0 ≤ fresh i F z b w := Tree.avg_nonneg (fun _ => hf _ b w)

theorem fresh_ratio (i : ℕ) (hf : ∀ z b w, 0 ≤ F z b w) (z : Tape) (b : Bool)
    (w : Sample B) : F z b w ≤ 2^24 * fresh i F z b w := by
  have h := Tree.avg_entry_le (f := fun t => F (Function.update z i t) b w)
    (fun _ => hf _ b w) (z i)
  rw [Function.update_eq_self, Disclosure.card_bits, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

theorem delta_mean (i : ℕ) (hs : ∀ z b, (𝔼 w, S z b w) = 1) (z : Tape) (b : Bool) :
    (𝔼 w, delta i S z b w) = 0 := by
  unfold delta
  rw [expect_sub_distrib, hs, fresh_mean i hs, sub_self]

def both (f : Bool → Tape → ℝ) (z : Tape) := f false z + f true z

def charge (i : ℕ) (f : Bool → Tape → ℝ) (z : Tape) :=
  both f z + (𝔼 t, both f (Function.update z i t))

theorem charge_le (hi : i < n) {f : Bool → Tape → ℝ} (hf : ∀ b, av n (f b) 0 ≤ m) :
    av n (charge i f) 0 ≤ 4*m := by
  unfold charge
  rw [av_add, av_update n i hi]
  unfold both
  rw [av_add]
  linarith only [hf false, hf true]

theorem charge_ge (i : ℕ) {f : Bool → Tape → ℝ} (hf : ∀ b z, 0 ≤ f b z)
    (z : Tape) (b : Bool) :
    f b z + (𝔼 t, f b (Function.update z i t)) ≤ charge i f z := by
  have h (v : Tape) : f b v ≤ both f v := by
    cases b
    · exact le_add_of_nonneg_right (hf true _)
    · exact le_add_of_nonneg_left (hf false _)
  exact add_le_add (h z) (Tree.avg_le (fun _ => h _))

theorem fresh_second (i : ℕ) (S : Column B) (z : Tape) (b : Bool) :
    second (fresh i S) b z ≤ 𝔼 t, second S b (Function.update z i t) := by
  unfold second fresh
  rw [expect_comm (ι := Ticket)]
  exact Tree.avg_le (fun w => Tree.avg_sq (fun t => S (Function.update z i t) b w))

theorem delta_second (i : ℕ) (S : Column B) (z : Tape) (b : Bool) :
    (𝔼 w, (delta i S z b w)^2) ≤ 2 * charge i (second S) z := by
  have h (w : Sample B) :
      (delta i S z b w)^2 ≤ 2 * ((S z b w)^2 + (fresh i S z b w)^2) := by
    unfold delta
    linarith only [sq_nonneg (S z b w + fresh i S z b w)]
  refine (Tree.avg_le h).trans ?_
  rw [← mul_expect, expect_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (add_le_add le_rfl (fresh_second i S z b)).trans
    (charge_ge i (f := second S) (fun _ _ => Tree.avg_nonneg fun _ => sq_nonneg _) z b)

theorem fresh_loss (i : ℕ) (F S : Column B) (z : Tape) (b : Bool) :
    loss (fresh i F) (fresh i S) b z ≤ 𝔼 t, loss F S b (Function.update z i t) := by
  unfold loss fresh
  rw [expect_comm (ι := Ticket)]
  refine Tree.avg_le (fun w => ?_)
  rw [← expect_sub_distrib]
  exact Disclosure.abs_avg _

theorem delta_loss (i : ℕ) (F S : Column B) (z : Tape) (b : Bool) :
    (𝔼 w, |F z b w - fresh i F z b w - delta i S z b w|) ≤ charge i (loss F S) z := by
  have h (w : Sample B) :
      |F z b w - fresh i F z b w - delta i S z b w| ≤
        |F z b w - S z b w| + |fresh i F z b w - fresh i S z b w| := by
    rw [delta, sub_sub_sub_comm]
    exact abs_sub _ _
  refine (Tree.avg_le h).trans ?_
  rw [expect_add_distrib]
  exact (add_le_add le_rfl (fresh_loss i F S z b)).trans
    (charge_ge i (f := loss F S) (fun _ _ => Tree.avg_nonneg fun _ => abs_nonneg _) z b)

end CDS.Pulse.Roll.Compare

end

end Part

/- Pulse.Independent.Score -/
section Part

/-!
# Bounded tests for the first zero comparison

A quadratic test with coefficient `a` has score `2a(f-g)-a²g`. Its optimum
equals the chi-squared integrand, and a likelihood ratio cap allows bounded
coefficients. The bounded tests compare a full and a shortened difference
without dividing by their densities. We will apply the cap only once, on
the actual complete transcript.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

def score (a f g : ℝ) : ℝ := 2 * a * (f - g) - a^2 * g

def Tests {A : Type} [Fintype A] (R : ℝ) (f g : A → ℝ) (W : ℝ) : Prop :=
  ∀ a : A → ℝ, (∀ x, |a x| ≤ R) → (𝔼 x, score (a x) (f x) (g x)) ≤ W

theorem score_floor (a f g : ℝ) (hg : 0 < g) :
    score a f g ≤ (f - g)^2 / g := by
  rw [le_div_iff₀ hg, score]
  linarith only [sq_nonneg (f - g - a*g)]

theorem score_shift {a R : ℝ} (f g h : ℝ) (ha : |a| ≤ R) :
    score a f g ≤ score a h g + 2 * R * |f - h| := by
  have he : a * (f-h) ≤ R * |f-h| :=
    (le_abs_self _).trans ((abs_mul a (f-h)).le.trans
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
  unfold score
  linarith only [he]

theorem score_scale {q b : ℝ} (a f g : ℝ) (hb : 0 ≤ b) :
    score a (b + q * f) (b + q * g) ≤ q * score a f g := by
  unfold score
  linarith only [mul_nonneg (sq_nonneg a) hb]

theorem score_ratio {f g R : ℝ} (hr : 1 ≤ R) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hfg : f ≤ R * g) : |(f-g) / g| ≤ R := by
  rcases hg.eq_or_lt with hz | hp
  · rw [← hz, div_zero, abs_zero]
    linarith
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hr hg]

theorem score_optimum (f g : ℝ) :
    score ((f-g)/g) f g = (f-g)^2 / g := by
  by_cases hg : g = 0
  · simp [score,hg]
  unfold score
  field_simp
  ring

variable {A : Type} [Fintype A] {f g h : A → ℝ} {R W e : ℝ}

theorem Tests.chi_bound (t : Tests R f g W) (hr : 1 ≤ R)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hrat : ∀ x, f x ≤ R * g x) :
    (𝔼 x, (f x - g x)^2 / g x) ≤ W := by
  simpa only [score_optimum] using t (fun x => (f x - g x) / g x)
    (fun x => score_ratio hr (hf x) (hg x) (hrat x))

theorem Tests.of_l1 (hr : 0 ≤ R) (hg : ∀ x, 0 ≤ g x)
    (he : (𝔼 x, |f x - g x|) ≤ e) : Tests R f g (2 * R * e) := by
  intro a ha
  have h (x : A) : score (a x) (f x) (g x) ≤ 2 * R * |f x - g x| := by
    have := score_shift (f x) (g x) (g x) (ha x)
    unfold score at *
    linarith only [this,mul_nonneg (sq_nonneg (a x)) (hg x)]
  refine (Tree.avg_le h).trans ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem Tests.change (t : Tests R h g W) (hr : 0 ≤ R)
    (he : (𝔼 x, |f x - h x|) ≤ e) : Tests R f g (W + 2 * R * e) := by
  intro a ha
  refine (Tree.avg_le (fun x => score_shift (f x) (g x) (h x) (ha x))).trans ?_
  rw [expect_add_distrib, ← mul_expect]
  exact add_le_add (t a ha) (mul_le_mul_of_nonneg_left he (by positivity))

theorem Tests.mono {W' : ℝ} (t : Tests R f g W) (hw : W ≤ W') : Tests R f g W' :=
  fun a ha => (t a ha).trans hw

theorem Tests.scale {q : ℝ} (t : Tests R f g W) (hq : 0 ≤ q) {b : A → ℝ}
    (hb : ∀ x, 0 ≤ b x) :
    Tests R (fun x => b x + q*f x) (fun x => b x + q*g x) (q*W) := by
  intro a ha
  refine (Tree.avg_le (fun x => score_scale (q := q) (a x) (f x) (g x) (hb x))).trans ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (t a ha) hq

variable [Nonempty A]

theorem Tests.coord {I : Type} [Fintype I] [DecidableEq I] (t : Tests R f g W)
    (i : I) : Tests R (fun v : I → A => f (v i)) (fun v => g (v i)) W := by
  intro a ha
  rw [← Tree.avg_replace i]
  refine expect_le univ_nonempty (fun z _ => ?_)
  simpa only [Function.update_self] using
    t (fun x => a (Function.update z i x)) (fun x => ha _)

theorem Level.test_step (l : Level) {f g : Bool → A → ℝ}
    (hf : ∀ h, (𝔼 x, f h x) = 1) (hg : ∀ h, (𝔼 x, g h x) = 1)
    (hn : ∀ h a, 0 ≤ g h a) (h : Bool)
    (t : Tests R (f h) (g h) W)
    {D : ℝ} (hd : (𝔼 a, (f (!h) a - g (!h) a)^2) ≤ D) :
    Tests R (l.node f h) (l.node g h) (l.v * W + l.Q * l.c^2 / l.stop * D) := by
  intro a ha
  have h₀ : (𝔼 z, score (a (none,z)) (l.node f h (none,z)) (l.node g h (none,z))) ≤
      l.c^2 * (l.r * D) / l.stop := by
    have hp (z : l.Label → A) : 0 < l.node g h (none,z) :=
      add_pos_of_pos_of_nonneg l.stop_pos
        (mul_nonneg l.c_pos.le (sum_nonneg fun _ _ => hn _ _))
    refine (Tree.avg_le (fun z => score_floor (a (none,z)) (l.node f h (none,z))
      _ (hp z))).trans ((l.weighted_zero hf hg hn h).trans ?_)
    have := l.stop_pos
    gcongr
  have h₁ (i : l.Label) :
      (𝔼 z, score (a (some i,z)) (l.node f h (some i,z)) (l.node g h (some i,z))) ≤ l.c * W := by
    simpa only [zero_add, node] using
      (t.coord i).scale l.c_pos.le (b := fun _ => 0) (fun _ => le_rfl)
        (fun z => a (some i,z)) (fun _ => ha _)
  refine (l.avg_le h₀ h₁).trans_eq ?_
  rw [← l.Q_c, Q]
  ring

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.LiftCost -/
section Part

/-!
# Transport along the averaged prefix

Three contractions play different roles. Absolute error contracts by
`q`, the unweighted square by `q²/(2Q)` and the weighted score along a path
with no zero by `q/2`. The cost of the first zero can be expressed relative
to the unweighted product by a scalar recursion.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

theorem Level.l1_step (l : Level) {A : Type} [Fintype A] [Nonempty A]
    {f g : Bool → A → ℝ} {e : ℝ} (he : ∀ h, (𝔼 x, |f h x - g h x|) ≤ e) (h : Bool) :
    (𝔼 x, |l.node f h x - l.node g h x|) ≤ l.q * e := by
  have h₀ : (𝔼 z, |l.node f h (none,z) - l.node g h (none,z)|) ≤ l.c * (l.r * e) := by
    have ep (z : l.Label → A) :
        |l.node f h (none,z) - l.node g h (none,z)| ≤
          l.c * ∑ i, |f (!h) (z i) - g (!h) (z i)| := by
      simp only [node, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib,
        abs_mul, abs_of_pos l.c_pos]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) l.c_pos.le
    refine (Tree.avg_le ep).trans ?_
    rw [← mul_expect, expect_sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ l.c_pos.le
    have aux (j : l.Label) := Tree.avg_coord j (fun a => |f (!h) a - g (!h) a|)
    simp only [aux, sum_const, card_univ, Label, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (he _) l.r_pos.le
  have h₁ (i : l.Label) :
      (𝔼 z, |l.node f h (some i,z) - l.node g h (some i,z)|) ≤ l.c * e := by
    simp only [node, ← mul_sub, abs_mul, abs_of_pos l.c_pos, ← mul_expect]
    rw [Tree.avg_coord i (fun x => |f h x - g h x|)]
    exact mul_le_mul_of_nonneg_left (he _) l.c_pos.le
  refine (l.avg_le h₀ h₁).trans_eq ?_
  calc
    _ = 2 * (l.Q * l.c) * e := by rw [Q]; ring
    _ = _ := by rw [l.Q_c, v]; ring

variable {tail : List Level} {f g : Bool → Sample tail → ℝ} {e M R W : ℝ}

theorem lift_l1 (pre : List Level)
    (he : ∀ h, (𝔼 x, |f h x - g h x|) ≤ e) (h : Bool) :
    (𝔼 x, |lift pre tail f h x - lift pre tail g h x|) ≤
      (pre.map Level.q).prod * e := by
  induction pre generalizing h with
  | nil => rw [List.map_nil, List.prod_nil, one_mul]; exact he h
  | cons l ls ih =>
    refine (l.l1_step ih h).trans_eq ?_
    rw [List.map_cons, List.prod_cons, mul_assoc]

theorem lift_l2 (pre : List Level)
    (hf : ∀ h, (𝔼 x, f h x) = 1) (hg : ∀ h, (𝔼 x, g h x) = 1)
    (hm : ∀ h, (𝔼 x, (f h x - g h x)^2) ≤ M) (h : Bool) :
    (𝔼 x, (lift pre tail f h x - lift pre tail g h x)^2) ≤
      (pre.map varFactor).prod * M := by
  induction pre generalizing h with
  | nil => rw [List.map_nil, List.prod_nil, one_mul]; exact hm h
  | cons l ls ih =>
    refine (l.diff_sq (lift_mean ls hf) (lift_mean ls hg) ih h).trans_eq ?_
    rw [List.map_cons, List.prod_cons, varFactor]
    ring

def centers : List Level → ℝ
  | [] => 0
  | l :: ls => 1 / (2 * l.stop) + (l.Q / l.q) * centers ls

theorem Level.weighted_factor (l : Level) : l.v = varFactor l * (l.Q / l.q) := by
  rw [varFactor_eq, v]
  have := l.Q_pos
  have := l.hq
  field_simp

theorem Level.center_factor (l : Level) :
    l.Q * l.c^2 / l.stop = varFactor l * (1 / (2 * l.stop)) := by
  rw [varFactor]
  ring

theorem lift_tests (pre : List Level)
    (hf : ∀ h, (𝔼 x, f h x) = 1) (hg : ∀ h, (𝔼 x, g h x) = 1)
    (hn : ∀ h x, 0 ≤ g h x)
    (ht : ∀ h, Tests R (f h) (g h) W)
    (hm : ∀ h, (𝔼 x, (f h x - g h x)^2) ≤ M) (h : Bool) :
    Tests R (lift pre tail f h) (lift pre tail g h)
      (V pre * W + (pre.map varFactor).prod * centers pre * M) := by
  induction pre generalizing h with
  | nil => simpa only [lift, centers, V, List.map_nil, List.prod_nil, one_mul,
      zero_mul, add_zero] using ht h
  | cons l ls ih =>
    refine (l.test_step (lift_mean ls hf) (lift_mean ls hg) (lift_nn ls hn) h
      (ih h) (lift_l2 ls hf hg hm (!h))).mono (le_of_eq ?_)
    rw [List.map_cons, List.prod_cons, centers, V_cons, l.weighted_factor, l.center_factor]
    ring

theorem V_le (pre : List Level) : V pre ≤ (pre.map Level.q).prod := by
  induction pre with
  | nil => exact le_rfl
  | cons l ls ih =>
    rw [V_cons, List.map_cons, List.prod_cons]
    exact mul_le_mul (by unfold Level.v; linarith [l.hq]) ih (V_pos _).le l.hq.le

theorem varFactor_prod_pos (pre : List Level) : 0 < (pre.map varFactor).prod := by
  induction pre with
  | nil => exact zero_lt_one
  | cons l ls ih => exact mul_pos (varFactor_pos l) ih

theorem q_prod_pos (pre : List Level) : 0 < (pre.map Level.q).prod :=
  (V_pos pre).trans_le (V_le pre)

theorem centers_bound {B K : ℝ} {pre : List Level} (hb : 0 ≤ B)
    (hs : ∀ l ∈ pre, 1 ≤ B * l.stop)
    (hp : ∀ xs ys, pre = xs ++ ys → ρ xs ≤ K * (xs.map Level.q).prod) :
    centers pre ≤ B * K / 2 * pre.length := by
  induction pre generalizing K with
  | nil => simp [centers]
  | cons l ls ih =>
    have hk : 1 ≤ K := by simpa [ρ] using hp [] (l :: ls) rfl
    have hs' : ∀ l ∈ ls, 1 ≤ B * l.stop := fun i hi => hs i (List.mem_cons_of_mem _ hi)
    have hp' : ∀ xs ys, ls = xs ++ ys → ρ xs ≤ K * l.q / l.Q * (xs.map Level.q).prod := by
      intro xs ys he
      have := hp (l :: xs) ys (by rw [he]; rfl)
      rw [ρ_cons, List.map_cons, List.prod_cons] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ l.Q_pos]
      linarith only [this]
    have h₀ : 1 / (2 * l.stop) ≤ B * K / 2 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) l.stop_pos)]
      linarith only [hs l (by simp), mul_le_mul_of_nonneg_right hk (mul_nonneg hb l.stop_pos.le)]
    rw [centers, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (add_le_add h₀ (mul_le_mul_of_nonneg_left (ih hs' hp') (div_pos l.Q_pos l.hq).le)).trans_eq ?_
    have := l.Q_pos
    have := l.hq
    field_simp
    ring

end CDS.Pulse.Independent

end

end Part

/- Pulse.Independent.Transport -/
section Part

/-!
# First-zero transport for the packed-ticket comparison

The full conditional density and its one-ticket average may both vanish.
We optimize over bounded tests only after paying for the shortened
difference. Thus the local comparison needs no lower bound on the full
conditional density and no ratio bound on the shortened difference.
-/



noncomputable section

open Finset
open scoped BigOperators

namespace CDS.Pulse.Independent

variable {pre tail : List Level} {γ u B K R M e W : ℝ}
  {F G D : Bool → Sample tail → ℝ} {H : Bool → Sample (pre ++ tail) → ℝ}

theorem through_tests (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hH : ∀ b z, 0 ≤ H b z) (hw : 0 ≤ W)
    (ht : ∀ b, Tests R (lift pre tail F b) (lift pre tail G b) W)
    (h : Bool) :
    Tests R (through pre tail γ u H F h) (through pre tail γ u H G h) W := by
  have t (b : Bool) (k : ℝ) (hk : 0 ≤ k) :
      Tests R (fun x => k + γ * ((1-u) * lift pre tail F b x + u * H b x))
        (fun x => k + γ * ((1-u) * lift pre tail G b x + u * H b x)) W := by
    have tq := (ht b).scale (sub_nonneg.mpr hu') (b := fun z => u * H b z)
      (fun z => mul_nonneg hu (hH b z))
    have tc := tq.scale hg (b := fun _ => k) (fun _ => hk)
    have hq : γ * ((1-u)*W) ≤ W := by
      exact (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hu') hw) hg').trans
        (mul_le_of_le_one_left hw (by linarith))
    simpa only [add_comm (u * H b _) _] using tc.mono hq
  intro a ha
  rw [Tree.avg_prod, avg_bool]
  have h₀ := t (!h) (2 * (1-γ)) (by linarith) (fun z => a (false,z)) (fun _ => ha _)
  have h₁ := t h 0 le_rfl (fun z => a (true,z)) (fun _ => ha _)
  simp only [zero_add] at h₁
  simp only [through, enter, Bool.false_eq_true, ite_false, ite_true]
  linarith only [h₀,h₁]

/-- Shortening only changes the signed difference. Add it to the full
denominator to obtain an auxiliary signed numerator of mean one. -/
theorem short_tests (hr : 0 ≤ R)
    (fnn : ∀ b z, 0 ≤ F b z) (gnn : ∀ b z, 0 ≤ G b z)
    (fm : ∀ b, (𝔼 z, F b z) = 1) (gm : ∀ b, (𝔼 z, G b z) = 1)
    (dm : ∀ b, (𝔼 z, D b z) = 0)
    (ds : ∀ b, (𝔼 z, (D b z)^2) ≤ M)
    (de : ∀ b, (𝔼 z, |F b z - G b z - D b z|) ≤ e)
    (pre : List Level) (h : Bool) :
    Tests R (lift pre tail F h) (lift pre tail G h)
      (V pre * (2 * R * (2 + e)) + (pre.map varFactor).prod * centers pre * M +
        2 * R * ((pre.map Level.q).prod * e)) := by
  let L (b : Bool) (z : Sample tail) := G b z + D b z
  have lm (b : Bool) : (𝔼 z, L b z) = 1 := by
    simp only [L, expect_add_distrib, gm, dm, add_zero]
  have ls (b : Bool) : (𝔼 z, (L b z - G b z)^2) ≤ M := by
    simpa only [L, add_sub_cancel_left] using ds b
  have le (b : Bool) : (𝔼 z, |F b z - L b z|) ≤ e := by
    simpa only [L, ← sub_sub] using de b
  have lt (b : Bool) : Tests R (L b) (G b) (2 * R * (2 + e)) := by
    refine Tests.of_l1 hr (gnn b) ?_
    have h (z : Sample tail) :
        |L b z - G b z| ≤ F b z + G b z + |F b z - L b z| := by
      refine (abs_sub_le (L b z) (F b z) (G b z)).trans ?_
      rw [abs_sub_comm (L b z), add_comm (F b z + G b z)]
      exact add_le_add le_rfl ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (fnn b z),
        abs_of_nonneg (gnn b z)]))
    refine (Tree.avg_le h).trans ?_
    rw [expect_add_distrib, expect_add_distrib, fm, gm]
    linarith only [le b]
  exact (lift_tests pre lm gm gnn lt ls h).change hr (lift_l1 pre le h)

def transportCost (pre : List Level) (B K R M e : ℝ) : ℝ :=
  B * K * (pre.length + 1 : ℝ) * (pre.map varFactor).prod * M +
    4 * R * V pre + 4 * R * (pre.map Level.q).prod * e

theorem transport_tests (hb : 0 ≤ B)
    (hs : ∀ l ∈ pre, 1 ≤ B * l.stop)
    (hp : ∀ xs ys, pre = xs ++ ys → ρ xs ≤ K * (xs.map Level.q).prod)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hH : ∀ b z, 0 ≤ H b z) (hr : 1 ≤ R)
    (fnn : ∀ b z, 0 ≤ F b z) (gnn : ∀ b z, 0 ≤ G b z)
    (fm : ∀ b, (𝔼 z, F b z) = 1) (gm : ∀ b, (𝔼 z, G b z) = 1)
    (dm : ∀ b, (𝔼 z, D b z) = 0)
    (ds : ∀ b, (𝔼 z, (D b z)^2) ≤ M)
    (de : ∀ b, (𝔼 z, |F b z - G b z - D b z|) ≤ e)
    (h : Bool) :
    Tests R (through pre tail γ u H F h) (through pre tail γ u H G h)
      (transportCost pre B K R M e) := by
  have hk : 1 ≤ K := by simpa [ρ] using hp [] pre rfl
  have hr' : 0 ≤ R := by linarith
  have hk' : 0 ≤ K := by linarith
  have hm := (Tree.avg_nonneg (fun z => sq_nonneg (D false z))).trans (ds false)
  have he := (Tree.avg_nonneg (fun z => abs_nonneg (F false z - G false z - D false z))).trans
    (de false)
  have hv := V_pos pre
  have hq := q_prod_pos pre
  have hw := varFactor_prod_pos pre
  unfold transportCost
  refine through_tests hg hg' hu hu' hH (by positivity) (fun b => ?_) h
  refine (short_tests hr' fnn gnn fm gm dm ds de pre b).mono ?_
  have hcenter : centers pre ≤ B * K * (pre.length + 1 : ℝ) :=
    (centers_bound hb hs hp).trans (by
      linarith only [mul_nonneg hb hk', mul_nonneg (mul_nonneg hb hk')
        (by positivity : 0 ≤ (pre.length : ℝ))])
  linarith only [mul_le_mul_of_nonneg_left hcenter (mul_nonneg hw.le hm),
    mul_le_mul_of_nonneg_left (V_le pre) (mul_nonneg hr' he)]

/-- Use the single-ticket ratio bound only after the leading bit,
including both the pulse and the ordinary path. -/
theorem transport_full (hb : 0 ≤ B)
    (hs : ∀ l ∈ pre, 1 ≤ B * l.stop)
    (hp : ∀ xs ys, pre = xs ++ ys → ρ xs ≤ K * (xs.map Level.q).prod)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hH : ∀ b z, 0 ≤ H b z) (hr : 1 ≤ R)
    (fnn : ∀ b z, 0 ≤ F b z) (gnn : ∀ b z, 0 ≤ G b z)
    (fm : ∀ b, (𝔼 z, F b z) = 1) (gm : ∀ b, (𝔼 z, G b z) = 1)
    (dm : ∀ b, (𝔼 z, D b z) = 0)
    (ds : ∀ b, (𝔼 z, (D b z)^2) ≤ M)
    (de : ∀ b, (𝔼 z, |F b z - G b z - D b z|) ≤ e)
    (h : Bool)
    (ratio : ∀ x, through pre tail γ u H F h x ≤ R * through pre tail γ u H G h x) :
    (𝔼 x, (through pre tail γ u H F h x - through pre tail γ u H G h x)^2 /
      through pre tail γ u H G h x) ≤ transportCost pre B K R M e :=
  (transport_tests hb hs hp hg hg' hu hu' hH hr fnn gnn fm gm dm ds de h).chi_bound hr
    (through_nn hg hg' hu hu' hH fnn h) (through_nn hg hg' hu hu' hH gnn h) ratio

theorem transport (hb : 0 ≤ B)
    (hs : ∀ l ∈ pre, 1 ≤ B * l.stop)
    (hp : ∀ xs ys, pre = xs ++ ys → ρ xs ≤ K * (xs.map Level.q).prod)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hH : ∀ b z, 0 ≤ H b z) (hr : 1 ≤ R)
    (fnn : ∀ b z, 0 ≤ F b z) (gnn : ∀ b z, 0 ≤ G b z)
    (fm : ∀ b, (𝔼 z, F b z) = 1) (gm : ∀ b, (𝔼 z, G b z) = 1)
    (dm : ∀ b, (𝔼 z, D b z) = 0)
    (ds : ∀ b, (𝔼 z, (D b z)^2) ≤ M)
    (de : ∀ b, (𝔼 z, |F b z - G b z - D b z|) ≤ e)
    (h : Bool) (ratio : ∀ b z, F b z ≤ R * G b z) :
    (𝔼 x, (through pre tail γ u H F h x - through pre tail γ u H G h x)^2 /
      through pre tail γ u H G h x) ≤ transportCost pre B K R M e :=
  transport_full hb hs hp hg hg' hu hu' hH hr fnn gnn fm gm dm ds de h
    (through_ratio hg hg' hu hu' hH hr ratio h)

end CDS.Pulse.Independent

end

end Part

/- Pulse.CompareTests -/
section Part

/-!
# Transport after resampling a ticket

The effective-shift tree retains all branches. In particular the
resampling average acts on the entire likelihood, including the leading
bit and all histories discarded by the reader.
-/


noncomputable section

namespace CDS.Pulse.Roll.Compare
open Independent Finset
open Rates (γ γ_pos γ_half)
open scoped BigOperators Classical

variable {A B : Levels} {i n : ℕ} {u K m e : ℝ} {F S : Column B}
  {H : Bool → Sample (A++B) → ℝ}

theorem fresh_through (i : ℕ) (u : ℝ) (H : Bool → Sample (A++B) → ℝ)
    (F : Column B) (h : Bool) (x : Full (A++B)) (z : Tape) :
    (𝔼 t, through A B γ u H (F (Function.update z i t)) h x) =
      through A B γ u H (fresh i F z) h x := by
  unfold through fresh enter
  cases x.1 <;> simp only [ Bool.false_eq_true, ite_false, ite_true,
    expect_add_distrib, Fintype.expect_const, ← mul_expect,
    lift_avg A B (fun t => F (Function.update z i t))]

theorem stop_bound (l : Level) (hl : Rates.Legal l) : 1 ≤ 2^24 * l.stop := by
  have hq := hl.q_lt
  rw [Rates.d_eq] at hq
  have hM : 1 ≤ l.M := by unfold Level.M; simp
  have he : 1 - l.q ≤ l.stop := le_mul_of_one_le_left (sub_pos.mpr l.hq').le hM
  linarith

theorem pointwise (hl : ∀ l ∈ A, Rates.Legal l)
    (hp : ∀ xs ys, A = xs ++ ys → ρ xs ≤ K * (xs.map Level.q).prod)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hH : ∀ b z, 0 ≤ H b z)
    (he : Estimate n F S m e) (h : Bool) (i : ℕ) (z : Tape) :
    (𝔼 w, (through A B γ u H (F z) h w -
          through A B γ u H (fresh i F z) h w)^2 /
          through A B γ u H (fresh i F z) h w) ≤
      transportCost A (2^24) K (2^24)
        (2 * charge i (second S) z) (charge i (loss F S) z) :=
  transport (by positivity) (fun l h => stop_bound l (hl l h)) hp
    γ_pos.le (by linarith [γ_half]) hu.1 hu.2 hH (by norm_num)
    (he.nn z) (fresh_nn i he.nn z) (he.full z) (fresh_mean i he.full z)
    (delta_mean i he.short z) (delta_second i S z) (delta_loss i F S z) h
    (fresh_ratio i he.nn z)

theorem averaged (hl : ∀ l ∈ A, Rates.Legal l)
    (hp : ∀ xs ys, A = xs ++ ys → ρ xs ≤ K * (xs.map Level.q).prod)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hH : ∀ b z, 0 ≤ H b z)
    (he : Estimate n F S m e) (h : Bool) (hi : i < n) :
    av n (fun z => 𝔼 w, (through A B γ u H (F z) h w -
          through A B γ u H (fresh i F z) h w)^2 /
          through A B γ u H (fresh i F z) h w) 0 ≤
      transportCost A (2^24) K (2^24) (8*m) (4*e) := by
  refine (av_le _ _ (pointwise hl hp hu hH he h i)).trans ?_
  have hk : 1 ≤ K := by simpa [ρ] using hp [] A rfl
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have hw := varFactor_prod_pos A
  have hb := q_prod_pos A
  have hm := charge_le hi he.moment
  have ha := charge_le hi he.truncate
  unfold transportCost
  rw [av_add, av_add, av_mul, av_mul, av_const, av_mul]
  have h₁ := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 2^24 * K * (A.length+1:ℝ) * (A.map varFactor).prod)
  have h₂ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * (2:ℝ)^24 *
    (A.map Level.q).prod)
  linarith only [h₁,h₂]

end CDS.Pulse.Roll.Compare

end

end Part

/- Pulse.Rates.Prefix -/
section Part

/-!
# Rates at arbitrary level boundaries

Complete blocks contribute exactly the prescribed slope. Each phase has
at most one partial block in a prefix, whose contribution differs from
the linear prediction by at most twice the fixed block length. This
bound also covers prefixes ending in the middle of any of the mixtures.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent Real

variable {h n : ℕ}

def time (h n : ℕ) : ℝ := n / scale h

theorem time_eq (hh : 0 < h) (n : ℕ) : scale h * time h n = n :=
  mul_div_cancel₀ _ (scale_pos hh).ne'

theorem time_nn (hh : 0 < h) (n : ℕ) : 0 ≤ time h n :=
  div_nonneg (by positivity) (scale_pos hh).le

theorem time_mono (hh : 0 < h) : Monotone (time h) :=
  fun _ _ hle => div_le_div_of_nonneg_right (by exact_mod_cast hle) (scale_pos hh).le

theorem time_end (hh : 0 < h) : time h (levels h).length = K := by
  apply mul_left_cancel₀ (scale_pos hh).ne'
  rw [time_eq hh, length_scaled]

theorem time_le (hh : 0 < h) (hn : n ≤ (levels h).length) : time h n ≤ K :=
  (time_mono hh hn).trans_eq (time_end hh)

theorem sCost_nn (l : Level) : 0 ≤ sCost l := by
  have hr : (1:ℝ) ≤ l.r := by exact_mod_cast l.hr
  have hm : 2 ≤ l.M := by unfold Level.M; linarith
  exact sub_nonneg.mpr (log_two.symm.trans_le
    (logb_le_logb_of_le (by norm_num) (by norm_num) hm))

theorem bCost_nn (l : Level) : 0 ≤ bCost l :=
  neg_nonneg.mpr (logb_neg (by norm_num) l.Q_pos l.Q_lt).le

theorem xCost_nn (l : Level) : 0 ≤ xCost l :=
  neg_nonneg.mpr (logb_neg (by norm_num) l.hq l.hq').le

theorem total_nn {φ : Level → ℝ} (hφ : ∀ l, 0 ≤ φ l) (ls : List Level) : 0 ≤ total φ ls := by
  induction ls with
  | nil => simp
  | cons l ls ih => rw [total_cons]; exact add_nonneg (hφ _) ih

/-- A partial copy cannot cost more than the whole block. -/
theorem period_error {φ : Level → ℝ} (hφ : ∀ l, 0 ≤ φ l)
    {α : List Level} (hlen : α.length = W) {u : ℝ}
    (hu : total φ α = W*u) (hu' : u ≤ 2) (m n : ℕ) :
    |total φ ((List.replicate m α).flatten.take n) -
      u * (min n (m*W) : ℕ)| ≤ 2*W := by
  have hw := W_pos_real
  have hu₀ : 0 ≤ u := nonneg_of_mul_nonneg_right (hu ▸ total_nn hφ α) hw
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons]
    by_cases hn : n ≤ W
    · have hnm : n ≤ (m+1)*W := hn.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      rw [List.take_append_of_le_length (by rw [hlen]; exact hn), min_eq_left hnm]
      have hsum : total φ (α.take n) ≤ W*u := by
        refine (le_add_of_nonneg_right (total_nn hφ (α.drop n))).trans_eq ?_
        rw [← total_append, List.take_append_drop, hu]
      have hnu := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ W by exact_mod_cast hn) hu₀
      have hub := mul_le_mul_of_nonneg_right hu' hw.le
      exact abs_le.mpr ⟨by linarith only [hnu,hub,total_nn hφ (α.take n)],
        by linarith only [hsum,hub,mul_nonneg hu₀ (Nat.cast_nonneg (α:=ℝ) n)]⟩
    · have hn' := le_of_not_ge hn
      rw [List.take_append,List.take_of_length_le (by rw [hlen]; exact hn'),hlen,
        total_append,hu]
      have he : min n ((m+1)*W) = W + min (n-W) (m*W) := by
        rw [Nat.add_mul,one_mul]
        omega
      rw [he,Nat.cast_add]
      convert ih (n-W) using 2
      ring

private theorem cut_width (n l k : ℕ) :
    (↑(min (n-l) k):ℝ) = min (n:ℝ) (↑(l+k:ℕ)) - min (n:ℝ) (l:ℝ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (show min (n-l) k + min n l = min n (l+k) by omega)

private theorem sum_four {r s t v a₁ a₂ a₃ a₄ z : ℝ}
    (hr : |r-a₁| ≤ z) (hs : |s-a₂| ≤ z) (ht : |t-a₃| ≤ z) (hv : |v-a₄| ≤ z) :
    |(r+s+t+v) - (a₁+a₂+a₃+a₄)| ≤ 4*z := by
  rw [abs_le] at *
  constructor <;> linarith

private theorem prediction {n i j k l : ℕ} (hh : 0 < h) (hn : n ≤ i+j+k+l)
    (hi : (i:ℝ) = scale h * a) (hj : (↑(i+j:ℕ):ℝ) = scale h * p)
    (hk : (↑(i+j+k:ℕ):ℝ) = scale h)
    (u v w z : ℝ) :
    u * (min n i : ℕ) + v * (min (n-i) j : ℕ) + w * (min (n-(i+j)) k : ℕ) +
      z * (min (n-(i+j+k)) l : ℕ) = scale h * acc u v w z (time h n) := by
  have ht := (scale_pos hh).le
  have hm (r : ℝ) : min (n:ℝ) (scale h * r) = scale h * min (time h n) r := by
    rw [mul_min_of_nonneg _ _ ht,time_eq hh]
  rw [cut_width,cut_width,cut_width,Nat.cast_min, min_eq_left (show (n:ℝ) ≤ ↑(i+j+k+l:ℕ) by
    exact_mod_cast hn),hi,hj,hk,hm,hm,
    show min (n:ℝ) (scale h) = scale h * min (time h n) 1 by simpa using hm 1,
    ← time_eq hh n]
  unfold acc
  ring

/-- Simultaneous approximation theorem for any of the three costs. -/
theorem prefix_error {φ : Level → ℝ} (hφ : ∀ l, 0 ≤ φ l)
    {u v w z : ℝ} (hu : total φ firstBlock = W*u) (hv : total φ secondBlock = W*v)
    (hw : total φ thirdBlock = W*w) (hz : total φ lastBlock = W*z)
    (hu' : u ≤ 2) (hv' : v ≤ 2) (hw' : w ≤ 2) (hz' : z ≤ 2)
    (hh : 0 < h) (hn : n ≤ (levels h).length) :
    |total φ ((levels h).take n) - scale h * acc u v w z (time h n)| ≤ 8*W := by
  have he : levels h =
      ((List.replicate (38078680*h) firstBlock).flatten ++
       (List.replicate (55037830*h) secondBlock).flatten ++
       (List.replicate (6883490*h) thirdBlock).flatten) ++
       (List.replicate (247330439*h) lastBlock).flatten := by
    simp only [levels_eq,prefixLevels_eq,tailLevels_eq,List.append_assoc]
  rw [he] at hn ⊢
  simp only [List.take_append,total_append,List.length_append,List.length_flatten,
    List.map_replicate,List.sum_replicate_nat,first_rates.len,second_rates.len,
    third_rates.len,last_rates.len] at hn ⊢
  rw [← prediction hh hn (by unfold scale a; push_cast; ring)
    (by unfold scale p; push_cast; ring) (by unfold scale; push_cast; ring)]
  refine (sum_four
    (period_error hφ first_rates.len hu hu' _ _)
    (period_error hφ second_rates.len hv hv' _ _)
    (period_error hφ third_rates.len hw hw' _ _)
    (period_error hφ last_rates.len hz hz' _ _)).trans_eq ?_
  ring

theorem s_error (hh : 0 < h) (hn : n ≤ (levels h).length) :
    |total sCost ((levels h).take n) - scale h * S (time h n)| ≤ 8*W :=
  prefix_error sCost_nn first_rates.alphabet second_rates.alphabet third_rates.alphabet
    last_rates.alphabet (by norm_num) (by norm_num) (by norm_num [f]) (by norm_num [g]) hh hn

theorem b_error (hh : 0 < h) (hn : n ≤ (levels h).length) :
    |total bCost ((levels h).take n) - scale h * B (time h n)| ≤ 8*W :=
  prefix_error bCost_nn first_rates.uniform second_rates.uniform third_rates.uniform
    last_rates.uniform (by linarith only [x₁_bounds.2]) (by linarith only [x₂_bounds.2])
      (by unfold f; linarith only [c_bounds.1]) (by unfold g; linarith only [c_bounds.1]) hh hn

theorem x_error (hh : 0 < h) (hn : n ≤ (levels h).length) :
    |total xCost ((levels h).take n) - scale h * X (time h n)| ≤ 8*W :=
  prefix_error xCost_nn first_rates.ordinary second_rates.ordinary third_rates.ordinary
    last_rates.ordinary (by linarith only [x₁_bounds.2]) (by linarith only [x₂_bounds.2])
      (by norm_num [x₃]) (by norm_num [x₄]) hh hn

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.Packing -/
section Part

/-!
# Packing with a uniform positive margin

For the first endpoint we bound the product of two positive factors.
For the other endpoints we move the argument of F to a nearby breakpoint
using monotonicity and the bound of one on every slope. Concavity gives
the test for every real time, including runs across the junction.
-/



noncomputable section
namespace CDS.Pulse.Rates

/-- Per-level packing margin before the proposal penalty. -/
def ξ : ℝ := 0.00000025
/-- Additional decay for the shortened fields. -/
def ε : ℝ := 0.00000001

theorem penalty : η + ε < ξ / 2 := by
  unfold ξ ε
  linarith only [η_bounds.2]

private theorem shift {t u δ : ℝ} (hd : 0 ≤ δ) (hu : t-δ ≤ u) : F t - δ ≤ F u := by
  have h := (F_increments (sub_le_self t hd)).2
  exact le_trans (by linarith only [h] : F t - δ ≤ F (t-δ)) (F_strictMono.monotone hu)

private theorem gap_first : Z a + ξ*a ≤ F (X a) := by
  have haq : X a ≤ a := (X_bounds a_pos).2.le
  have hx : 0.15235848034 ≤ X a := by
    rw [X, acc_first le_rfl]
    unfold a x₁
    linarith only [c_bounds.2,e_bounds.2]
  have hf : 0.66698528880 ≤ f₁ := by
    unfold f₁ x₁
    linarith only [c_bounds.1,e_bounds.1]
  have hz : Z a ≤ 0.10162071367 := by
    rw [Z, S, acc_first le_rfl]
    unfold a at hx ⊢
    linarith only [hx]
  rw [F_acc, acc_first haq]
  refine le_trans ?_ (mul_le_mul hf hx (by norm_num) (by linarith only [hf]))
  unfold ξ a at *
  linarith only [hz]

private theorem F_at_a : 0.25397919371 < F a := by
  rw [F_acc, acc_first le_rfl]
  unfold f₁ a x₁
  linarith only [c_bounds.1,e_bounds.1]

private theorem gap_second : Z p + ξ*p ≤ F (X p) := by
  have hx : a - 0.000003 ≤ X p := by
    rw [X, acc_second a_lt_p.le le_rfl]
    unfold a p x₁ x₂
    linarith only [c_bounds.2, e_bounds.2]
  have hz : Z p ≤ 0.19514837435 := by
    rw [Z, S, acc_second a_lt_p.le le_rfl]
    unfold a p at hx ⊢
    linarith only [hx]
  refine le_trans ?_ (shift (by norm_num) hx)
  unfold ξ
  linarith only [hz, F_at_a, p_lt_one]

private theorem gap_third : Z 1 + ξ*1 ≤ F (X 1) := by
  have hx : a - 0.000000001 ≤ X 1 := by
    rw [X, acc_third p_lt_one.le le_rfl]
    unfold a p x₁ x₂ x₃
    linarith only [c_bounds.2, e_bounds.2]
  have hz : Z 1 ≤ 0.25397880130 := by
    rw [Z, S, acc_third p_lt_one.le le_rfl]
    unfold a p f at *
    linarith only [hx]
  refine le_trans ?_ (shift (by norm_num) hx)
  unfold ξ
  linarith only [hz, F_at_a]

private theorem gap_fourth : Z K + ξ*K ≤ F (X K) := by
  have hx : 1 - 0.000000001 ≤ X K := by
    rw [X, acc_fourth one_lt_K.le]
    unfold a p K x₁ x₂ x₃ x₄
    linarith only [c_bounds.2, e_bounds.2]
  have hz : Z K ≤ 0.60034709537 := by
    rw [Z, S, acc_fourth one_lt_K.le]
    unfold a p K f g at *
    linarith only [hx]
  have hf : 0.60034848765 < F 1 := by
    rw [F_acc, acc_third p_lt_one.le le_rfl]
    unfold a p f₁ f₂ f₃ x₁ x₂ f
    linarith only [c_bounds.1, e_bounds.1]
  refine le_trans ?_ (shift (by norm_num) hx)
  unfold ξ K at *
  linarith only [hz,hf]

/-- Every physical time in a phase, with the same margin even when X
places the comparison point in a different phase. -/
theorem packing {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ K) : Z t + ξ*t ≤ F (X t) := by
  obtain ⟨r,s,hrs,hr,hs,hb,hr',hs'⟩ := bracket ht ht'
  have h₁ : Z r + ξ*r ≤ F (X r) := by
    rcases hr' with rfl | rfl | rfl | rfl
    · simp
    · exact gap_first
    · exact gap_second
    · exact gap_third
  have h₂ : Z s + ξ*s ≤ F (X s) := by
    rcases hs' with rfl | rfl | rfl | rfl
    · exact gap_first
    · exact gap_second
    · exact gap_third
    · exact gap_fourth
  let i := (s-t)/(s-r)
  let j := (t-r)/(s-r)
  have hi : 0 ≤ i := div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hrs.le)
  have hj : 0 ≤ j := div_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hrs.le)
  have hij : i + j = 1 := by
    unfold i j
    rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hrs).ne']
  have htij : t = i*r+j*s := by
    unfold i j
    have hu := (sub_pos.mpr hrs).ne'
    field_simp
    ring
  have hX : X t = i*X r+j*X s := htij ▸ acc_mix _ _ _ _ hi hj hij hrs.le hb
  have hS : S t = i*S r+j*S s := htij ▸ acc_mix _ _ _ _ hi hj hij hrs.le hb
  rw [hX]
  refine le_trans ?_ (F_concave hi hj hij _ _)
  have h := add_le_add (mul_le_mul_of_nonneg_left h₁ hi) (mul_le_mul_of_nonneg_left h₂ hj)
  unfold Z at h ⊢
  linarith only [h,hS,hX,congrArg (ξ * ·) htij]

theorem strict_packing {t : ℝ} (ht : 0 < t) (ht' : t ≤ K) : Z t < F (X t) :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num [ξ]) ht)) (packing ht.le ht')

/-- For a fixed shortening point, pay the proposal penalty η per observed
level. At least half the packing margin survives. -/
theorem decay {m t : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t) (ht : t ≤ K)
    (hx : X t ≤ (1+ε)*m) :
    m + ξ/2*t ≤ m + F m - Z t - η*(t-m) := by
  have he : 0 ≤ ε := by norm_num [ε]
  have hs := shift (t:=X t) (u:=m) (δ:=ε*m) (mul_nonneg he hm) (by linarith only [hx])
  have ht0 := hm.trans hmt
  linarith only [hs, packing ht0 ht, mul_nonneg η_bounds.1.le hm,
    mul_le_mul_of_nonneg_left hmt he, mul_le_mul_of_nonneg_right penalty.le ht0]

/-- The selected cutoff controls every prefix of the observed run.
At the end no replacement error needs to be paid. -/
theorem cutoff {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ K) :
    ∃ l, m ≤ l ∧ l ≤ K ∧ (l = K ∨ X l = (1+ε)*m) ∧ X l ≤ (1+ε)*m ∧
      ∀ t, m ≤ t → t ≤ l → m + ξ/2*t ≤ m + F m - Z t - η*(t-m) := by
  rcases le_total (X K) ((1+ε)*m) with h | h
  · exact ⟨K, hm', le_rfl, .inl rfl, h, fun _ hmt ht =>
      decay hm hmt ht ((X_strictMono.monotone ht).trans h)⟩
  have hx : X m ≤ (1+ε)*m := by
    unfold ε
    linarith only [(X_increments hm).2,X_zero,hm]
  obtain ⟨l,⟨hml,hl⟩,he⟩ :=
    intermediate_value_Icc hm' X_continuous.continuousOn (show (1+ε)*m ∈ Set.Icc (X m) (X K)
      from ⟨hx,h⟩)
  exact ⟨l,hml,hl,.inr he,he.le, fun _ hmt ht =>
    decay hm hmt (ht.trans hl) ((X_strictMono.monotone ht).trans he.le)⟩

/-- Decay through the averaged levels with first center at r. -/
def center (r m : ℝ) : ℝ :=
  r + X r + (G m - G r) + 2*(X m - X r)

/-- Growth of the frozen second moment over an observed run. -/
def frozen (m t : ℝ) : ℝ := Z t - Z m + η*(t-m)

/-- The bound is uniform in the first center. It also holds with the
no-center exponent m + X m. -/
theorem factorization (r m t : ℝ) :
    m + F m - Z t - η*(t-m) ≤ center r m - frozen m t ∧
    m + F m - Z t - η*(t-m) ≤ m + X m - frozen m t := by
  unfold center frozen G F Z
  constructor <;> linarith only [X_le_B r, X_le_B m]

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.Cutoff -/
section Part

/-!
# Discrete cutoff and logarithmic estimates

Round the real cutoff down. The cost of the shortened fields loses at
most one bit, whereas the frozen moment bound needs no rounding slack.
The discrepancy from partial blocks stays bounded by an absolute
constant at both ends of every interval.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent

variable {h n : ℕ}

theorem discrete_cutoff (hh : 0 < h) (hn : n ≤ (levels h).length) :
    ∃ k : ℕ, n+k ≤ (levels h).length ∧
      (n+k < (levels h).length → (n:ℝ)-1 ≤ scale h * X (time h (n+k))) ∧
      ∀ i : ℕ, i ≤ k →
        (n:ℝ) + ξ/2 * ((n:ℝ)+i) ≤
          n + scale h * F (time h n) - scale h * Z (time h (n+i)) - η*i := by
  obtain ⟨l,hml,hl,he,_,hd⟩ := cutoff (time_nn hh n) (time_le hh hn)
  have hs := scale_pos hh
  have hn' : (n:ℝ) ≤ scale h * l :=
    (time_eq hh n).symm.trans_le (mul_le_mul_of_nonneg_left hml hs.le)
  let q := ⌊scale h * l⌋₊
  have hq : n ≤ q := Nat.le_floor hn'
  have hu : (q:ℝ) ≤ scale h * l := Nat.floor_le ((Nat.cast_nonneg _).trans hn')
  have hq' : q ≤ (levels h).length := by
    exact_mod_cast hu.trans ((mul_le_mul_of_nonneg_left hl hs.le).trans_eq (length_scaled h).symm)
  have htime : time h q ≤ l :=
    (div_le_iff₀ hs).mpr (hu.trans_eq (mul_comm _ _))
  refine ⟨q-n, by omega, ?_, ?_⟩
  · rw [Nat.add_sub_of_le hq]
    intro hlt
    have hex : X l = (1+ε) * time h n := by
      rcases he with he | he
      · have ht : q = (levels h).length := by
          unfold q
          rw [he, ← length_scaled, Nat.floor_natCast]
        exact False.elim ((ne_of_lt hlt) ht)
      · exact he
    have hv : scale h * X l = (1+ε)*n := by
      rw [hex, mul_left_comm, time_eq hh]
    have hround : scale h * l < (q:ℝ)+1 := Nat.lt_floor_add_one _
    have hslack := mul_le_mul_of_nonneg_left (X_increments htime).2 hs.le
    have heps : 0 ≤ ε * (n:ℝ) := mul_nonneg (by norm_num [ε]) (by positivity)
    linarith only [hv,hround,hslack,heps,time_eq hh q]
  · intro i hi
    have hit := (time_mono hh (by omega : n+i ≤ q)).trans htime
    have hx := mul_le_mul_of_nonneg_left (hd _ (time_mono hh (Nat.le_add_right n i)) hit) hs.le
    have ht := time_eq hh (n+i)
    push_cast at ht
    linarith only [hx,ht,time_eq hh n,congrArg (ξ/2 * ·) ht,
      congrArg (η * ·) ht,congrArg (η * ·) (time_eq hh n)]

variable {A B : List Level}

theorem prefix_errors (hh : 0 < h) (hab : A ++ B = levels h) :
    |total sCost A - scale h * S (time h A.length)| ≤ 8*W ∧
    |total bCost A - scale h * CDS.Pulse.Rates.B (time h A.length)| ≤ 8*W ∧
    |total xCost A - scale h * X (time h A.length)| ≤ 8*W := by
  have hl : A.length ≤ (levels h).length := by rw [← hab,List.length_append]; omega
  have ht : (levels h).take A.length = A := by rw [← hab,List.take_append_length]
  simpa only [ht] using And.intro (s_error hh hl) (And.intro (b_error hh hl) (x_error hh hl))

/-- The extra constant handles any partial blocks and the rounded cutoff. -/
def loss : ℝ := 40 * W

theorem loss_nonneg : 0 ≤ loss := by unfold loss; positivity

theorem prefix_discount (hh : 0 < h) (hab : A ++ B = levels h) :
    total xCost A - total bCost A ≤ loss := by
  obtain ⟨-,hb,hx⟩ := prefix_errors hh hab
  have hle := mul_le_mul_of_nonneg_left (X_le_B (time h A.length)) (scale_pos hh).le
  unfold loss
  linarith only [(abs_le.mp hb).1,(abs_le.mp hx).2,hle,W_pos_real]

theorem survival_exponent (hh : 0 < h) (hab : A ++ B = levels h) {m : ℕ}
    (hm : (m:ℝ)-1 ≤ scale h * X (time h A.length)) :
    (m:ℝ) ≤ loss + total xCost A := by
  have hx := (prefix_errors hh hab).2.2
  have hw : (1:ℝ) ≤ W := by exact_mod_cast W_pos
  unfold loss
  linarith only [(abs_le.mp hx).1,hm,hw]

theorem moment_exponent (hh : 0 < h) (hab : A ++ B = levels h) {i : ℕ} (hi : i ≤ B.length)
    (hd : (A.length:ℝ) + ξ/2 * ((A.length:ℝ)+i) ≤ A.length + scale h * F (time h A.length) -
      scale h * Z (time h (A.length+i)) - η*i) :
    -((A.length:ℝ) - total bCost A + 2*total xCost A) +
        (total sCost (B.take i) - 2*total xCost (B.take i) + η*i)
      ≤ loss - A.length - ξ/2 * ((A.length:ℝ)+i) := by
  obtain ⟨hs,hb,-⟩ := prefix_errors hh hab
  have he : A ++ B.take i ++ B.drop i = levels h := by
    rw [List.append_assoc,List.take_append_drop,hab]
  obtain ⟨hs',-,hx'⟩ := prefix_errors hh he
  rw [total_append,List.length_append,List.length_take,min_eq_left hi] at hs' hx'
  unfold F Z at hd
  unfold loss
  linarith only [hd,(abs_le.mp hs).1,(abs_le.mp hb).2,
    (abs_le.mp hs').2,(abs_le.mp hx').1]

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.Discrete -/
section Part

/-!
# Uniform product estimates for the one-ticket comparison

The cutoff is chosen at an integer level. The geometric saving pays
both for summing the observed run length and for every possible first
center. Neither constant depends on the scale or the chosen ticket.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Finset Independent Real
open scoped BigOperators

variable {h : ℕ} {A B : List Level}

def ratio : ℝ := (2:ℝ)^(-(ξ/2))
def allowance : ℝ := (2:ℝ)^loss
def tailSum : ℝ := 1/(1-ratio)

theorem ratio_pos : 0 < ratio := rpow_pos_of_pos (by norm_num) _
theorem ratio_lt : ratio < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [ξ])
theorem allowance_one : 1 ≤ allowance := one_le_rpow (by norm_num) loss_nonneg
theorem tailSum_one : 1 ≤ tailSum :=
  (one_le_div (sub_pos.mpr ratio_lt)).mpr (sub_le_self 1 ratio_pos.le)

theorem rho_beta (hh : 0 < h) (hab : A ++ B = levels h) :
    ρ A ≤ allowance * (A.map Level.q).prod := by
  rw [rho_product,beta_product,allowance,← rpow_add (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [prefix_discount hh hab])

theorem terminal_survival (hh : 0 < h) (hab : A ++ B = levels h)
    {k : ℕ} (hk : k ≤ B.length)
    (hs : (A.length:ℝ)-1 ≤ scale h * X (time h (A.length+k))) :
    (A.map Level.q).prod * ((B.take k).map Level.q).prod ≤ allowance/2^A.length := by
  have he : A ++ B.take k ++ B.drop k = levels h := by
    rw [List.append_assoc,List.take_append_drop,hab]
  have hl : (A ++ B.take k).length = A.length+k := by
    rw [List.length_append,List.length_take,min_eq_left hk]
  rw [← hl] at hs
  have hu := survival_exponent hh he hs
  rw [total_append] at hu
  rw [beta_product,beta_product,← rpow_add (by norm_num),allowance,
    ← Real.rpow_natCast,← Real.rpow_sub (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu])

theorem observed_run (hh : 0 < h) (hab : A ++ B = levels h)
    {i : ℕ} (hi : i ≤ B.length)
    (hd : (A.length:ℝ) + ξ/2 * ((A.length:ℝ)+i) ≤ A.length + scale h * F (time h A.length) -
      scale h * Z (time h (A.length+i)) - η*i) :
    (A.map fun l => 2*l.Q*l.c^2).prod * ((B.take i).map fun l => l.M*l.q^2/(2*d)).prod ≤
      allowance / 2^A.length * ratio^A.length * ratio^i := by
  rw [square_product, frozen_product, List.length_take,min_eq_left hi,
    ← Real.rpow_add (by norm_num), allowance,ratio, ← Real.rpow_natCast,
    ← Real.rpow_sub (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    ((moment_exponent hh hab hi hd).trans_eq (by ring))

theorem geometric (k : ℕ) : ∑ i ∈ range (k+1), ratio^i ≤ tailSum := by
  simpa only [range_eq_Ico,pow_zero,tailSum] using
    (geom_sum_Ico_le_of_lt_one (m:=0) (n:=k+1) ratio_pos.le ratio_lt)

theorem centers (n : ℕ) : ((n:ℝ)+1) * ratio^n ≤ tailSum := by
  refine le_trans ?_ (geometric n)
  have he : ((n:ℝ)+1)*ratio^n = ∑ _i ∈ range (n+1), ratio^n := by
    simp [nsmul_eq_mul]
  rw [he]
  exact sum_le_sum fun i hi =>
    pow_le_pow_of_le_one ratio_pos.le ratio_lt.le (Nat.le_of_lt_succ (mem_range.mp hi))

theorem observed_sum {a k : ℕ} {P : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ i, i ≤ k → P * μ i ≤ allowance / 2^a * ratio^a * ratio^i) :
    ((a:ℝ)+1)*P * (∑ i ∈ range (k+1), μ i) ≤ allowance * tailSum^2 / 2^a := by
  have hp := ratio_pos
  have ha := zero_lt_one.trans_le allowance_one
  have hs := zero_lt_one.trans_le tailSum_one
  have hu := sum_le_sum (s:=range (k+1))
    (fun i hi => hμ i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [← mul_sum, ← mul_sum] at hu
  calc
    _ ≤ ((a:ℝ)+1) * (allowance / 2^a * ratio^a * (∑ i ∈ range (k+1), ratio^i)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ = allowance / 2^a * (((a:ℝ)+1) * ratio^a) * (∑ i ∈ range (k+1), ratio^i) := by ring
    _ ≤ allowance / 2^a * tailSum * tailSum :=
      mul_le_mul (mul_le_mul_of_nonneg_left (centers a) (by positivity)) (geometric k)
        (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform comparison for every prefix, with no restriction on the
position of the prefix inside a block. -/
theorem every_prefix (hh : 0 < h) (hab : A ++ B = levels h) :
    ∃ k : ℕ, k ≤ B.length ∧
      (∀ U V, A = U ++ V → ρ U ≤ allowance * (U.map Level.q).prod) ∧
      ((A.length:ℝ)+1)*(A.map fun l => 2*l.Q*l.c^2).prod *
        (∑ i ∈ range (k+1), ((B.take i).map fun l => l.M*l.q^2/(2*d)).prod) ≤
          allowance * tailSum^2 / 2^A.length ∧
      (k < B.length → (A.map Level.q).prod * ((B.take k).map Level.q).prod ≤
        allowance / 2^A.length) := by
  have he : (levels h).length = A.length + B.length := by rw [← hab,List.length_append]
  obtain ⟨k,hk,hshort,hf⟩ := discrete_cutoff hh (n:=A.length) (by omega)
  have hk' : k ≤ B.length := by omega
  refine ⟨k,hk',?_,?_,fun hkl => terminal_survival hh hab hk' (hshort (by omega))⟩
  · intro U V huv
    exact rho_beta hh (B:=V++B) (by rw [← List.append_assoc,← huv,hab])
  · apply observed_sum
    intro i hi
    exact observed_run hh hab (hi.trans hk') (hf i hi)

/-- Interface for the blockwise comparison. Its constant works for
shortening, the sum of frozen products and all earlier prefix ratios. -/
theorem packed_products :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℕ, 0 < h → ∀ A B : List Level,
      A ++ B = levels h → W ∣ A.length →
      ∃ k : ℕ, k ≤ B.length ∧
      (∀ U V, A = U ++ V → ρ U ≤ C * (U.map Level.q).prod) ∧
      ((A.length:ℝ)+1)*(A.map fun l => 2*l.Q*l.c^2).prod *
        (∑ i ∈ range (k+1), ((B.take i).map fun l => l.M*l.q^2/(2*d)).prod) ≤
          C / 2^A.length ∧
      (k < B.length → (A.map Level.q).prod * ((B.take k).map Level.q).prod ≤ C / 2^A.length) := by
  have hu := le_mul_of_one_le_right (zero_le_one.trans allowance_one)
    (one_le_pow₀ (n:=2) tailSum_one)
  refine ⟨_,allowance_one.trans hu,fun _ hh _ _ hab _ => ?_⟩
  obtain ⟨k,hk,hpre,hs,hl⟩ := every_prefix hh hab
  refine ⟨k,hk,?_,hs,fun h => (hl h).trans (div_le_div_of_nonneg_right hu (by positivity))⟩
  intro U V hUV
  exact (hpre U V hUV).trans (mul_le_mul_of_nonneg_right hu
    (by rw [beta_product]; positivity))

end CDS.Pulse.Rates

end

end Part

/- Pulse.Compare -/
section Part

/-!
# The one-ticket comparison at an aligned boundary

Keep one full averaged block between the split and the ticket under
comparison. This normalizes the remaining conditional law, even when the
later tickets are specified. The shortening point comes from the same
four-phase schedule used in the independent experiment.
-/


noncomputable section

namespace CDS.Pulse.Roll
open Independent Finset
open Rates (W d γ)
open scoped BigOperators Classical

namespace Compare

def constant (C K : ℝ) : ℝ :=
  2^24 * (8*C*K^2 + 4 + 16*C*K)

theorem constant_ge {C K : ℝ} (hc : 1 ≤ C) (hk : 1 ≤ K) : 1 ≤ constant C K := by
  have hc' := zero_le_one.trans hc
  have hk' := zero_le_one.trans hk
  unfold constant
  linarith only [mul_nonneg hc' hk', mul_nonneg hc' (sq_nonneg K)]

theorem V_upper (A : Levels) : V A ≤ 1 / 2^A.length := by
  have he : V A = β A / 2^A.length := by
    induction A with
    | nil => simp [V]
    | cons l ls ih => rw [V_cons,ih,beta_cons,List.length_cons,pow_succ,Level.v]; ring
  exact he.le.trans (div_le_div_of_nonneg_right (beta_le A) (by positivity))

theorem divides {P : List Levels} (hv : Valid P) : W ∣ P.flatten.length := by
  induction P with
  | nil => simp
  | cons L P ih =>
    obtain ⟨⟨he,_⟩,hp⟩ := (valid_cons L P).mp hv
    rw [List.flatten_cons,List.length_append,he]
    exact dvd_add (dvd_refl W) (ih hp)

theorem sum_cost {A B : Levels} {C K : ℝ} {k : ℕ}
    (hc : 1 ≤ C) (hK : 1 ≤ K) (hk : k ≤ B.length)
    (hs : ((A.length:ℝ)+1)*(A.map fun l => 2*l.Q*l.c^2).prod *
      (∑ i ∈ range (k+1), ((B.take i).map fun l => l.M*l.q^2/(2*d)).prod) ≤
        K / 2^A.length)
    (he : k < B.length → (A.map Level.q).prod * ((B.take k).map Level.q).prod ≤
        K / 2^A.length) :
    transportCost A (2^24) K (2^24)
      (8*(C * Frozen.total B k)) (4*(if k = B.length then 0 else C * β (B.take k))) ≤
        constant C K / 2^A.length := by
  have hc' := zero_le_one.trans hc
  have hk' := zero_le_one.trans hK
  have h₀ : (A.map Level.q).prod * (if k = B.length then 0 else C * β (B.take k)) ≤
      C * (K / 2^A.length) := by
    split
    · rw [mul_zero]; positivity
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (he (by omega)) hc'
  change ((A.length:ℝ)+1)*(A.map varFactor).prod * Frozen.total B k ≤ _ at hs
  have h₁ := mul_le_mul_of_nonneg_left hs (mul_nonneg hc' hk')
  have h₂ := V_upper A
  unfold transportCost constant
  simp only [div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  linarith only [h₀,h₁,h₂]

theorem fire_bound {P Q : List Levels} (hv : Valid (P++Q)) (hq : Q ≠ [])
    {K m e : ℝ} (cut : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (b : Bool) {i : ℕ} (hi : i < Q.flatten.length-W)
    (hs : ∀ xs ys, P.flatten = xs ++ ys → ρ xs ≤ K * (xs.map Level.q).prod)
    {k : ℕ} (he : Estimate (Q.flatten.length-W)
      (localLaw Q (cut-P.flatten.length) (inner P.flatten cut p))
      (shortLaw Q (cut-P.flatten.length) (inner P.flatten cut p) k) m e) :
    let A := P.flatten
    let B := Q.flatten
    let f := fire (A++B) cut p (weight (P++Q)) b
    let F := fun w => av (A.length+W) (f w)
    let G := fun w z => 𝔼 t, F w (Function.update z i t)
    av (B.length-W) (fun z => 𝔼 w, (F w z-G w z)^2 / G w z) 0 ≤
      transportCost A (2^24) K (2^24) (8*m) (4*e) := by
  intro A B f F G
  let L := localLaw Q (cut-P.flatten.length) (inner P.flatten cut p)
  let H := common A B cut
  let u := outer A cut p
  have hP : Valid P := fun l hl => hv l (List.mem_append_left _ hl)
  have hQ : Valid Q := fun l hl => hv l (List.mem_append_right _ hl)
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by unfold u outer; split; exact hp; simp
  have hF (w : Full (A++B)) (z : Tape) :
      F w z = through A B γ u H (L z) b w :=
    fire_split hv (normalized_tail hQ hq z) cut p b w
  have hG (w : Full (A++B)) (z : Tape) :
      G w z = through A B γ u H (fresh i L z) b w := by
    unfold G
    simp_rw [hF]
    exact fresh_through i u H L b w z
  simp_rw [hF, hG]
  exact averaged (valid_legal hP) hs hu (common_nn A B cut) he b hi

end Compare

/-- Uniform in every split into full blocks, every remaining ticket,
the pulse location and probability, and either predicate value. -/
theorem comparison :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : ℕ), 0 < h → ∀ P Q : List Levels,
      Valid (P++Q) → Q ≠ [] → P.flatten ++ Q.flatten = Rates.levels h →
      ∀ (cut : ℕ) (p : ℝ), p ∈ Set.Icc (0:ℝ) 1 → ∀ (b : Bool) (j : ℕ),
      W ≤ j → j < Q.flatten.length →
        let A := P.flatten
        let B := Q.flatten
        let f := fire (A++B) cut p (weight (P++Q)) b
        let F := fun w => av (A.length+W) (f w)
        let G := fun w z => 𝔼 t, F w (Function.update z (j-W) t)
        av (B.length-W) (fun z => 𝔼 w, (F w z-G w z)^2 / G w z) 0 ≤ C / 2^A.length := by
  obtain ⟨C,hc,hf⟩ := frozen_bounds
  obtain ⟨K,hK,hs⟩ := Rates.packed_products
  refine ⟨Compare.constant C K, Compare.constant_ge hc hK, ?_⟩
  intro h hh P Q hv hq he cut p hp b j hj hj'
  have hP : Valid P := fun l hl => hv l (List.mem_append_left _ hl)
  have hQ : Valid Q := fun l hl => hv l (List.mem_append_right _ hl)
  obtain ⟨k,hk,hρ,hm,hl⟩ := hs h hh _ _ he (Compare.divides hP)
  have hu : inner P.flatten cut p ∈ Set.Icc (0:ℝ) 1 := by
    unfold inner; split; simp; exact hp
  have hlocal := Compare.local_estimate hQ hq (cut-P.flatten.length) hu
    (k := k) (m := C * Frozen.total Q.flatten k)
    (e := if k = Q.flatten.length then 0 else C * β (Q.flatten.take k))
    (fun c h => hf Q hQ c k hk h)
  exact (Compare.fire_bound hv hq cut hp b (i := j-W) (by omega) hρ hlocal).trans
    (Compare.sum_cost hc hK hk hm hl)

end CDS.Pulse.Roll

end

end Part

/- Pulse.Rates.Qualified -/
section Part

/-!
# Interface between the packed law and protocol costs

A separate ticket chooses the stop or nonzero label at each level.
The independent comparison and the uniform one-ticket estimate are
the only probabilistic inputs needed by the resource calculation.
-/



noncomputable section
namespace CDS.Pulse.Rates

open Independent

/-- The admission rule and label selectors work at every scale with a
constant independent of the chain length and of the number of trials. -/
def Qualified : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ, 0 < h →
    ∃ L : Law (Fin (levels h).length) 24 (levels h), Separated L ∧
      ∀ T b : ℕ, Correct (prefixLevels h) (tailLevels h) γ ((2:ℝ)^b)⁻¹ T →
        Private (prefixLevels h) (tailLevels h) γ ((2:ℝ)^b)⁻¹ T →
        let P := L.trial (fun _ hl => (legal hl).1) (prefixLevels h).length
          (inv_nonneg.mpr (by positivity : 0 ≤ (2:ℝ)^b))
          (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
        P.IndependentErrors (Fin T) ∧
          ∀ (s : Bool) (E : Finset (Fin (levels h).length)) (j : Fin (levels h).length),
            j ∉ E → (∀ i : Fin (levels h).length, i.val < j.val → i ∈ E) →
              Disclosure.oneStep (P.signal s false) E j ≤ C / 2 ^ j.val

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates.BudgetSeeds -/
section Part

/-!
# Grouping the trials and choosing the seed length

At level j, batch consecutive strings of at most 2^j trials. One seed
per batch suffices. A fixed multiple of the address logarithm pays for
the trial count, the number of levels and the comparison constant.
-/



noncomputable section
namespace CDS.Pulse.Rates.Budget

open Disclosure Finset
open scoped BigOperators

variable {n d T K D L : ℕ}

def batches (d T : ℕ) : Batches (Fin d) (Fin T) where
  groups j := T / 2^j.val + 1
  bucket j i := ⟨i.val / 2^j.val, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

theorem batch_size (j : Fin d) (g : Fin ((batches d T).groups j)) :
    (univ.filter fun i => (batches d T).bucket j i = g).card ≤ 2^j.val := by
  let m := 2^j.val
  have hm : 0 < m := by unfold m; positivity
  change _ ≤ m
  rw [← card_range m]
  apply card_le_card_of_injOn (fun i : Fin T => i.val % m)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt i.val hm)
  · intro i hi i' hi' h
    have hq : i.val / m = i'.val / m :=
      congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm)
    change i.val % m = i'.val % m at h
    apply Fin.ext
    calc i.val = i.val % m + m * (i.val / m) := (Nat.mod_add_div i.val m).symm
      _ = i'.val % m + m * (i'.val / m) := by rw [hq, h]
      _ = i'.val := Nat.mod_add_div i'.val m

theorem groups (hT : 0 < T) (j : Fin d) : (batches d T).groups j ≤ 2*T := by
  change T / 2^j.val + 1 ≤ _
  have := Nat.div_le_self T (2^j.val)
  omega

theorem groups_weighted (hT : 2^d ≤ T) (j : Fin d) :
    (batches d T).groups j * 2^(j.val+1) ≤ 4*T := by
  change (T / 2^j.val + 1) * 2^(j.val+1) ≤ _
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt.le).trans hT
  rw [pow_succ,← mul_assoc,add_mul,one_mul]
  have := Nat.div_mul_le_self T (2^j.val)
  omega

theorem load (hT : 2^d ≤ T) (hd : d ≤ K*L) :
    (∑ j, (batches d T).groups j * 2^(j.val+1)) ≤ 4*K*L*T := by
  calc
    _ ≤ ∑ _j : Fin d, 4*T := sum_le_sum fun j _ => groups_weighted hT j
    _ = d * (4*T) := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    _ ≤ _ := (Nat.mul_le_mul_right _ hd).trans_eq (by ring)

theorem log_pos (n : ℕ) : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by omega)

/-- A deliberately loose bound suffices inside the seed calculation. -/
theorem trial_cap {A : ℕ}
    (ht : (T:ℝ) ≤ A * (n+1:ℝ)^(1.287910346:ℝ) * (Nat.log 2 (n+2):ℝ)) :
    (T:ℝ) ≤ A * 4 * (2:ℝ)^(3*Nat.log 2 (n+2)) := by
  let l := Nat.log 2 (n+2)
  have hn : n+1 ≤ 2^(l+1) :=
    (Nat.le_succ (n+1)).trans (Nat.lt_pow_succ_log_self (by decide) (n+2)).le
  have h₁ : (n+1:ℝ)^(1.287910346:ℝ) ≤ ((2:ℝ)^(l+1))^2 := by
    calc
      _ ≤ (n+1:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)
      _ ≤ _ := by
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  have h₂ : (l:ℝ) ≤ (2:ℝ)^l := by exact_mod_cast (Nat.lt_pow_self (n:=l) (by decide : 1 < 2)).le
  refine ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (A:ℝ)))
    h₂ (by positivity) (by positivity)).trans_eq ?_)
  change (A:ℝ) * ((2:ℝ)^(l+1))^2 * 2^l = A * 4 * (2:ℝ)^(3*l)
  rw [pow_succ,show 3*l = l+l+l by omega,pow_add,pow_add]
  ring

def tolerance (d : ℕ) : ℝ := 1 / (10000 * 2^d)

theorem total_tolerance (d : ℕ) : (d:ℝ)*tolerance d ≤ 1/10000 := by
  have h : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_pow_self (n:=d) (by decide : 1 < 2)).le
  rw [tolerance,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

private theorem seed_bound {C : ℝ} {m A : ℕ}
    (hm : 16 * (A:ℝ) * Real.exp C * 10000^2 ≤ 2^m)
    (ht : (T:ℝ) ≤ A * 4 * (2:ℝ)^(3*L))
    (hT : 0 < T) (hd : d ≤ K*L) (hl : 1 ≤ L) (j : Fin d) :
    ((batches d T).groups j:ℝ) *
        (Real.exp C / Fintype.card (Seed ((m+3+2*K)*L))) ≤ tolerance d ^ 2 / 2 := by
  have hg : ((batches d T).groups j:ℝ) ≤ 2 * (T:ℝ) := by exact_mod_cast groups hT j
  have ht' := hg.trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  have hk : m+3*L+2*d ≤ (m+3+2*K)*L := by
    have := Nat.le_mul_of_pos_right m hl
    rw [add_mul,add_mul,mul_assoc 2 K L]
    omega
  have hs : tolerance d^2 / 2 = 1 / ((10000 * (2:ℝ)^d)^2 * 2) := by
    rw [tolerance,div_pow,one_pow,div_div]
  rw [card_seed, Nat.cast_pow, Nat.cast_ofNat,hs,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ 2 * ((A:ℝ) * 4 * 2^(3*L)) * Real.exp C * ((10000 * 2^d)^2 * 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (Real.exp_pos _).le)
        (by positivity)
    _ = (16 * (A:ℝ) * Real.exp C * 10000^2) * 2^(3*L) * 2^(2*d) := by
      rw [mul_comm 2 d,pow_mul]
      ring
    _ ≤ 2^m * 2^(3*L) * (2:ℝ)^(2*d) := by gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hk

/-- Uniform seed factor valid at every input length. -/
theorem seed_factor (C : ℝ) (hC : 0 ≤ C) (A K : ℕ) :
    ∃ D : ℕ, ∀ {n d T : ℕ} {Y : Type} [Fintype Y] {H : ℕ}
      (P : Trial (Fin d) Y 24 H),
      0 < T → (T:ℝ) ≤ A * (n+1:ℝ)^(1.287910346:ℝ) * (Nat.log 2 (n+2):ℝ) →
      d ≤ K*Nat.log 2 (n+2) →
      (∀ s E j, j ∉ E → (∀ i : Fin d, i.val < j.val → i ∈ E) →
         oneStep (P.signal s false) E j ≤ C / 2^j.val) →
      P.Packing (batches d T) (D * Nat.log 2 (n+2)) Fin.val C (tolerance d) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt
    (16 * (A:ℝ) * Real.exp C * 10000^2) (by norm_num : (1:ℝ) < 2)
  refine ⟨m+3+2*K,?_⟩
  intro n d T Y _ H P hT ht hd hc
  refine ⟨by unfold tolerance; positivity, ?_, ?_, hC,
    seed_bound hm.le (trial_cap ht) hT hd (log_pos _), batch_size, hc⟩
  · rw [tolerance,div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  · rw [Fintype.card_fin]
    exact total_tolerance d

end CDS.Pulse.Rates.Budget

end

end Part

/- Pulse.Rates.BudgetWidths -/
section Part

/-!
# Widths of Alice's sample, Bob's publication and the shared tape

The factor 2^j in the width of a mask cancels against the group size.
Each batch uses one polynomial-size table in the seed length for each
of seven possible labels. The entire tree alphabet enters the cost of
Alice's sampler through the logarithm of its description length.
-/



noncomputable section
namespace CDS.Pulse.Rates.Budget

open Disclosure Finset
open scoped BigOperators
open Retrieval (Chain)

variable {n d T K D L m c k : ℕ}

def controlFactor (K D : ℕ) := Bridge.Cost.control (4*K) D
def aliceFactor (K D : ℕ) := controlFactor K D + 9*K + 58
def bobFactor (K D c : ℕ) := Bridge.Cost.bob 7 (4*K) D c 24
def coeff (K D c : ℕ) := controlFactor K D + aliceFactor K D + bobFactor K D c + 40

/-- Cost charged by the base compiler for one simultaneous message. -/
def sampleWidth (d T k : ℕ) :=
  CDS.baseWidth (controls (batches d T) k) ((1 + 8^(d+1)) * T) ((3*d + 1) * T)

theorem control_width (hT : 2^d ≤ T) (hd : d ≤ K*L) (hl : 1 ≤ L) :
    controls (batches d T) (D*L) ≤ controlFactor K D * L^2 * T := by
  apply Bridge.Cost.control_le hl
  have hc := Bridge.control_bound (batches d T) (fun j => 2^(j.val+1))
    (fun _ => one_le_pow₀ (by decide)) (D*L)
  rw [Fintype.card_fin] at hc
  exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (load hT hd)) _)

/-- It is harmless to use the whole control count as an upper bound
for its logarithmic contribution. The tree factor still needs a log. -/
theorem list_log (u d T : ℕ) :
    Nat.log 2 (u + (1 + 8^(d+1))*T + 11) ≤ u+2*T+11 + 3*(d+1) := by
  have he : 8^(d+1) = 2^(3*(d+1)) := by rw [pow_mul]; rfl
  have h : u + (1 + 8^(d+1))*T + 11 ≤ 2^(u+2*T+11 + 3*(d+1)) := by
    rw [pow_add 2,he]
    let r := 2^(3*(d+1))
    have hr : 1 ≤ r := one_le_pow₀ (by decide)
    refine le_trans (b:=(u+2*T+11)*r) ?_
      (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide)).le)
    change u + (1+r)*T + 11 ≤ _
    have hs := Nat.le_mul_of_pos_right (u+T+11) hr
    nlinarith only [hs]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _)

theorem sample_width (hT : 2^d ≤ T) (hd : d ≤ K*L) (hl : 1 ≤ L) :
    sampleWidth d T (D*L) ≤ aliceFactor K D * L^2 * T := by
  have ht : 1 ≤ T := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans hT
  have hc := control_width (D:=D) hT hd hl
  have hu := list_log (controls (batches d T) (D*L)) d T
  have hd' := Nat.mul_le_mul_right T (hd.trans (Nat.mul_le_mul_left K
    (by simpa only [pow_one] using Nat.pow_le_pow_right hl (by decide : 1 ≤ 2))))
  have ht' : T ≤ L^2*T := Nat.le_mul_of_pos_left _ (by positivity)
  have he : d ≤ d*T := Nat.le_mul_of_pos_right _ ht
  unfold sampleWidth CDS.baseWidth aliceFactor
  simp only [add_mul,mul_assoc,one_mul] at hc hu hd' ⊢
  omega

theorem mask_width (a : Chain n m c) :
    Masks.bits a (batches d T) k 24 ≤
      n * Bridge.overhead c k 24 (Nat.log 2 (n+2)) *
        (T + 7 * ∑ j, (batches d T).groups j * 2^(j.val+1)) := by
  let R := n * Bridge.overhead c k 24 (Nat.log 2 (n+2))
  have h₀ : n*(1 + a.w 0) ≤ R := by
    simpa only [blockWidth,one_pow,one_mul,mul_one,Disclosure.levels] using
      Bridge.block_bound (k:=k) (t:=24) (V:=1) (j:=0) (T:=1) a (by omega) (by decide)
  have h₁ (j : Fin d) :
      n * (Fintype.card (Term k 24) + Fintype.card (Term k 24)^2 * a.w (j.val+1))
        * (batches d T).groups j * 7 ≤
          7 * R * ((batches d T).groups j * 2^(j.val+1)) := by
    have hh := Bridge.block_bound (k:=k) (t:=24) (V:=Fintype.card (Term k 24))
      (j:=j.val+1) a (by rw [card_term,Bridge.arity]; omega) (le_refl _)
    change n * (_ + _ * _) ≤ R * 2^(j.val+1) at hh
    exact (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_right ((batches d T).groups j) hh)).trans_eq
      (by ring)
  rw [Masks.bits,Fintype.card_fin]
  calc
    _ ≤ R*T + ∑ j, 7*R * ((batches d T).groups j * 2^(j.val+1)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h₀) (sum_le_sum fun j _ => h₁ j)
    _ = _ := by rw [← mul_sum]; unfold R; ring

theorem bob_width (a : Chain n m c) (hT : 2^d ≤ T) (hd : d ≤ K * Nat.log 2 (n+2)) :
    Masks.bits a (batches d T) (D * Nat.log 2 (n+2)) 24 ≤
      bobFactor K D c * (n+1) * Nat.log 2 (n+2)^53 * T :=
  Bridge.Cost.bob_le (t:=24) (B:=7) (D:=D) (log_pos n) (load hT hd) (mask_width a)

/-- The extra forty bits are the sampler's precision allowance. -/
theorem widths (a : Chain n m c) (hT : 2^d ≤ T) (hd : d ≤ K * Nat.log 2 (n+2)) (D : ℕ) :
    let l := Nat.log 2 (n+2)
    let k := D*l
    let u := controls (batches d T) k
    let x := sampleWidth d T k
    let y := Masks.bits a (batches d T) k 24
    x ≤ coeff K D c * l^53 * T ∧
    y ≤ (n+1) * (coeff K D c * l^53 * T) ∧
    y + u + x + 40 ≤ (n+1) * (coeff K D c * l^53 * T) := by
  intro l k u x y
  have hl : 1 ≤ l := log_pos n
  have ht : 1 ≤ T := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans hT
  let r := l^53*T
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) ht
  have he : l^2*T ≤ r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl (by decide))
  have hu : u ≤ controlFactor K D * r :=
    (control_width hT hd hl).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he)
  have hx : x ≤ aliceFactor K D * r :=
    (sample_width hT hd hl).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he)
  have hy : y ≤ (n+1) * (bobFactor K D c * r) :=
    (bob_width (D:=D) a hT hd).trans_eq (by unfold r; ring)
  have ht' : r ≤ (n+1)*r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hx' := hx.trans (Nat.mul_le_mul_left _ ht')
  have hu' := hu.trans (Nat.mul_le_mul_left _ ht')
  rw [mul_assoc (coeff K D c),mul_left_comm (n+1) (coeff K D c),
    mul_left_comm (n+1) (bobFactor K D c)] at *
  change x ≤ coeff K D c * r ∧ y ≤ coeff K D c * ((n+1)*r) ∧
    y+u+x+40 ≤ coeff K D c * ((n+1)*r)
  unfold coeff
  simp only [add_mul] at hy hx' hu' ht' ⊢
  omega

end CDS.Pulse.Rates.Budget

end

end Part

/- Pulse.Rates.BudgetProtocol -/
section Part

/-!
# From a qualified law to the four-phase resource bounds

The sampler gives one binary INDEX protocol with conditional errors
at most 1/100. We absorb its logarithmic factors using the strict rate
margin. The existing conditional compiler then supplies both ordinary
fixed-error CDS and perfect disclosure for every Boolean table.
-/



noncomputable section
namespace CDS.Pulse.Rates

namespace Budget

open Independent
open Retrieval (Chain)

variable {h n T b D K c : ℕ} {C : ℝ}

def experiment (b : ℕ) (L : Law (Fin (levels h).length) 24 (levels h)) :=
  L.trial (fun _ hl => (legal hl).1) (prefixLevels h).length
    (inv_nonneg.mpr (by positivity : 0 ≤ (2:ℝ)^b))
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

set_option synthInstance.maxSize 8192 in
theorem finite {X : Type} (f : X → Input n → Bool)
    (a : Chain n ((levels h).length + 2) c)
    (L : Law (Fin (levels h).length) 24 (levels h)) (hL : Separated L)
    (he : (experiment b L).IndependentErrors (Fin T))
    (hp : (experiment b L).Packing (batches (levels h).length T) (D * Nat.log 2 (n+2))
      Fin.val C (tolerance (levels h).length))
    (ht : 2^(levels h).length ≤ T)
    (hd : (levels h).length ≤ K * Nat.log 2 (n+2)) :
    ∃ r x y : ℕ, ∃ p : BitProtocol X n r x y, p.ConditionalErrors f (1/100) ∧
      p.UniformBob ∧
      x ≤ coeff K D c * Nat.log 2 (n+2)^53 * T ∧
      y ≤ (n+1) * (coeff K D c * Nat.log 2 (n+2)^53 * T) ∧
      r ≤ (n+1) * (coeff K D c * Nat.log 2 (n+2)^53 * T) := by
  let R := batches (levels h).length T
  let k := D * Nat.log 2 (n+2)
  have hl : CDS.Pulse.Legal (levels h) := fun _ h => (legal h).1
  have hc := (experiment b L).compile (f:=f) he hp (Masks.card a R k 24)
    (tree_card (levels h) hl T) (fun p =>
      Masks.access a R L rfl rfl hl hL (prefixLevels h).length
        (inv_nonneg.mpr (by positivity : 0 ≤ (2:ℝ)^b))
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) p f)
  dsimp only at hc
  rw [Fintype.card_fin] at hc
  obtain ⟨p,hp',hu⟩ := hc
  obtain ⟨hx,hy,hr⟩ := widths a ht hd D
  exact ⟨_,_,_,p,hp',hu,hx,hy,hr⟩

/-- Save one power for Alice and absorb every fixed logarithmic factor.
The same constant pays for Bob and the whole shared tape. -/
theorem absorb_widths (A J : ℕ) :
    ∃ R : ℕ, ∀ n T : ℕ,
      (T:ℝ) ≤ A * (n+1:ℝ)^(1.287910346:ℝ) * (Nat.log 2 (n+2):ℝ) →
      let w := J * Nat.log 2 (n+2)^53 * T
      (w:ℝ) ≤ R * (n+1:ℝ)^((2.28791035:ℝ)-1) ∧
      (↑((n+1)*w:ℕ):ℝ) ≤ R * (n+1:ℝ)^(2.28791035:ℝ) := by
  obtain ⟨R,hR⟩ := absorb (by norm_num : (1.287910346:ℝ) < 1.28791035) (J*A) 54
  refine ⟨R,?_⟩
  intro n T ht w
  have h₁ : (w:ℝ) ≤ R * (n+1:ℝ)^(1.28791035:ℝ) := by
    refine le_trans ?_ (hR n)
    unfold w
    push_cast
    refine (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ (J:ℝ) * (Nat.log 2 (n+2):ℝ)^53)).trans_eq ?_
    ring
  constructor
  · rw [show (2.28791035:ℝ)-1 = 1.28791035 by norm_num]
    exact h₁
  · push_cast
    rw [show (2.28791035:ℝ) = 1.28791035 + 1 by norm_num,Real.rpow_add_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n+1:ℝ))).trans_eq (by ring)

end Budget

open Budget

/-- The conditional INDEX protocol, including every sampling bit. -/
theorem base (hq : Qualified) : CDS.StageBridge.Base 2.28791035 := by
  obtain ⟨A,_,hs⟩ := schedule_at
  obtain ⟨C,hC,hq⟩ := hq
  obtain ⟨c,hchain⟩ := Retrieval.short_chain
  obtain ⟨D,hD⟩ := seed_factor C hC A (period+2)
  obtain ⟨R,hR⟩ := absorb_widths A (coeff (period+2) D c)
  refine ⟨R,fun n _ => ?_⟩
  let h := copies n
  obtain ⟨b,T,hT,ht,_,hu,hcorrect,hprivate⟩ := hs n
  obtain ⟨L,hL,hgood⟩ := hq h (copies_pos n)
  obtain ⟨he,hchange⟩ := hgood T b hcorrect hprivate
  have hd : (levels h).length ≤ (period+2) * Nat.log 2 (n+2) :=
    (Nat.le_succ _).trans (length_log n)
  have hp := hD (experiment b L) hT hu hd hchange
  have hlen : Nat.log 2 (n+1) + 3 ≤ (levels h).length + 2 := by
    exact Nat.add_le_add_right (length_bounds n).1 2
  obtain ⟨a⟩ := hchain n _ hlen
  have ht' : 2^(levels h).length ≤ T := by rw [levels_eq,List.length_append]; exact ht
  obtain ⟨r,x,y,P,hP,_,hx,hy,hr⟩ :=
    Budget.finite (X:=Input n → Bool) (fun f y => f y) a L hL he hp ht' hd
  obtain ⟨ha,hb⟩ := hR n T hu
  exact ⟨r,x,y,P,hP,(Nat.cast_le.mpr hx).trans ha,
    (Nat.cast_le.mpr hy).trans hb,(Nat.cast_le.mpr hr).trans hb⟩

/-- The remaining hypothesis is precisely the packed law comparison. -/
theorem upper (hq : Qualified) : CDS.Paper.FourPhase :=
  CDS.Paper.upperAt (by norm_num : (1:ℝ) ≤ 2.28791035)
    (CDS.StageBridge.lift (by norm_num) (base hq))

end CDS.Pulse.Rates

end

end Part

/- Pulse.Rates -/
section Part

/-!
# Four-phase classical disclosure

`certificate` checks the real-valued rate test, including the comparison
for every time in the interval. `schedule_at` realizes these rates by
finite lists of levels and independent experiments. `packed_products`
bounds the actual products of the discrete schedule on every prefix.
`upper` converts any law satisfying `Qualified` to the two stated CDS
bounds. The verification of that law is separate from the rate proof.
-/



namespace CDS.Pulse.Rates

/-- All numerical conditions for the strict schedule. -/
structure Certificate : Prop where
  slopes : 0 < f₄ ∧ f₄ < f₃ ∧ f₃ < f₂ ∧ f₂ < f₁ ∧ f₁ < 1
  prefix_cost : ∀ t, t ≤ p → X t = B t
  survival : ∀ t, 0 < t → 0 < X t ∧ X t < t
  tail : (0 < x₃ ∧ x₃ < 1-f*c ∧ x₃ + 2*(f*c) < 1) ∧
    (0 < x₄ ∧ x₄ < 1-g*c ∧ x₄ + 2*(g*c) < 1)
  proposal : 0 < η ∧ η + ε < ξ / 2
  all_times : ∀ t, 0 ≤ t → t ≤ K → Z t + ξ*t ≤ F (X t)
  shortening : ∀ m, 0 ≤ m → m ≤ K →
    ∃ l, m ≤ l ∧ l ≤ K ∧ (l = K ∨ X l = (1+ε)*m) ∧ X l ≤ (1+ε)*m ∧
      ∀ t, m ≤ t → t ≤ l → m + ξ/2*t ≤ m + F m - Z t - η*(t-m)
  cost : X K < D ∧ 0.287910344 < D/K ∧ D/K < 0.287910345

theorem certificate : Certificate :=
  ⟨F_slopes, fun _ => X_prefix, fun _ => X_bounds, tail_slopes,
    ⟨η_bounds.1,penalty⟩, fun _ => packing, fun _ => cutoff, ⟨X_end_lt_D,overhead⟩⟩

end CDS.Pulse.Rates

end Part

/- Pulse.Result -/
section Part

/-!
# Four-phase disclosure for arbitrary Boolean tables

The comparison estimate handles an aligned prefix of averaged tickets.
Monotonicity then gives the estimate for every allowed order in the hybrid.
Choosing one design simultaneously for both errors yields an ordinary
protocol, to which the resource bound and exact compiler apply.
-/

noncomputable section

namespace CDS.Pulse.Roll
open Disclosure Independent Finset
open Rates (W blocks prefixLevels tailLevels)
open scoped BigOperators Classical

theorem qualified : Rates.Qualified := by
  obtain ⟨C,hC,hc⟩ := comparison
  refine ⟨budget W C, mul_nonneg (add_nonneg (sq_nonneg _) (by linarith)) (by positivity),
    fun h hh => ⟨law (valid h), separated (valid h), ?_⟩⟩
  intro T b hcorr hpriv
  have hl : Legal (Rates.levels h) := fun _ h => (Rates.legal h).1
  let u := ((2:ℝ)^b)⁻¹
  have hu : 0 ≤ u := inv_nonneg.mpr (by positivity)
  have hu' : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let cut := (prefixLevels h).length
  let R := (law (valid h)).trial hl cut hu hu'
  refine ⟨errors (valid h) hl hu hu' _ _ (Rates.levels_eq h) hcorr hpriv, ?_⟩
  intro s E j hj he
  let f := R.signal s false
  have hn := R.signal_nn s false
  by_cases hjw : j.val < W
  · exact (oneStep_basic f hn (R.signal_avg s false) hj).trans (first_budget hC hjw)
  obtain ⟨P,Q,heq,hq,hlo,hhi⟩ := split_blocks (valid h) (le_of_not_gt hjw) j.isLt
  have hv : Valid (P++Q) := heq.symm ▸ valid h
  have hab : P.flatten ++ Q.flatten = Rates.levels h := by rw [← List.flatten_append, heq]; rfl
  have hlen : (Rates.levels h).length = P.flatten.length + Q.flatten.length := by
    rw [← hab,List.length_append]
  let m := P.flatten.length + W
  have hsub : early (Rates.levels h).length m ⊆ E := by
    intro i hi
    exact he i (((mem_filter.mp hi).2).trans_le hlo)
  refine (oneStep_mono f hn hsub hj).trans ?_
  let p := if s then u else 0
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by unfold p; split; exact ⟨hu,hu'⟩; simp
  have hy := hc h hh P Q hv hq hab cut p hp false (j.val-P.flatten.length)
    (by omega) (by omega)
  change score (fire (P.flatten++Q.flatten) cut p (weight (P++Q)) false)
    m (Q.flatten.length-W) (j.val-P.flatten.length-W) ≤ C / 2^P.flatten.length at hy
  rw [hab, heq, Nat.sub_sub] at hy
  have hx := boundary (fire (Rates.levels h) cut p (weight (blocks h)) false)
    f (unfoldTree (Rates.levels h) hl) (signal_def (valid h) hl cut hu hu' s false) j hlo
  refine hx.le.trans ?_
  have hlen' : (blocks h).flatten.length = P.flatten.length + Q.flatten.length := hlen
  rw [show (blocks h).flatten.length - (P.flatten.length + W) = Q.flatten.length - W by omega]
  exact hy.trans (scale_budget hC hhi)

theorem upper : Paper.FourPhase := Rates.upper qualified

end CDS.Pulse.Roll

end

end Part

/- Campaign model and communication bound -/
open PolynomialPSM
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace CDS.Campaign

/-- Count a fiber using the exact convention of the campaign. -/
theorem count {α β : Type} [Fintype α] (f : α → β) (v : β) :
    fiberCount f v = Nat.card {r : α // f r = v} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable {n r a b : ℕ}

/-- Only the secret and its decoded value use a different bit representation.
The two inputs, the entire shared tape and both messages stay unchanged. -/
def protocol (p : BitProtocol (Bits n) n r a b) : CDSProtocol n n where
  seedBits := r
  aliceBits := a
  bobBits := b
  alice x s := p.alice x (if s then 1 else 0)
  bob := p.bob
  decode x y u v := decide (p.decode x y u v = 1)

theorem valid (p : BitProtocol (Bits n) n r a b) {g : Bits n → Bits n → Bool}
    (h : p.Perfect g) : (protocol p).Valid g := by
  constructor
  · intro x y s t hg
    change CDS.Input r at t
    change decide (p.decode x y (p.alice x (if s then 1 else 0) t) (p.bob y t) = 1) = s
    rw [h.1 x y hg]
    cases s <;> simp
  · intro x y hg v
    rw [count, count]
    exact h.2 x y hg v

theorem upper : Paper.UpperAt 2.28791035 := CDS.Pulse.Roll.upper

end CDS.Campaign

end

theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ g : Bits n → Bits n → Bool, ∃ p : CDSProtocol n n, p.Valid g ∧
        ((p.aliceBits + p.bobBits : ℕ) : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((3.28791035 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C, hC, bound⟩ := CDS.Campaign.upper
  obtain ⟨K, hK⟩ := exists_nat_gt C
  refine ⟨K, ?_⟩
  intro n hn g
  obtain ⟨r, a, b, p, hp, _, _, hab, _⟩ := (bound n hn (Bits n) g).2
  refine ⟨CDS.Campaign.protocol p, CDS.Campaign.valid p hp, hab.trans ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_le_mul hK.le
    (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))
    (by positivity) (by positivity)
