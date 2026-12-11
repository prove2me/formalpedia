-- Prove2me | Definitions.hex_a2.hex_bb.Def_SQChunk038
-- name    : SQChunk038
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:28:38.083639+00:00
-- url     : https://prove2.me/theorems/a2bbf541-ccba-5225-8e2b-294a0ff6dcc5
-- title:
--   SquareExp chunk 038
-- statement:
--   SquareExp chunk 038, the next block in the tensor-spectrum multiplicative theory: price-space, routing, spectrum-extension and spectral-placement constructions with their comparison estimates, following the established staged handoff under handoffs/squareexp. Formalization note: staged handoff, sandbox lake build OK wall 16.1s (8743 jobs); the chunk imports its declared predecessors Def_SQChunk009/010/034/035/037.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_38.lean (gate run117).

import Definitions.hex_05.hex_a4.Def_SQChunk009
import Definitions.hex_30.hex_5d.Def_SQChunk010
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_42.hex_73.Def_SQChunk035
import Definitions.hex_27.hex_68.Def_SQChunk037
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Prices.Space -/
/-!
# Compactness of ordinary prices of bounded scale

We use base-two logarithms. A zero input is assigned a dummy value
of zero, common to every price. It therefore gives no information
in equality or continuity tests.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open Set
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

def values (d : ℝ) (f : Tensor K S →+* ℝ) (A : Tensor K S) : ℝ :=
  d * (Real.log (f A) / Real.log 2)

variable (K S) in
def ordinary (D : ℝ) : Set (Tensor K S → ℝ) :=
  {P | ∃ d ∈ Icc 0 D, ∃ f : Tensor K S →+* ℝ, Monotone f ∧ P = values d f}

variable [Nonempty S]

theorem value_one_le {f : Tensor K S →+* ℝ} (hf : Monotone f) {A : Tensor K S}
    (h : A ≠ 0) : 1 ≤ f A := by
  simpa using hf (one_le A h)

theorem values_nonneg {d : ℝ} (hd : 0 ≤ d) {f : Tensor K S →+* ℝ} (hf : Monotone f)
    (A : Tensor K S) : 0 ≤ values d f A := by
  by_cases h : A = 0
  · simp [values, h]
  exact mul_nonneg hd (div_nonneg (Real.log_nonneg (value_one_le hf h)) (Real.log_nonneg (by norm_num)))

theorem compact_ordinary (D : ℝ) : IsCompact (ordinary K S D) := by
  let T := Tensor K S
  let v (x : ℝ × (T → ℝ≥0)) (a : T) := x.1 * (Real.log (max 1 (x.2 a : ℝ)) / Real.log 2)
  have hv : Continuous v := by
    apply continuous_pi
    intro a
    have h : Continuous (fun x : ℝ × (T → ℝ≥0) => max 1 (x.2 a : ℝ)) := by fun_prop
    exact continuous_fst.mul ((h.log (fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne')).div_const _)
  have ev (d : ℝ) (g : T → ℝ≥0) (f : T →+* ℝ) (hf : Monotone f) (he : ∀ A, ↑(g A) = f A) :
      v (d, g) = values d f := by
    funext A
    unfold v values
    rw [he]
    by_cases h : A = 0
    · simp [h]
    · rw [max_eq_right (value_one_le hf h)]
  have h : ordinary K S D = v '' (Icc 0 D ×ˢ Spectrum.points T) := by
    ext P
    constructor
    · rintro ⟨d, hd, f, hf, rfl⟩
      have hn (A : T) : 0 ≤ f A := by simpa using hf (zero_le A)
      let g : T →+* ℝ≥0 :=
        { toFun := fun A => ⟨f A, hn A⟩
          map_zero' := Subtype.ext (map_zero f)
          map_one' := Subtype.ext (map_one f)
          map_add' := fun a b => Subtype.ext (f.map_add a b)
          map_mul' := fun a b => Subtype.ext (f.map_mul a b) }
      exact ⟨(d, g), ⟨hd, g, hf, rfl⟩, ev d g f hf (fun _ => rfl)⟩
    · rintro ⟨⟨d, g⟩, ⟨hd, f, hf, he⟩, rfl⟩
      let f' := NNReal.toRealHom.comp f
      have hf' : Monotone f' := hf
      refine ⟨d, hd, f', hf', ev d g f' hf' ?_⟩
      intro A
      exact congrArg NNReal.toReal (congrFun he A).symm
  rw [h]
  exact (isCompact_Icc.prod (Spectrum.compact_points exists_bound)).image hv

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

section
/-!
# Compatible realizations of a finite price placement

A witness on the enlarged marking can have a different scale. Its
scale bound comes from the diameter and the number of names.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral

variable {K S T : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
variable {Y : Type*} [MetricSpace Y]

def Realized (x : S → Y) (P : Tensor K S → ℝ) (D : ℝ) : Prop :=
  (∀ a b, dist (x a) (x b) ≤ D) ∧
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (z : U → Y),
    (∀ i j, dist (Sum.elim x z i) (Sum.elim x z j) ≤ 2 * D) →
    ∃ Q ∈ Tensor.ordinary K (S ⊕ U) (2 * D * Fintype.card (S ⊕ U)),
      (∀ A, Q (Tensor.pad U A) = P A) ∧
      ∀ i j, Q (Tensor.wire K i j 2) = dist (Sum.elim x z i) (Sum.elim x z j)

theorem Realized.zero {x : S → Y} {P : Tensor K S → ℝ} {D : ℝ} (h : Realized x P D) :
    P 0 = 0 := by
  let i := Classical.arbitrary S
  have hD : 0 ≤ D := dist_nonneg.trans (h.1 i i)
  have hd (a b : S) : dist (x a) (x b) ≤ 2 * D := (h.1 a b).trans (by linarith)
  obtain ⟨_, ⟨d, _, f, _, rfl⟩, he, _⟩ := h.2 S x (fun j k => by cases j <;> cases k <;> exact hd _ _)
  rw [← he, (Tensor.padding S).zero]
  simp [Tensor.values]

variable (K Y) in
def SpectralSpace : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (x : S → Y),
    ∃ P : Tensor K S → ℝ, (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
      ∀ D : ℝ, 0 < D → (∀ a b, dist (x a) (x b) ≤ D) → Realized x P D

variable (K) in
def Represents [Fintype T] [DecidableEq T] (P : Tensor K T → ℝ) (x : T → Y) : Prop :=
  (∀ a b, P (Tensor.wire K a b 2) = dist (x a) (x b)) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (z : S → T) (D : ℝ),
      0 < D → (∀ a b, dist (x (z a)) (x (z b)) ≤ D) →
        Realized (x ∘ z) (P ∘ Tensor.place z) D

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Preservation of shared labels and wire distances under extension -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  (U : Type) [Fintype U] [DecidableEq U]

theorem pad_shared (V : Finset S) (n : ℕ) :
    pad U (shared K V n) = shared K (V.image Sum.inl) n := by
  rw [← place_inl, place_shared]

theorem pad_wire (a b : S) (n : ℕ) :
    pad U (wire K a b n) = wire K (.inl a) (.inl b) n := by
  simp [wire, pad_shared]

variable {U}

theorem dist_pad {f : Tensor K S →+* ℝ} {g : Tensor K (S ⊕ U) →+* ℝ}
    (h : ∀ B, g (pad U B) = f B) (a b : S) :
    dist g (.inl a) (.inl b) = dist f a b := by
  unfold dist
  rw [← pad_wire, h]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Simultaneous geodesic placement

Fold all new sites onto the first and then the second endpoints.
One extension interpolates these evaluations from above. The triangle
inequality forces equality on each of the prescribed endpoint distances.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S U : Type} [Field K] [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]

def foldSites (a : U → S) : Tensor K (S ⊕ U) →+* Tensor K S :=
  group (Sum.elim id a) (fun s => ⟨.inl s, rfl⟩)

theorem foldSites_mono (a : U → S) : Monotone (foldSites (K := K) a) := group_mono _ _

theorem foldSites_wire (a : U → S) (x y : S ⊕ U) (n : ℕ) :
    foldSites a (wire K x y n) = wire K (Sum.elim id a x) (Sum.elim id a y) n :=
  group_wire _ _ x y n

theorem foldSites_pad [Nonempty S] (a : U → S) (B : Tensor K S) :
    foldSites a (pad U B) = B := group_pad _ _ (fun _ => rfl) B

/-- Two sharp distance bounds for a geodesic position at parameter t. -/
def Between (f : Tensor K S →+* ℝ) (a x b : S) (t : ℝ) : Prop :=
  dist f a x = t * dist f a b ∧ dist f x b = (1 - t) * dist f a b

theorem between_of_le (f : Tensor K S →+* ℝ) (hf : Monotone f) {a x b : S} {t : ℝ}
    (ha : dist f a x ≤ t * dist f a b) (hb : dist f x b ≤ (1 - t) * dist f a b) :
    Between f a x b t := by
  have h := dist_triangle f hf a x b
  constructor <;> linarith

theorem geodesic [Nonempty S] (f : Tensor K S →+* ℝ) (hf : Monotone f)
    (a b : U → S) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ g : Tensor K (S ⊕ U) →+* ℝ, Monotone g ∧ (∀ B, g (pad U B) = f B) ∧
      (∀ i, Between g (.inl (a i)) (.inr i) (.inl (b i)) t) ∧
      (∀ X, g X ≤ f (foldSites a X) ^ (1 - t) * f (foldSites b X) ^ t) := by
  let v (c : U → S) := f.comp (foldSites c)
  have hv (c : U → S) : Monotone (v c) := hf.comp (foldSites_mono c)
  have he (c : U → S) (B : Tensor K S) : v c (pad U B) = f B :=
    congrArg f (foldSites_pad c B)
  obtain ⟨g, hg, eg, h⟩ := interpolate f hf (v b) (v a) (hv b) (hv a) (he b) (he a) ht ht'
  have hu (X : Tensor K (S ⊕ U)) : g X ≤ f (foldSites a X) ^ (1 - t) * f (foldSites b X) ^ t :=
    (h X).trans_eq (mul_comm _ _)
  refine ⟨g, hg, eg, ?_, hu⟩
  have hd (x y : S ⊕ U) : dist g x y ≤
      (1 - t) * dist f (Sum.elim id a x) (Sum.elim id a y) +
      t * dist f (Sum.elim id b x) (Sum.elim id b y) := by
    have hxy := hu (wire K x y 2)
    rw [foldSites_wire, foldSites_wire, price_wire g hg _ _ (by decide),
      price_wire f hf _ _ (by decide), price_wire f hf _ _ (by decide)] at hxy
    have hpos : 0 < (2 : ℝ) := by norm_num
    simp only [Nat.cast_ofNat, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos] at hxy
    have hd := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hxy
    simpa only [mul_comm] using hd
  intro i
  apply between_of_le g hg
  · simpa [dist_pad eg, dist_self] using hd (.inl (a i)) (.inr i)
  · simpa [dist_pad eg, dist_self] using hd (.inr i) (.inl (b i))

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Prices.Motion.TreePrice -/
/-! Sparse matrix approximation with an explicit factorization of the error. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Finset
open scoped Classical

variable {F X Y Z : Type} [Field F]

def Low (M : Matrix X Y F) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ b ∧
    ∃ P : Matrix X I F, ∃ Q : Matrix I Y F, M = P * Q

theorem Low.zero : Low (0 : Matrix X Y F) 0 :=
  ⟨Empty, inferInstance, by simp, 0, 0, by simp⟩

theorem Low.mono {M : Matrix X Y F} {b c : ℝ} (h : Low M b) (he : b ≤ c) : Low M c := by
  obtain ⟨I, _, hb, H⟩ := h
  exact ⟨I, inferInstance, hb.trans he, H⟩

theorem Low.add {M N : Matrix X Y F} {b c : ℝ} (h : Low M b) (h' : Low N c) :
    Low (M + N) (b + c) := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  obtain ⟨J, _, hj, R, S, rfl⟩ := h'
  refine ⟨I ⊕ J, inferInstance, by simpa using add_le_add hi hj,
    fun x => Sum.elim (P x) (R x), Sum.elim Q S, ?_⟩
  ext x y
  change (∑ i, P x i * Q i y) + (∑ j, R x j * S j y) =
    ∑ k, Sum.elim (P x) (R x) k * (Sum.elim Q S k) y
  rw [Fintype.sum_sum_type]
  rfl

theorem Low.left [Fintype X] {M : Matrix X Y F} {b : ℝ} (h : Low M b) (N : Matrix Z X F) :
    Low (N * M) b := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  exact ⟨I, inferInstance, hi, N * P, Q, (Matrix.mul_assoc _ _ _).symm⟩

theorem Low.right [Fintype Y] {M : Matrix X Y F} {b : ℝ} (h : Low M b) (N : Matrix Y Z F) :
    Low (M * N) b := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h
  exact ⟨I, inferInstance, hi, P, Q * N, Matrix.mul_assoc _ _ _⟩

theorem Low.full [Fintype Y] (M : Matrix X Y F) : Low M (Fintype.card Y) :=
  ⟨Y, inferInstance, le_rfl, M, 1, by simp⟩

theorem Low.sub {M N : Matrix X Y F} {r s : ℝ} (h : Low M r) (h' : Low N s) :
    Low (M - N) (r + s) := by
  obtain ⟨I, _, hi, P, Q, rfl⟩ := h'
  rw [sub_eq_add_neg]
  exact h.add ⟨I, inferInstance, hi, -P, Q, by simp⟩

theorem approx_mul [Fintype X] {M N P Q : Matrix X X F} {r s : ℝ}
    (hp : Low (M - P) r) (hq : Low (N - Q) s) : Low (M * N - P * Q) (r + s) := by
  rw [show M * N - P * Q = (M - P) * N + P * (N - Q) by rw [sub_mul, mul_sub]; abel]
  exact (hp.right _).add (hq.left _)

/-- Upper bound the coordinatewise displacement on all but the active
register. -/
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Registers (n m : ℕ) := Fin (n + 1) → Bits m

variable {n m : ℕ}

def Near (M : Matrix (Registers n m) (Registers n m) F) (t b : ℝ) : Prop :=
  ∃ N, Low (M - N) b ∧ ∀ x y, N x y ≠ 0 → ∀ j ≠ 0, (hammingDist (x j) (y j) : ℝ) ≤ t

variable {M N : Matrix (Registers n m) (Registers n m) F} {a b c d : ℝ}

theorem Near.exact (hM : ∀ x y, M x y ≠ 0 → ∀ j ≠ 0, x j = y j) : Near M 0 0 :=
  ⟨M, by rw [sub_self]; exact Low.zero, fun x y h j hj => by simp [hM x y h j hj]⟩

theorem Near.mul (h : Near M a b) (h' : Near N c d) : Near (M * N) (a + c) (b + d) := by
  obtain ⟨P, hp, hp'⟩ := h
  obtain ⟨Q, hq, hq'⟩ := h'
  refine ⟨P * Q, ?_, fun x y hxy j hj => ?_⟩
  · exact approx_mul hp hq
  · obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ z, P x z * Q z y) ≠ 0 from hxy)
    calc
      _ ≤ (hammingDist (x j) (z j) : ℝ) + hammingDist (z j) (y j) := by
        exact_mod_cast hammingDist_triangle (x j) (z j) (y j)
      _ ≤ _ := add_le_add (hp' _ _ (left_ne_zero_of_mul hz) j hj)
        (hq' _ _ (right_ne_zero_of_mul hz) j hj)

theorem Near.mono (h : Near M a b) (h₁ : a ≤ c) (h₂ : b ≤ d) : Near M c d := by
  obtain ⟨P, hp, hp'⟩ := h
  exact ⟨P, hp.mono h₂, fun x y h j hj => (hp' x y h j hj).trans h₁⟩

theorem diag_low [DecidableEq X] (u : Finset X) :
    Low (Matrix.diagonal (fun x : X => if x ∈ u then (1 : F) else 0)) u.card := by
  refine ⟨↥u, inferInstance, by simp, fun x j => if x = j.val then 1 else 0,
    fun j y => if y = j.val then 1 else 0, ?_⟩
  ext x y
  change _ = ∑ j : u, (if x = j.val then (1 : F) else 0) * (if y = j.val then 1 else 0)
  rw [sum_coe_sort u (fun j => (if x = j then (1 : F) else 0) * (if y = j then 1 else 0))]
  by_cases h : x = y <;> simp [h]

/-- Delete rows and columns in an exceptional set. -/
theorem Near.crop (u : Finset (Registers n m))
    (h : ∀ x ∉ u, ∀ y ∉ u, M x y ≠ 0 → ∀ j ≠ 0, (hammingDist (x j) (y j) : ℝ) ≤ a) :
    Near M a (2 * u.card) := by
  let P := Matrix.diagonal (fun x => if x ∈ u then (1 : F) else 0)
  let Q := Matrix.diagonal (fun x => if x ∈ u then (0 : F) else 1)
  have hq : P = 1 - Q := by
    ext x y
    by_cases he : x = y <;> by_cases hx : y ∈ u <;> simp [P, Q, he, hx]
  refine ⟨Q * M * Q, ?_, fun x y hxy => ?_⟩
  · have hp : Low P u.card := diag_low u
    rw [show M - Q * M * Q = P * M + Q * M * P by rw [hq, sub_mul, mul_sub, one_mul, mul_one]; abel, two_mul]
    exact (hp.right M).add (hp.left _)
  · simp [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ite, ite_mul] at hxy
    exact h x hxy.2.1 y hxy.1 hxy.2.2

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

section
/-!
# Binary Hamming balls

Weight each mismatch by a factor in `(0,1)`. The total mass factors by
coordinate. Two choices of the factor bound small balls and both tails
outside a fixed neighborhood of half the word length.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Finset Real

private theorem mass {m : ℕ} (x : Fin m → Bool) (r : ℝ) :
    ∑ y, r ^ hammingDist x y = (1 + r) ^ m := by
  let f (i : Fin m) (b : Bool) := if x i ≠ b then r else 1
  have hy (y : Fin m → Bool) : r ^ hammingDist x y = ∏ i, f i (y i) := by
    simp only [f, prod_ite, prod_const, one_pow, mul_one, hammingDist]
  have hi (i : Fin m) : ∑ b, f i b = 1 + r := by
    unfold f
    cases x i <;> simp [add_comm]
  simp_rw [hy]
  rw [← Fintype.prod_sum f]
  simp only [hi, prod_const, card_univ, Fintype.card_fin]

private theorem weighted_ball {m : ℕ} (x : Fin m → Bool) {r a d : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hd : log (1 + r) - a * log r ≤ d * log 2) :
    (#{y | (hammingDist x y : ℝ) ≤ a * m} : ℝ) ≤ (2 : ℝ) ^ (d * m) := by
  let S := (univ : Finset (Fin m → Bool)).filter fun y => (hammingDist x y : ℝ) ≤ a * m
  apply (mul_le_mul_iff_left₀ (exp_pos (log r * (a * m)))).mp
  calc
    _ = ∑ _ ∈ S, exp (log r * (a * m)) := by simp [S]
    _ ≤ ∑ y ∈ S, r ^ hammingDist x y := by
      apply sum_le_sum
      intro y hy
      rw [← rpow_natCast, rpow_def_of_pos hr]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_filter.mp hy).2 (log_nonpos hr.le hr'))
    _ ≤ ∑ y, r ^ hammingDist x y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = (1 + r) ^ m := mass x r
    _ ≤ _ := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity), rpow_def_of_pos (by norm_num), ← exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]

theorem ball_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, ∀ x : Fin m → Bool,
      (#{y | (hammingDist x y : ℝ) ≤ t * m} : ℝ) ≤ (2 : ℝ) ^ (δ * m) := by
  let b := δ * log 2 / 2
  have hb : 0 < b := by unfold b; positivity
  let r := min b (1 / 2)
  have hr : 0 < r := lt_min hb (by norm_num)
  have hr' : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hk : log r < 0 := log_neg hr hr'
  refine ⟨-b / log r, div_pos_of_neg_of_neg (neg_neg_of_pos hb) hk, fun _ x => weighted_ball x hr hr'.le ?_⟩
  rw [div_mul_cancel₀ _ hk.ne]
  have he := log_le_sub_one_of_pos (show 0 < 1 + r by positivity)
  have hl : r ≤ b := min_le_left _ _
  unfold b at hl ⊢
  linarith

private theorem below_half {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∀ x : Fin m → Bool,
      (#{y | (hammingDist x y : ℝ) ≤ a * m} : ℝ) ≤ (2 : ℝ) ^ ((1 - δ) * m) := by
  let r := a + 1 / 2
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  have h₁ := log_le_sub_one_of_pos (show 0 < (1 + r) / 2 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hr)) hr.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at h₂
  have h₃ := mul_lt_mul_of_neg_right (show a < r / 2 by unfold r; linarith) (log_neg hr hr')
  have hl : log (1 + r) - a * log r < log 2 := by linarith
  have hp : 0 < log 2 := by positivity
  refine ⟨1 - (log (1 + r) - a * log r) / log 2,
    sub_pos.mpr ((div_lt_one hp).mpr hl), fun _ x => weighted_ball x hr hr'.le ?_⟩
  rw [sub_sub_cancel, div_mul_cancel₀ _ hp.ne']

private theorem opposite {m : ℕ} (x : Fin m → Bool) :
    hammingDist (fun _ => false) x + hammingDist (fun _ => true) x = m := by
  have he : (univ.filter (fun i => true ≠ x i)) = univ.filter (fun i => ¬false ≠ x i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    cases x i <;> simp
  rw [hammingDist, hammingDist, he, card_filter_add_card_filter_not]
  simp

theorem tail_bound {t : ℝ} (ht : 0 < t) : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
    (#{x : Fin m → Bool | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : ℝ) ≤
      2 * (2 : ℝ) ^ ((1 - δ) * m) := by
  let a := max 0 (1 / 2 - t)
  obtain ⟨δ, hd, hb⟩ := below_half (le_max_left _ _) (show a < 1 / 2 from max_lt (by norm_num) (by linarith))
  refine ⟨δ, hd, fun m => ?_⟩
  let S (b : Bool) := (univ : Finset (Fin m → Bool)).filter
    fun x => (hammingDist (fun _ => b) x : ℝ) ≤ a * m
  have h : ({x : Fin m → Bool | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : Finset _) ⊆
      S false ∪ S true := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, lt_abs] at hx
    simp only [S, mem_union, mem_filter, mem_univ, true_and]
    have he : (hammingDist (fun _ => false) x : ℝ) + hammingDist (fun _ => true) x = m :=
      by exact_mod_cast opposite x
    have ha := mul_le_mul_of_nonneg_right (show 1 / 2 - t ≤ a from le_max_right _ _) (Nat.cast_nonneg m)
    rcases hx with hx | hx
    · right; linarith
    · left; linarith
  have hh := (card_le_card h).trans (card_union_le _ _)
  calc
    _ ≤ ((S false).card : ℝ) + (S true).card := by exact_mod_cast hh
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hb m _) (hb m _)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# The field generated by rational powers of a parameter

Taking a subfield of the Hahn field equips rational expressions with
their lowest-exponent valuation. Only finite expressions are admitted.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

def seriesField (E : Type*) [Field E] : Subfield (HahnSeries ℚ E) :=
  Subfield.closure {x | ∃ r : ℚ, ∃ a : E, HahnSeries.single r a = x}

abbrev K0 (E : Type*) [Field E] := ↥(seriesField E)

namespace K0

variable {E L : Type*} [Field E] [Field L]

private theorem single_mem (r : ℚ) (a : E) : HahnSeries.single r a ∈ seriesField E :=
  Subfield.subset_closure ⟨r, a, rfl⟩

def C : E →+* K0 E := HahnSeries.C.codRestrict (seriesField E) (single_mem 0)

instance : Algebra E (K0 E) := C.toAlgebra

def t (r : ℚ) : K0 E := ⟨HahnSeries.single r 1, single_mem _ _⟩

@[simp] theorem t_zero : (t 0 : K0 E) = 1 := rfl

@[simp] theorem t_ne_zero (r : ℚ) : (t r : K0 E) ≠ 0 :=
  fun he => HahnSeries.single_ne_zero one_ne_zero (congrArg Subtype.val he)

theorem t_add (r s : ℚ) : (t (r + s) : K0 E) = t r * t s := by
  apply Subtype.ext
  change HahnSeries.single (r + s) 1 = HahnSeries.single r (1 : E) * HahnSeries.single s 1
  rw [HahnSeries.single_mul_single, mul_one]

@[simp] theorem t_neg (r : ℚ) : (t (-r) : K0 E) = (t r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← t_add, neg_add_cancel, t_zero]

theorem t_pow (r : ℚ) (n : ℕ) : (t r : K0 E) ^ n = t (n * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, t_add, pow_succ, ih]

theorem t_zpow (r : ℚ) (n : ℤ) : (t r : K0 E) ^ n = t (n * r) := by
  cases n with
  | ofNat n => simpa using t_pow (E := E) r n
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, Int.cast_neg, neg_mul, t_neg]
    rw [show (n : ℤ) + 1 = ↑(n + 1) by rfl, zpow_natCast]
    simpa using congrArg Inv.inv (t_pow (E := E) r (n + 1))

def val (E : Type*) [Field E] : AddValuation (K0 E) (WithTop ℚ) :=
  (HahnSeries.addVal ℚ E).comap (seriesField E).subtype

theorem val_def (x : K0 E) : val E x = (Subtype.val x).orderTop := HahnSeries.addVal_apply

@[simp] theorem val_t (r : ℚ) : val E (t r) = ↑r :=
  (val_def _).trans (HahnSeries.orderTop_single one_ne_zero)

@[simp] theorem val_C {a : E} (ha : a ≠ 0) : val E (C a) = 0 :=
  (val_def _).trans (HahnSeries.orderTop_single ha)

theorem induction_on {P : K0 E → Prop} (x : K0 E)
    (hc : ∀ a, P (C a)) (ht : ∀ r, P (t r))
    (ha : ∀ x y, P x → P y → P (x + y)) (hn : ∀ x, P x → P (-x))
    (hi : ∀ x, P x → P x⁻¹) (hm : ∀ x y, P x → P y → P (x * y)) : P x := by
  obtain ⟨x, hx⟩ := x
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨r, a, rfl⟩ := hx
    have he : (⟨HahnSeries.single r a, single_mem r a⟩ : K0 E) = t r * C a := by
      apply Subtype.ext
      change _ = HahnSeries.single r (1 : E) * HahnSeries.single 0 a
      rw [HahnSeries.single_mul_single, one_mul, add_zero]
    rw [he]
    exact hm _ _ (ht r) (hc a)
  | one => exact ht 0
  | add x y hx hy h k => exact ha ⟨x, hx⟩ ⟨y, hy⟩ h k
  | neg x hx h => exact hn ⟨x, hx⟩ h
  | inv x hx h => exact hi ⟨x, hx⟩ h
  | mul x y hx hy h k => exact hm ⟨x, hx⟩ ⟨y, hy⟩ h k

@[ext] theorem hom_ext {f g : K0 E →+* L} (hC : ∀ a, f (C a) = g (C a))
    (ht : ∀ r, f (t r) = g (t r)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using induction_on with
  | hc a => exact hC a
  | ht r => exact ht r
  | ha _ _ h k => rw [map_add, map_add, h, k]
  | hn _ h => rw [map_neg, map_neg, h]
  | hi _ h => rw [map_inv₀, map_inv₀, h]
  | hm _ _ h k => rw [map_mul, map_mul, h, k]

end K0
end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-! # The rational disk tree and its leaf metric -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
variable {E : Type*} [Field E]

abbrev Depth := {l : ℚ // l ≤ 1}

abbrev diskPoint (E : Type*) [Field E] := K0 E × Depth

def leaf (z : K0 E) : diskPoint E := (z, ⟨1, le_rfl⟩)

def diskGap (x y : K0 E) (a b : ℚ) : ℚ :=
  a + b - 2 * min (min a b) ((val E (x - y)).untopD 1)

def diskDist (x y : diskPoint E) : ℚ := diskGap x.1 y.1 x.2.val y.2.val

theorem diskDist_comm (x y : diskPoint E) : diskDist x y = diskDist y x := by
  unfold diskDist diskGap
  rw [add_comm, min_comm x.2.val, AddValuation.map_sub_swap]

@[simp] theorem diskDist_self (x : diskPoint E) : diskDist x x = 0 := by
  simp [diskDist, diskGap, min_eq_left x.2.property, two_mul]

theorem leaf_dist {x y : K0 E} {r : ℚ} (h : val E (x - y) = ↑r) :
    diskDist (leaf x) (leaf y) = 2 * max (1 - r) 0 := by
  simp only [diskDist, diskGap, leaf, min_self, h, WithTop.untopD_coe]
  rcases le_total 1 r with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! # Changes of coefficients and dilation of valuations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
variable {E L : Type*} [Field E] [Field L]

private def restrictSeries (f : HahnSeries ℚ E →+* HahnSeries ℚ L)
    (h : ∀ r a, f (HahnSeries.single r a) ∈ seriesField L) : K0 E →+* K0 L :=
  (f.comp (seriesField E).subtype).codRestrict (seriesField L) fun x => by
    have H : seriesField E ≤ (seriesField L).comap f :=
      Subfield.closure_le.mpr (by rintro _ ⟨r, a, rfl⟩; exact h r a)
    exact H x.property

private def mapSeries (φ : E →+* L) : HahnSeries ℚ E →+* HahnSeries ℚ L where
  toFun x := x.map φ
  map_add' x y := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_one' := by ext i; simp [HahnSeries.coeff_one, apply_ite]

private theorem mapSeries_single (φ : E →+* L) (r : ℚ) (a : E) :
    mapSeries φ (HahnSeries.single r a) = HahnSeries.single r (φ a) := by
  ext i
  change φ ((HahnSeries.single r a).coeff i) = _
  by_cases h : i = r <;> simp [h]

def map (φ : E →+* L) : K0 E →+* K0 L :=
  restrictSeries (mapSeries φ) fun r a => by
    rw [mapSeries_single]
    exact Subfield.subset_closure ⟨r, φ a, rfl⟩

@[simp] theorem map_C (φ : E →+* L) (a : E) : map φ (C a) = C (φ a) :=
  Subtype.ext (mapSeries_single φ 0 a)

@[simp] theorem map_t (φ : E →+* L) (r : ℚ) : map φ (t r) = t r :=
  Subtype.ext ((mapSeries_single φ r 1).trans (congrArg _ φ.map_one))

@[simp] theorem val_map (φ : E →+* L) (x : K0 E) : val L (map φ x) = val E x := by
  have e : (Subtype.val (map φ x)).support = (Subtype.val x).support := by
    ext i
    change φ ((Subtype.val x).coeff i) ≠ 0 ↔ (Subtype.val x).coeff i ≠ 0
    exact map_ne_zero φ
  rw [val_def, val_def]
  by_cases h : x = 0
  · simp [h]
  have hu : Subtype.val x ≠ 0 := fun he => h (Subtype.ext he)
  have hv : Subtype.val (map φ x) ≠ 0 := fun he => (map_ne_zero (map φ)).mpr h (Subtype.ext he)
  simp only [HahnSeries.orderTop_of_ne_zero hu, HahnSeries.orderTop_of_ne_zero hv, e]

private def expand (d : ℚ) (hd : 0 < d) : HahnSeries ℚ E →+* HahnSeries ℚ E :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft d) (fun _ _ => mul_left_cancel₀ hd.ne')
    (fun _ _ => mul_le_mul_iff_right₀ hd)

private theorem expand_single (d : ℚ) (hd : 0 < d) (r : ℚ) (a : E) :
    expand d hd (HahnSeries.single r a) = HahnSeries.single (d * r) a :=
  HahnSeries.embDomain_single

def dilate (d : ℚ) (hd : 0 < d) : K0 E →+* K0 E :=
  restrictSeries (expand d hd) fun r a => by
    rw [expand_single]
    exact Subfield.subset_closure ⟨d * r, a, rfl⟩

@[simp] theorem dilate_C (d : ℚ) (hd : 0 < d) (a : E) : dilate d hd (C a) = C a := by
  apply Subtype.ext
  change expand d hd (HahnSeries.single 0 a) = HahnSeries.single 0 a
  rw [expand_single, mul_zero]

@[simp] theorem dilate_t (d : ℚ) (hd : 0 < d) (r : ℚ) :
    dilate d hd (t r : K0 E) = t (d * r) :=
  Subtype.ext (expand_single d hd r 1)

theorem val_dilate (d : ℚ) (hd : 0 < d) (x : K0 E) :
    val E (dilate d hd x) = WithTop.map (fun r => d * r) (val E x) := by
  rw [val_def, val_def]
  exact HahnSeries.orderTop_embDomain

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! Binary register swap as three shears followed by a sign change. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset
open scoped Classical

variable {F X I : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype X]

def matPower (M : I → Matrix X X F) : Matrix (I → X) (I → X) F :=
  fun x y => ∏ i, M i (x i) (y i)

theorem matPower_mul (M N : I → Matrix X X F) :
    matPower (fun i => M i * N i) = matPower M * matPower N := by
  ext x y
  simp only [matPower, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

variable {n m : ℕ}

abbrev Col (n : ℕ) := Fin (n + 1) → Bool
abbrev Op (F : Type) (n m : ℕ) := Matrix (Registers n m) (Registers n m) F

def swap (i : Fin (n + 1)) (x : Fin (n + 1) → X) := x ∘ Equiv.swap 0 i

omit [Fintype X] in
@[simp] theorem swap_swap (i : Fin (n + 1)) (x : Fin (n + 1) → X) : swap i (swap i x) = x :=
  funext fun _ => congrArg x (Equiv.swap_apply_self _ _ _)

def exchange (F X : Type) [Field F] [DecidableEq X] (i : Fin (n + 1)) :
    Matrix (Fin (n + 1) → X) (Fin (n + 1) → X) F := fun x y => if y = swap i x then 1 else 0

def column (x : Registers n m) (b : Fin m) : Col n := fun i => x i b

def parallel (m : ℕ) (A : Matrix (Col n) (Col n) F) : Op F n m :=
  fun x y => ∏ b, A (column x b) (column y b)

theorem parallel_mul (A B : Matrix (Col n) (Col n) F) :
    parallel m (A * B) = parallel m A * parallel m B := by
  ext x y
  simp only [parallel, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]
  let e := Equiv.piComm (fun (_ : Fin (n + 1)) (_ : Fin m) => Bool)
  exact (e.sum_comp _).symm

theorem parallel_exchange (i : Fin (n + 1)) :
    parallel m (exchange F Bool i) = exchange F (Bits m) i := by
  ext x y
  change (∏ b, if column y b = swap i (column x b) then (1 : F) else 0) =
    if y = swap i x then 1 else 0
  by_cases h : y = swap i x
  · rw [if_pos h]
    exact prod_eq_one (fun _ _ => if_pos (by rw [h]; rfl))
  · rw [if_neg h]
    obtain ⟨a, b, he⟩ : ∃ a b, y a b ≠ swap i x a b := by simpa [funext_iff] using h
    exact prod_eq_zero (mem_univ b) (if_neg fun e => he (congrFun e a))

def starts (i : Fin (n + 1)) (b : Bool) (x : Col n) : Prop := x 0 = b ∧ x i ≠ b

def shear (i : Fin (n + 1)) (b : Bool) (v : F) : Matrix (Col n) (Col n) F :=
  fun x y => (if y = x then 1 else 0) +
    if starts i b x then (if y = swap i x then v else 0) else 0

private theorem shear_mul (i : Fin (n + 1)) (b : Bool) (v : F)
    (A : Matrix (Col n) (Col n) F) (x y : Col n) :
    (shear i b v * A) x y = A x y + if starts i b x then v * A (swap i x) y else 0 := by
  by_cases h : starts i b x <;> simp [Matrix.mul_apply, shear, h, add_mul, sum_add_distrib, ite_mul]

def signs (F : Type) [Field F] (i : Fin (n + 1)) : Matrix (Col n) (Col n) F :=
  Matrix.diagonal fun x => if starts i false x then -1 else 1

theorem exchange_shears (i : Fin (n + 1)) :
    exchange F Bool i = shear i false 1 * (shear i true (-1) * (shear i false 1 * signs F i)) := by
  ext x y
  simp only [shear_mul, swap_swap, one_mul, neg_one_mul, exchange]
  have h₁ : swap i x 0 = x i := by simp [swap]
  have h₂ : swap i x i = x 0 := by simp [swap]
  have hsame (h : x 0 = x i) : swap i x = x := by
    funext a
    simp only [swap, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hd (a : Col n) : signs F i a y =
      if y = a then (if starts i false a then -1 else 1) else 0 := by
    simp only [signs, Matrix.diagonal_apply, eq_comm (a := a)]
  simp only [hd, starts, h₁, h₂]
  rcases Bool.dichotomy (x 0) with h₀|h₀ <;> rcases Bool.dichotomy (x i) with hi|hi <;> simp [h₀, hi] at hsame ⊢ <;>
    first | rw [hsame] | split_ifs <;> ring

theorem near_signs (i : Fin (n + 1)) : Near (parallel m (signs F i)) 0 0 := by
  apply Near.exact
  intro x y h j _
  funext b
  have hb := prod_ne_zero_iff.mp h b (mem_univ b)
  by_contra he
  exact hb (Matrix.diagonal_apply_ne _ (fun he' => he (congrFun he' j)))

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# Restricting shear stages to typical words

In a shear every changed bit moves the active register in the same
direction. If both endpoints have typical weight, few bits can change.
The exceptional rows and columns have exponentially small relative size.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset
open scoped Classical

variable {F : Type} [Field F] {n m : ℕ}

private def weight (x : Registers n m) : ℝ := hammingDist (fun _ => false) (x 0)

private theorem count_dist (x y : Bits m) :
    (hammingDist x y : ℝ) = ∑ b, if x b = y b then 0 else 1 := by
  simp [hammingDist, sum_ite]

private theorem shear_dist (i : Fin (n + 1)) (b : Bool) (v : F) (x y : Registers n m)
    (h : parallel m (shear i b v) x y ≠ 0) (j : Fin (n + 1)) :
    (hammingDist (x j) (y j) : ℝ) ≤ |weight y - weight x| := by
  let s : ℝ := if b then -1 else 1
  have step (u w : Col n) (h : shear i b v u w ≠ 0) :
      (if u j = w j then (0 : ℝ) else 1) ≤
        s * ((if false = w 0 then 0 else 1) - (if false = u 0 then 0 else 1)) := by
    by_cases he : w = u
    · simp [he]
    have hh : starts i b u ∧ w = swap i u := by
      by_contra hh
      by_cases h' : starts i b u <;> simp_all [shear]
    have h₀ : u 0 = b := hh.1.1
    have h₁ : w 0 ≠ b := by simpa [hh.2, swap] using hh.1.2
    cases b <;> simp [s, h₀, h₁] <;> split_ifs <;> norm_num
  have hs : (hammingDist (x j) (y j) : ℝ) ≤ s * (weight y - weight x) := by
    simp only [weight, count_dist, ← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun k hk => step _ _ (prod_ne_zero_iff.mp h k hk)
  cases b
  · exact hs.trans (by simpa [s] using le_abs_self (weight y - weight x))
  · exact hs.trans (by simpa [s] using neg_le_abs (weight y - weight x))

private def bad (n m : ℕ) (t : ℝ) : Finset (Registers n m) :=
  {x | t * m < |weight x - (m : ℝ) / 2|}

private theorem near_shear (i : Fin (n + 1)) (t : ℝ) (b : Bool) (v : F) :
    Near (parallel m (shear i b v)) (2 * (t * m)) (2 * (bad n m t).card) := by
  apply Near.crop
  intro x hx y hy h j _
  simp only [bad, mem_filter, mem_univ, true_and, not_lt] at hx hy
  refine (shear_dist i b v x y h j).trans ?_
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

private theorem bad_count (n m : ℕ) (t : ℝ) :
    (bad n m t).card ≤
      #{x : Bits m | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} * 2 ^ (m * n) := by
  let S : Finset (Bits m) :=
    {x | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|}
  let e := (Fin.consEquiv (fun _ : Fin (n + 1) => Bits m)).symm
  have h : (bad n m t).image e ⊆ S ×ˢ univ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, mem_univ _⟩
  simpa [card_image_of_injective _ e.injective, Bits, S, pow_mul] using card_le_card h

theorem near_exchange (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (m : ℕ) (i : Fin (n + 1)),
      Near (exchange F (Bits m) i) (6 * (t * m)) (12 * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m)) := by
  obtain ⟨δ, hδ, h⟩ := tail_bound ht
  let c := min 1 δ
  refine ⟨c, lt_min zero_lt_one hδ, min_le_left _ _, fun m i => ?_⟩
  have he : ((bad n m t).card : ℝ) ≤ 2 * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m) := calc
    _ ≤ (#{x : Bits m | t * m < |(hammingDist (fun _ => false) x : ℝ) - (m : ℝ) / 2|} : ℝ) *
      (2 : ℝ) ^ (m * n) := by exact_mod_cast bad_count n m t
    _ ≤ 2 * (2 : ℝ) ^ ((1 - δ) * m) * (2 : ℝ) ^ (m * n) := mul_le_mul_of_nonneg_right (h m) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right (show c ≤ δ from min_le_right _ _) (Nat.cast_nonneg m)]
  rw [← parallel_exchange, exchange_shears, parallel_mul, parallel_mul, parallel_mul]
  have hf := near_shear (m := m) i t false (1 : F)
  have hg := near_shear (m := m) i t true (-1 : F)
  exact (hf.mul (hg.mul (hf.mul (near_signs i)))).mono (by linarith) (by linarith)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# One active register

Conjugate the single-register matrix by a swap, so that all dense
operations act on register zero. Only a fixed number of approximate
swaps is needed, independently of the size of the base matrix.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion
open Finset
open scoped Classical

variable {F : Type} [Field F] {n m : ℕ}

private def applyAt (B : Matrix (Bits m) (Bits m) F) (i : Fin (n + 1)) : Op F n m :=
  matPower (fun j => if j = i then B else 1)

private theorem conjugate (B : Matrix (Bits m) (Bits m) F) (i : Fin (n + 1)) :
    applyAt B i = exchange F (Bits m) i * applyAt B 0 * exchange F (Bits m) i := by
  ext x y
  have h (z : Registers n m) : y = swap i z ↔ z = swap i y := by
    constructor <;> rintro rfl <;> simp
  simp only [Matrix.mul_apply, exchange, h, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  simp only [sum_ite_eq', mem_univ, ite_true]
  unfold applyAt matPower
  rw [← Equiv.prod_comp (Equiv.swap 0 i)]
  refine prod_congr rfl fun j _ => ?_
  have hj : Equiv.swap 0 i j = i ↔ j = 0 := by
    rw [← (Equiv.swap 0 i).injective.eq_iff (a := j), Equiv.swap_apply_left]
  simp [swap, hj]

private theorem local_exact (B : Matrix (Bits m) (Bits m) F) :
    Near (applyAt B (0 : Fin (n + 1))) 0 0 := by
  apply Near.exact
  intro x y h j hj
  unfold applyAt matPower at h
  have hn := prod_ne_zero_iff.mp h j (mem_univ _)
  simpa [hj, Matrix.one_apply] using hn

private theorem parallel_near (B : Matrix (Bits m) (Bits m) F) {a b : ℝ}
    (h : ∀ i : Fin (n + 1), Near (exchange F (Bits m) i) a b) :
    Near (matPower (fun _ : Fin (n + 1) => B)) (2 * (n + 1) * a) (2 * (n + 1) * b) := by
  let T (s : Finset (Fin (n + 1))) := matPower (fun i => if i ∈ s then B else 1)
  have go (s : Finset (Fin (n + 1))) : Near (T s) (2 * s.card * a) (2 * s.card * b) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul]
      apply Near.exact
      intro x y h j _
      have hn := prod_ne_zero_iff.mp h j (mem_univ _)
      simpa [Matrix.one_apply] using hn
    | @insert i s hi ih =>
      have eq : T (insert i s) = applyAt B i * T s := by
        unfold T applyAt
        rw [← matPower_mul]
        congr 1
        funext j
        by_cases he : j = i <;> simp [he, hi]
      rw [eq, conjugate, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact ((((h i).mul (local_exact B)).mul (h i)).mul ih).mono (by linarith) (by linarith)
  simpa [T] using go univ

private theorem row_size (n m : ℕ) (x : Registers n m) (t : ℝ)
    (S : Finset (Registers n m))
    (h : ∀ y ∈ S, ∀ i ≠ 0, (hammingDist (x i) (y i) : ℝ) ≤ t * m)
    (hb : ∀ u : Bits m, (#{v | (hammingDist u v : ℝ) ≤ t * m} : ℝ) ≤
      (2 : ℝ) ^ ((1 / ((n : ℝ) + 1)) * m)) : S.card ≤ 2 ^ (2 * m) := by
  let B (i : Fin (n + 1)) : Finset (Bits m) :=
    if i = 0 then univ else univ.filter fun v => (hammingDist (x i) v : ℝ) ≤ t * m
  have hsub : S ⊆ Fintype.piFinset B := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i = 0
    · simp [B, hi]
    · simpa [B, hi] using h y hy i hi
  have hcard := card_le_card hsub
  rw [Fintype.card_piFinset, Fin.prod_univ_succ] at hcard
  have hz : (B 0).card = 2 ^ m := by simp [B, Bits]
  have htail : (∏ i : Fin n, ((B i.succ).card : ℝ)) ≤ (2 : ℝ) ^ m := calc
    _ ≤ ∏ _i : Fin n, (2 : ℝ) ^ ((1 / ((n : ℝ) + 1)) * m) := by
      refine Finset.prod_le_prod (by intros; positivity) fun i _ => ?_
      simpa [B] using hb (x i.succ)
    _ ≤ _ := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [show 1 / ((n : ℝ) + 1) * m * n = (m * n) / ((n : ℝ) + 1) by ring, div_le_iff₀ (by positivity)]
      nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have ht : ∏ i : Fin n, (B i.succ).card ≤ 2 ^ m := by exact_mod_cast htail
  rw [hz] at hcard
  rw [two_mul, pow_add]
  exact hcard.trans (Nat.mul_le_mul_left _ ht)

theorem sparse_power (n : ℕ) : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧
    ∀ m (B : Matrix (Bits m) (Bits m) F), ∃ D : Op F n m,
      Low (matPower (fun _ : Fin (n + 1) => B) - D) (C * (2 : ℝ) ^ (((n : ℝ) + 1 - c) * m)) ∧
      ∀ x, #{y | D x y ≠ 0} ≤ 2 ^ (2 * m) := by
  obtain ⟨t, ht, hb⟩ := ball_bound (by positivity : 0 < 1 / ((n : ℝ) + 1))
  let u := t / (12 * ((n : ℝ) + 1))
  obtain ⟨c, hc, hc', he⟩ := near_exchange (F := F) n (show 0 < u by positivity)
  refine ⟨c, 24 * ((n : ℝ) + 1), hc, hc', by positivity, fun m B => ?_⟩
  obtain ⟨D, hd, hD⟩ := parallel_near B (he m)
  refine ⟨D, hd.mono (by linarith), fun x => row_size n m x t _ ?_ (hb m)⟩
  intro y hy i hi
  refine (hD x y (mem_filter.mp hy).2 i hi).trans_eq ?_
  unfold u
  field_simp
  ring

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

/-!
# Label rates on a tree of disks

A star compares an arbitrary center value with some values at the
ends. No particular choice of a transcendental parameter is needed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Spectral

variable {E : Type*} [Field E]

abbrev Four (α : Type*) := Fin 4 → α

def diskAffine (a b : Four (K0 E)) (u : K0 E) : Four (K0 E) := fun i => a i + b i * u

def armEnd {n : ℕ} (c : Fin n → K0 E) (r : Option (Fin n) → ℚ) (u : K0 E) :
    Option (Fin n) → K0 E
  | none => t (-r none) * u
  | some j => c j + t (r (some j)) * u

structure MotionTree (F : Type) [Field F] (E : Type*) [Field E] where
  rate : Four (K0 E) → Four ℚ → ℝ
  realized (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) :
    ∃ D : ℝ, ∃ P ∈ Tensor.ordinary F (Fin 4) D, P 2 = rate x l ∧
      ∀ i j, P (Tensor.wire F i j 2) = (diskGap (x i) (x j) (l i) (l j) : ℝ)
  chord (x y z : Four (K0 E)) (l m k : Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hm : ∀ i, m i ≤ 1) (hk : ∀ i, k i ≤ 1)
    (θ : ℚ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (left : ∀ i, diskGap (x i) (z i) (l i) (k i) = θ * diskGap (x i) (y i) (l i) (m i))
    (right : ∀ i, diskGap (z i) (y i) (k i) (m i) = (1 - θ) * diskGap (x i) (y i) (l i) (m i)) :
    rate z k ≤ (1 - (θ : ℝ)) * rate x l + θ * rate y m
  star {n : ℕ} (a b : Four (K0 E)) (c : Fin n → K0 E)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : Four ℚ) (k : Option (Fin n) → Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hk : ∀ j i, k j i ≤ 1)
    (harmonic : ∀ i, ∑ j, (k j i - l i) / r j = 0) (v : K0 E) (hv : 0 ≤ val E v) :
    ∃ u : Option (Fin n) → K0 E, (∀ j, 0 ≤ val E (u j)) ∧
      0 ≤ ∑ j, (rate (diskAffine a b (armEnd c r (u j) j)) (k j) -
        rate (diskAffine a b v) l) / (r j : ℝ)

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! Bounds on the diagonal cost from paths of three wires. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0

open Spectral Finset

variable {F : Type} [Field F] {E : Type*} [Field E]

private theorem path_cost {D : ℝ} {P : Tensor F (Fin 4) → ℝ}
    (h : P ∈ Tensor.ordinary F (Fin 4) D) (a b c d : Fin 4)
    (ha : ({a, b, c, d} : Finset (Fin 4)) = univ) :
    P 2 ≤ P (Tensor.wire F a b 2) + P (Tensor.wire F b c 2) + P (Tensor.wire F c d 2) := by
  let W (a b : Fin 4) := Tensor.wire F a b 2
  have h₁ := Tensor.shared_join F (U := {a, b}) (V := {b, c, d}) (c := b) (by simp) (by simp) 2
  have h₂ := Tensor.shared_join F (U := {b, c}) (V := {c, d}) (c := c) (by simp) (by simp) 2
  rw [show ({a, b} : Finset (Fin 4)) ∪ {b, c, d} = univ by rw [← ha]; ext; simp; tauto, Tensor.shared_all] at h₁
  rw [show ({b, c} : Finset (Fin 4)) ∪ {c, d} = {b, c, d} by simp] at h₂
  have h₃ : (2 : Tensor F (Fin 4)) ≤ W a b * (W b c * W c d) :=
    h₁.trans (Tensor.mul_le_mul_left _ _ _ h₂)
  obtain ⟨s, hs, f, hf, rfl⟩ := h
  have hpos (i j : Fin 4) : 0 < f (W i j) := by
    rw [show f (W i j) = _ from Tensor.price_wire f hf _ _ (by decide : 0 < 2)]
    positivity
  have he := Real.log_le_log (show 0 < f 2 by rw [map_ofNat]; norm_num) (hf h₃)
  rw [f.map_mul, f.map_mul, Real.log_mul (hpos _ _).ne' (mul_ne_zero (hpos _ _).ne' (hpos _ _).ne'),
    Real.log_mul (hpos _ _).ne' (hpos _ _).ne'] at he
  have he' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) hs.1
  simpa only [Tensor.values, W, add_div, mul_add, add_assoc] using he'

namespace MotionTree
variable (H : MotionTree F E)

theorem path (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1)
    (a b c d : Fin 4) (ha : ({a, b, c, d} : Finset (Fin 4)) = univ) :
    H.rate x l ≤ (diskGap (x a) (x b) (l a) (l b) + diskGap (x b) (x c) (l b) (l c) +
      diskGap (x c) (x d) (l c) (l d) : ℚ) := by
  obtain ⟨D, P, hP, he, hw⟩ := H.realized x l hl
  simpa only [he, hw, Rat.cast_add] using path_cost hP a b c d ha

theorem nonneg (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) : 0 ≤ H.rate x l := by
  obtain ⟨D, P, ⟨d, hd, f, hf, rfl⟩, he, _⟩ := H.realized x l hl
  rw [← he]
  exact Tensor.values_nonneg hd.1 hf _

end MotionTree

theorem gap_bound {x y : K0 E} {a b r : ℚ} (ha : r ≤ a) (hb : r ≤ b)
    (hr : r ≤ 1) (h : (r : WithTop ℚ) ≤ val E (x - y)) : diskGap x y a b ≤ a + b - 2 * r := by
  have hm : r ≤ (val E (x - y)).untopD 1 := by
    generalize val E (x - y) = t at *
    cases t <;> simp_all
  unfold diskGap
  linarith only [le_min (le_min ha hb) hm]

theorem gap_of_le {x y : K0 E} {a b : ℚ} (ha : a ≤ b)
    (h : (a : WithTop ℚ) ≤ val E (x - y)) (ha' : a ≤ 1) : diskGap x y a b = b - a := by
  have hu := gap_bound le_rfl ha ha' h
  unfold diskGap at *
  linarith [min_le_left (min a b) ((val E (x - y)).untopD 1), min_le_left a b]

theorem gap_symm (x y : K0 E) (a b : ℚ) : diskGap x y a b = diskGap y x b a := by
  rw [diskGap, diskGap, add_comm, min_comm a b, AddValuation.map_sub_swap]

theorem gap_same (x : K0 E) {a b : ℚ} (hab : a ≤ b) (ha : a ≤ 1) :
    diskGap x x a b = b - a := gap_of_le hab (by simp) ha

theorem gap_branch {x y : K0 E} {a b r : ℚ} (ha : r ≤ a) (hb : r ≤ b)
    (h : val E (x - y) = ↑r) : diskGap x y a b = a + b - 2 * r := by
  rw [diskGap, h, WithTop.untopD_coe, min_eq_right (le_min ha hb)]

theorem MotionTree.same (H : MotionTree F E) (x y : Four (K0 E)) (l : Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hh : ∀ i, (l i : WithTop ℚ) ≤ val E (x i - y i)) :
    H.rate x l ≤ H.rate y l := by
  have h i : diskGap (x i) (y i) (l i) (l i) = 0 := by rw [gap_of_le le_rfl (hh i) (hl i), sub_self]
  have h' i : diskGap (x i) (x i) (l i) (l i) = 0 := by rw [gap_same _ le_rfl (hl i), sub_self]
  simpa using H.chord x y x l l l hl hl hl 1 zero_le_one le_rfl (by simp [h, h']) (by simp [h])

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion.K0
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Prices.Sync -/
/-! # Synchronizing one polynomial parameter at a single new site -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Prices
open Spectral

variable {F S : Type} [Field F] [Fintype S] [Nonempty S]

def evalFamily (X : S → Type) [∀ s, Fintype (X s)]
    (P : (∀ s, X s) → Polynomial F) (z : F) : Tensor F S :=
  Tensor.ofRaw (Raw.ofTable X (fun b => (P b).eval z))

/-- Every finite product is tested at a common parameter outside the given
finite exceptional set. A single ordinary extension must satisfy all the
bounds at once. -/
def SharedPrice (F : Type) [Field F] : Prop :=
  ∀ (S I : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (f : Tensor F S →+* ℝ), Monotone f →
    ∀ (B : Finset F) (X : I → S ⊕ Unit → Type) [∀ i s, Fintype (X i s)]
      (P : ∀ i, (∀ s, X i s) → Polynomial F) (p : I → ℝ),
      (∀ s ∉ B, ∀ w : List I, ∀ T, Tensor.pad Unit T ≤
        (w.map (fun i => evalFamily (X i) (P i) s)).prod → f T ≤ (w.map p).prod) →
      ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        (∀ i s, s ∉ B → g (evalFamily (X i) (P i) s) ≤ p i)

/-- A bound for all synchronized assisted costs also bounds the cost with
independently chosen parameters. -/
def Synchronization (F : Type) [Field F] : Prop :=
  ∀ (S I : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (f : Tensor F S →+* ℝ), Monotone f →
    ∀ (B : Finset F) (X : I → S ⊕ Unit → Type) [∀ i s, Fintype (X i s)]
      (P : ∀ i, (∀ s, X i s) → Polynomial F)
      (w : List (I × {z // z ∉ B})) (r : ℝ),
      (∀ s ∉ B, Tensor.assisted f (w.map (fun i => evalFamily (X i.1) (P i.1) s)).prod ≤ r) →
      Tensor.assisted f (w.map (fun i => evalFamily (X i.1) (P i.1) i.2)).prod ≤ r

theorem Synchronization.sharedPrice (hs : Synchronization F) : SharedPrice F := by
  intro S I _ _ _ f hf B X _ P p h
  let ev i z := evalFamily (X i) (P i) z
  have ht (z : F) (hz : z ∉ B) : ∀ w : List I,
      Tensor.assisted f (w.map (fun i => ev i z)).prod ≤ (w.map p).prod :=
    (Tensor.assisted_extension_iff f hf _ p).mp ((Tensor.extension_iff f hf _ p).mpr (h z hz))
  let J := I × {z // z ∉ B}
  let E (i : J) := ev i.1 i.2
  obtain ⟨g, hg, he, ha⟩ := (Tensor.assisted_extension_iff f hf E (fun i => p i.1)).mpr
    (fun w => hs S I f hf B X P w _ fun z hz => by
      simpa only [List.map_map, Function.comp_def] using ht z hz (w.map Prod.fst))
  exact ⟨g, hg, he, fun i z hz => ha (i, ⟨z, hz⟩)⟩

end OAI.LinearAlgebra.MatrixExponent.Prices

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Routing.Uniform.System -/
/-!
# Paying for outstanding requests

Stock is measured in raw bits, with the batch scale absorbed into the
smoothing parameter. The potential is the maximum linear valuation
minus a quadratic penalty under a separate price cap for each type.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

def price (μ a z : ℝ) : ℝ := min a (z / μ)

def value (μ a z : ℝ) : ℝ := z * price μ a z - μ * (price μ a z) ^ 2 / 2

section Scalar

variable {μ a y z : ℝ}

theorem price_nonneg (hμ : 0 < μ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    0 ≤ price μ a z := le_min ha (div_nonneg hz hμ.le)

theorem price_le : price μ a z ≤ a := min_le_left _ _

theorem mul_price_le (hμ : 0 < μ) : μ * price μ a z ≤ z := by
  rw [mul_comm]
  exact (le_div_iff₀ hμ).mp (min_le_right _ _)

/-- The first-order condition remains valid when the cap binds. -/
private theorem first_order (hμ : 0 < μ) {b : ℝ} (hb : b ≤ a) :
    (b - price μ a z) * (z - μ * price μ a z) ≤ 0 := by
  rcases le_total a (z / μ) with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by rw [price, min_eq_left h]; exact hb))
      (sub_nonneg.mpr (mul_price_le hμ))
  · rw [price, min_eq_right h, mul_div_cancel₀ _ hμ.ne', sub_self, mul_zero]

private theorem value_optimal (hμ : 0 < μ) {b : ℝ} (hb : b ≤ a) :
    z * b - μ * b ^ 2 / 2 ≤ value μ a z := by
  unfold value
  nlinarith only [first_order (z := z) hμ hb, mul_nonneg hμ.le (sq_nonneg (b - price μ a z))]

theorem value_nonneg (hμ : 0 < μ) (ha : 0 ≤ a) :
    0 ≤ value μ a z := by simpa using value_optimal (z := z) hμ ha

theorem value_zero (ha : 0 ≤ a) : value μ a 0 = 0 := by
  simp [value, price, ha]

theorem value_close (hμ : 0 < μ) : a * z ≤ value μ a z + μ * a ^ 2 / 2 := by
  linarith only [value_optimal (z := z) hμ (le_refl a)]

theorem value_increment (hμ : 0 < μ) :
    value μ a y ≤ value μ a z + price μ a z * (y - z) + (y - z) ^ 2 / (2 * μ) := by
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (mul_pos zero_lt_two hμ)).mpr
  have h := first_order (z := z) hμ (price_le (μ := μ) (a := a) (z := y))
  unfold value
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hμ.le h,
    sq_nonneg (μ * (price μ a y - price μ a z) - (y - z))]

theorem value_drain (hμ : 0 < μ) (hth : μ * a ≤ y) (hyz : y ≤ z) :
    value μ a y + (z - y) * a ≤ value μ a z := by
  have h (w : ℝ) (hw : μ * a ≤ w) : price μ a w = a :=
    min_eq_left ((le_div_iff₀ hμ).mpr (by rwa [mul_comm]))
  rw [value, value, h y hth, h z (hth.trans hyz)]
  linarith

end Scalar

variable {I : Type*} [Fintype I]

def potential (μ : ℝ) (a : I → ℝ) (z : I → ℕ) : ℝ :=
  ∑ i, value μ (a i) (z i)

variable {μ : ℝ} {a : I → ℝ} {y z : I → ℕ}

theorem potential_nonneg (hμ : 0 < μ) (ha : ∀ i, 0 ≤ a i) : 0 ≤ potential μ a z :=
  Finset.sum_nonneg (fun i _ => value_nonneg hμ (ha i))

theorem potential_zero (ha : ∀ i, 0 ≤ a i) : potential μ a 0 = 0 := by
  simp [potential, value_zero (ha _)]

theorem potential_close (hμ : 0 < μ) :
    ∑ i, a i * z i ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
  rw [potential, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => value_close hμ)

theorem potential_increment (hμ : 0 < μ) :
    potential μ a y ≤ potential μ a z + (∑ i, price μ (a i) (z i) * ((y i : ℝ) - z i)) +
      (∑ i, ((y i : ℝ) - z i) ^ 2) / (2 * μ) := by
  rw [potential, potential, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => value_increment hμ)

theorem potential_drain (hμ : 0 < μ) (hyz : ∀ i, y i ≤ z i)
    (hth : ∀ i, y i < z i → μ * a i ≤ y i) :
    potential μ a y + ∑ i, ((z i : ℝ) - y i) * a i ≤ potential μ a z := by
  rw [potential, potential, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases (hyz i).eq_or_lt with he | hl
  · simp [he]
  · exact value_drain hμ (hth i hl) (Nat.cast_le.mpr hl.le)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local tensor substitution rates

Strict comparisons can first be made with a separate rational rate at
each spectral point. A finite subcover and a common denominator replace
all these rates by integer powers with the same number of demands.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped NNReal

private theorem round_rate {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : 0 ≤ p) (h : a * p < b * q) :
    ∃ d n : ℕ, 0 < d ∧ (d : ℝ) * a < n * b ∧ (n : ℝ) * p < d * q := by
  have gap : 0 < q - a / b * p := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hb, mul_comm q]
    exact h
  obtain ⟨d, hd⟩ := exists_nat_gt (p / (q - a / b * p))
  have hd0 : 0 < d := Nat.cast_pos.mp ((div_nonneg hp gap.le).trans_lt hd)
  rw [div_lt_iff₀ gap] at hd
  let n := ⌊(d : ℝ) * (a / b)⌋₊ + 1
  refine ⟨d, n, hd0, ?_, ?_⟩
  · rw [← div_lt_iff₀ hb, mul_div_assoc]
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((d : ℝ) * (a / b))
  · have hn : (n : ℝ) ≤ (d : ℝ) * (a / b) + 1 := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (by positivity)) _
    calc
      _ ≤ ((d : ℝ) * (a / b) + 1) * p := mul_le_mul_of_nonneg_right hn hp
      _ < _ := by linarith

open Spectral

variable {K S I : Type} [Field K] [Fintype S]

private structure Offer (price : I → ℝ) (L : ℝ) where
  good : I
  demand : ℕ
  supply : ℕ
  positive : 0 < demand
  cheaper : (supply : ℝ) * price good < (demand : ℝ) * L

/-- The supplies can be raised to powers strictly cheaper than a common
power of the demand, yet at each spectral point some supply is worth more. -/
theorem finite_offers (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {L : ℝ}
    (hD : 1 ≤ D)
    (gap : ∀ v : Tensor K S →+* ℝ≥0, Monotone v →
      ∃ i, 1 < v (T i) ∧ Real.log (v D) * p i < Real.log (v (T i)) * L) :
    ∃ (J : Type) (_ : Fintype J) (b : ℕ) (t : J → I) (n : J → ℕ),
      0 < b ∧ (∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * L) ∧
      ∀ v : Tensor K S →+* ℝ≥0, Monotone v → ∃ j, v D ^ b < v (T (t j)) ^ n j := by
  classical
  let U (o : Offer p L) : Set (Tensor K S → ℝ≥0) :=
    {v | v (D ^ o.demand) < v (T o.good ^ o.supply)}
  have ho (o) : IsOpen (U o) := isOpen_lt (continuous_apply _) (continuous_apply _)
  have hu : Spectrum.points (Tensor K S) ⊆ ⋃ o, U o := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hg⟩ := gap v hv
    have hd' : (1 : ℝ) ≤ v D := by exact_mod_cast (show 1 ≤ v D by simpa using hv hD)
    have hi' : (1 : ℝ) < v (T i) := hi
    obtain ⟨d, n, hd, hdn, hc⟩ :=
      round_rate (Real.log_nonneg hd') (Real.log_pos hi') (hp i) hg
    refine Set.mem_iUnion.mpr ⟨⟨i, d, n, hd, hc⟩, ?_⟩
    change v (D ^ d) < v (T i ^ n)
    rw [map_pow, map_pow, ← NNReal.coe_lt_coe, NNReal.coe_pow, NNReal.coe_pow,
      ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hdn
  obtain ⟨s, hs⟩ := (Spectrum.compact_points Tensor.exists_bound).elim_finite_subcover U ho hu
  let b := ∏ o ∈ s, o.demand
  have hb : 0 < b := Finset.prod_pos fun o _ => o.positive
  have each (j : s) : ∃ m, b = j.val.demand * m :=
    Finset.dvd_prod_of_mem (fun o => o.demand) j.property
  choose m hm using each
  have hm0 (j : s) : 0 < m j := by rw [hm j] at hb; exact Nat.pos_of_mul_pos_left hb
  refine ⟨s, inferInstance, b, fun j => j.val.good, fun j => j.val.supply * m j,
    hb, fun j => ?_, fun v hv => ?_⟩
  · rw [hm j, Nat.cast_mul, Nat.cast_mul, mul_right_comm, mul_right_comm _ (m j : ℝ)]
    exact mul_lt_mul_of_pos_right j.val.cheaper (Nat.cast_pos.mpr (hm0 j))
  · obtain ⟨o, hos, hov⟩ := Set.mem_iUnion₂.mp (hs ⟨v, hv, rfl⟩)
    change v (D ^ o.demand) < v (T o.good ^ o.supply) at hov
    rw [map_pow, map_pow] at hov
    let j : s := ⟨o, hos⟩
    refine ⟨j, ?_⟩
    rw [hm j, pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hov zero_le (hm0 j).ne'

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# A failed price test gives a strict spectral margin

Rescale each positive demand value to the total proposed price. Unless a
supply then exceeds its cap, every demand must be at its cap, contradicting
the failed test. A positive-price link handles zero demand values.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped NNReal

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S]

/-- A spectral test with demand coordinates marked for equality. -/
def Consistent (T : I → Tensor K S) (p : I → ℝ) (s : Finset I) : Prop :=
  ∃ (d : ℝ) (v : Tensor K S →+* ℝ), 0 ≤ d ∧ Monotone v ∧
    (∀ i, Tensor.values d v (T i) ≤ p i) ∧ ∀ i ∈ s, Tensor.values d v (T i) = p i

private theorem prod_unit_le (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0) (s : Finset I) :
    1 ≤ ∏ i ∈ s, T i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (Tensor.one_le _ (hT i)).trans ?_
    have hh := Tensor.mul_le_mul_left _ _ (T i) ih
    rw [mul_one] at hh
    exact hh

theorem failed_offers (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset I) (hL : 0 < ∑ i ∈ s, p i)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (hfail : ¬ Consistent T p s) :
    ∃ (J : Type) (_ : Fintype J) (b : ℕ) (t : J → I) (n : J → ℕ),
      0 < b ∧ (∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * (∑ i ∈ s, p i)) ∧
      ∀ v : Tensor K S →+* ℝ≥0, Monotone v →
        ∃ j, v (∏ i ∈ s, T i) ^ b < v (T (t j)) ^ n j := by
  classical
  let D := ∏ i ∈ s, T i
  let L := ∑ i ∈ s, p i
  have hD := prod_unit_le T hT s
  apply finite_offers D T p hp hD
  intro v hv
  let f := NNReal.toRealHom.comp v
  have hf : Monotone f := hv
  change ∃ i, (1 : ℝ) < f (T i) ∧ Real.log (f D) * p i < Real.log (f (T i)) * L
  have hD0 : 0 ≤ Real.log (f D) := Real.log_nonneg (by simpa only [map_one] using hf hD)
  rcases hD0.eq_or_lt with he | hg
  · obtain ⟨i, hi⟩ := hpos f hf
    exact ⟨i, hi, by rw [← he, zero_mul]; exact mul_pos (Real.log_pos hi) hL⟩
  let d := (L / Real.log (f D)) * Real.log 2
  have hd : 0 < d := mul_pos (div_pos hL hg) (Real.log_pos (by norm_num))
  have value i : Tensor.values d f (T i) = Real.log (f (T i)) * L / Real.log (f D) := by
    unfold Tensor.values d
    field_simp
  have ht i : 1 ≤ f (T i) := Tensor.value_one_le hf (hT i)
  have total : ∑ i ∈ s, Tensor.values d f (T i) = ∑ i ∈ s, p i := by
    simp only [value, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← Real.log_prod (fun i _ => (zero_lt_one.trans_le (ht i)).ne'), ← map_prod]
    rw [← div_eq_mul_inv]
    exact mul_div_cancel_left₀ _ hg.ne'
  have bad : ¬ ∀ i, Tensor.values d f (T i) ≤ p i := by
    intro hall
    exact hfail ⟨d, f, hd.le, hf, hall,
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp total⟩
  push Not at bad
  obtain ⟨i, hi⟩ := bad
  rw [value, lt_div_iff₀ hg, mul_comm (p i)] at hi
  have hlog : 0 < Real.log (f (T i)) :=
    pos_of_mul_pos_left ((mul_nonneg hg.le (hp i)).trans_lt hi) hL.le
  exact ⟨i, (Real.log_pos_iff (zero_lt_one.trans_le (ht i)).le).mp hlog, hi⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Counting and pricing stock

Stocks are counts indexed by commodity. Collecting a list of orders by
commodity changes neither its tensor product nor the total price.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Stock

open Finset

variable {I J : Type} {S : Type*} [Fintype I] [Fintype J] [CommMonoid S]

def bundle (T : I → S) (z : I → ℕ) : S := ∏ i, T i ^ z i

def total (p : I → ℝ) (z : I → ℕ) : ℝ := ∑ i, (z i : ℝ) * p i

def collect [DecidableEq I] (g : J → I) (n : J → ℕ) (i : I) : ℕ :=
  ∑ j ∈ univ.filter (fun j => g j = i), n j

theorem bundle_add (T : I → S) (x y : I → ℕ) :
    bundle T (fun i => x i + y i) = bundle T x * bundle T y := by
  simp only [bundle, pow_add, prod_mul_distrib]

theorem total_add (p : I → ℝ) (x y : I → ℕ) :
    total p (fun i => x i + y i) = total p x + total p y := by
  simp only [total, Nat.cast_add, add_mul, sum_add_distrib]

theorem bundle_sum (T : I → S) (z : J → I → ℕ) (n : J → ℕ) :
    bundle T (fun i => ∑ j, z j i * n j) = ∏ j, bundle T (z j) ^ n j := by
  simp only [bundle, ← prod_pow_eq_pow_sum, pow_mul, ← prod_pow]
  exact prod_comm

theorem total_sum (p : I → ℝ) (z : J → I → ℕ) (n : J → ℕ) :
    total p (fun i => ∑ j, z j i * n j) = ∑ j, total p (z j) * n j := by
  simp only [total, Nat.cast_sum, Nat.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

variable [DecidableEq I]

theorem bundle_collect (T : I → S) (g : J → I) (n : J → ℕ) :
    bundle T (collect g n) = bundle (T ∘ g) n := by
  rw [bundle, bundle, ← prod_fiberwise univ g]
  apply prod_congr rfl
  intro i _
  rw [collect, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]

theorem total_collect (p : I → ℝ) (g : J → I) (n : J → ℕ) :
    total p (collect g n) = total (p ∘ g) n := by
  rw [total, total, ← sum_fiberwise univ g]
  apply sum_congr rfl
  intro i _
  rw [collect, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]

def copies (u : Finset I) (n : ℕ) (i : I) : ℕ := if i ∈ u then n else 0

theorem bundle_copies (T : I → S) (u : Finset I) (n : ℕ) :
    bundle T (copies u n) = (∏ i ∈ u, T i) ^ n := by
  simp [bundle, copies, apply_ite, prod_pow]

theorem total_copies (p : I → ℝ) (u : Finset I) (n : ℕ) :
    total p (copies u n) = n * ∑ i ∈ u, p i := by
  simp [total, copies, apply_ite, ite_mul, mul_sum]

end OAI.LinearAlgebra.MatrixExponent.Routing.Stock
end

section
/-!
# Products of a single finite digit alphabet

All tables in the closure assumptions have sizes bounded independently
of the height. In particular the same digit permutation and the same
product chart apply to every coordinate at every height.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Uniform

abbrev length (M h : ℕ) := Nat.log M (2 ^ h)
abbrev spare (M h : ℕ) := (2 ^ h - 1) / M ^ (length M h) + 1
abbrev Words (M h : ℕ) := (Fin (length M h) → Fin M) × Fin (spare M h)

structure ProductChart (M : ℕ) where
  c : Fin (M + 1)
  a : Fin (M + 1)
  b : Fin (M + 1)
  split : Fin M ≃ Fin c.val × (Fin a.val × Fin b.val)

variable {M : ℕ}

instance : Finite (ProductChart M) := by
  let f : ProductChart M → Σ c a b : Fin (M + 1), Fin M ≃ Fin c.val × (Fin a.val × Fin b.val) :=
    fun p => ⟨p.c, p.a, p.b, p.split⟩
  apply Finite.of_injective f
  rintro ⟨c, a, b, e⟩ ⟨c', a', b', e'⟩ h
  cases h
  rfl

def ProductChart.apply (p : ProductChart M) (h : ℕ) :
    Words M h ≃ (Fin (length M h) → Fin p.c.val) ×
      ((Fin (length M h) → Fin p.a.val) × ((Fin (length M h) → Fin p.b.val) × Fin (spare M h))) where
  toFun x := (fun i => (p.split (x.1 i)).1, fun i => (p.split (x.1 i)).2.1,
    fun i => (p.split (x.1 i)).2.2, x.2)
  invFun y := (fun i => p.split.symm (y.1 i, y.2.1 i, y.2.2.1 i), y.2.2.2)
  left_inv x := by simp
  right_inv y := by simp

def digitPerm (p : Equiv.Perm (Fin M)) (h : ℕ) : Equiv.Perm (Words M h) where
  toFun x := (fun i => p (x.1 i), x.2)
  invFun x := (fun i => p.symm (x.1 i), x.2)
  left_inv x := by simp
  right_inv x := by simp

structure System (M : ℕ) (G : Type) [Group G] where
  read : ∀ h, Equiv.Perm (Words M h) → G →* Equiv.Perm (Words M h)
  fixed : Equiv.Perm (Fin M) → G
  read_fixed : ∀ h σ p, read h σ (fixed p) = digitPerm p h
  factor : ∀ (p : ProductChart M) (g : G),
    (∀ h σ x, (p.apply h (read h σ g x)).1 = (p.apply h x).1) →
    ∃ u v w : G, g = u * v * w ∧
      (∀ h σ x, (p.apply h (read h σ u x)).1 = (p.apply h x).1 ∧
        (p.apply h (read h σ u x)).2.1 = (p.apply h x).2.1) ∧
      (∀ h σ x, (p.apply h (read h σ v x)).1 = (p.apply h x).1 ∧
        (p.apply h (read h σ v x)).2.2 = (p.apply h x).2.2) ∧
      (∀ h σ x, (p.apply h (read h σ w x)).1 = (p.apply h x).1 ∧
        (p.apply h (read h σ w x)).2.1 = (p.apply h x).2.1)

end OAI.LinearAlgebra.MatrixExponent.Routing.Uniform
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Spectrum.Extension -/
/-!
# Simultaneous extension of spectral points

Strict comparison transfers inequalities from the spectrum of the target.
A point outside its image can be separated by one such inequality: round
its finitely many coordinates, then clear denominators in the squared
distance and move negative terms to the other side.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

open scoped NNReal

theorem le_of_powers_le {x y : ℝ≥0} {C : ℕ}
    (h : ∀ r : ℕ, x ^ r ≤ (C : ℝ≥0) * y ^ r) : x ≤ y := by
  by_cases hy : y = 0
  · simpa [hy] using h 1
  by_contra! hxy
  have hy' : 0 < y := pos_iff_ne_zero.mpr hy
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (C : ℝ≥0) ((one_lt_div hy').mpr hxy)
  rw [div_pow, lt_div_iff₀ (pow_pos hy' _)] at hr
  exact hr.not_ge (h r)

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder T]

/-- A single ordered pair of semiring elements distinguishes a finite
strictly positive squared-distance gap. -/
private theorem separate_by_elements (f : S →+* ℝ≥0) (U : Finset S) {ε : ℝ} (he : 0 < ε) :
    ∃ x y : S, f y < f x ∧ ∀ g : S →+* ℝ≥0,
      ε ≤ ∑ a ∈ U, ((g a : ℝ) - f a) ^ 2 → g x < g y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((4 * (U.card : ℝ) + 2) / ε))
  have hn1 := (le_max_left _ _).trans_lt hn
  have hn2 := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)
  have hn3 : 4 * (U.card : ℝ) + 2 < (n : ℝ) ^ 2 * ε :=
    hn2.trans_le (mul_le_mul_of_nonneg_right (by nlinarith) he.le)
  let p (a : S) := ⌊(n : ℝ) * (f a : ℝ)⌋₊
  let E (g : S →+* ℝ≥0) := ∑ a ∈ U, ((n : ℝ) * (g a : ℝ) - p a) ^ 2
  have small : E f ≤ U.card := by
    calc
      E f ≤ ∑ _ ∈ U, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        have hl : (p a : ℝ) ≤ (n : ℝ) * f a := Nat.floor_le (by positivity)
        have hr : (n : ℝ) * f a < (p a : ℝ) + 1 := Nat.lt_floor_add_one _
        nlinarith
      _ = U.card := by simp
  let x := (U.card : S) + 1 + ∑ a ∈ U, 2 * (p a : S) * (n : S) * a
  let y := ∑ a ∈ U, (((n : S) * a) ^ 2 + (p a : S) ^ 2)
  have price (g : S →+* ℝ≥0) : (g y : ℝ) - g x = E g - (U.card + 1) := by
    simp only [x, y, E, map_add, map_sum, map_one, map_mul, map_natCast, map_pow, map_ofNat,
      NNReal.coe_add, NNReal.coe_sum, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    rw [sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨x, y, NNReal.coe_lt_coe.mp (by linarith [price f]), ?_⟩
  intro g hg
  have large : (n : ℝ) ^ 2 * ε ≤ 2 * E g + 2 * E f := by
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
    simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    nlinarith only [sq_nonneg ((n : ℝ) * ((g a : ℝ) + f a) - 2 * (p a : ℝ))]
  exact NNReal.coe_lt_coe.mp (by linarith [price g])

/-- It suffices that the given character respects comparisons made in the
target semiring. The extension agrees at every element simultaneously. -/
theorem extension
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T))
    (i : S →+* T) (f : S →+* ℝ≥0) (h : ∀ a b, i a ≤ i b → f a ≤ f b) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a := by
  by_contra hn
  obtain ⟨U, ε, he, hgap⟩ := separated hbound i f hn
  obtain ⟨x, y, hf, hg⟩ := separate_by_elements f U he
  have hy : i (y + 1) ≠ 0 := by
    intro e
    have := h (y + 1) 0 (by simp [e])
    simp at this
  have hl (g : T →+* ℝ≥0) (hm : Monotone g) : g (i (x + 1)) < g (i (y + 1)) := by
    have := hg (g.comp i) (hgap g hm)
    simpa only [map_add, map_one, add_lt_add_iff_right, RingHom.comp_apply] using this
  obtain ⟨C, hC⟩ := strictComparison hadd hmul hzero hunit hbound hy hl
  have hxy : f (x + 1) ≤ f (y + 1) := by
    apply le_of_powers_le (C := C)
    intro r
    simpa only [map_pow, map_mul, map_natCast] using
      h ((x + 1) ^ r) ((C : S) * (y + 1) ^ r) (by simpa only [map_pow, map_mul, map_natCast] using hC r)
  exact hf.not_ge (by simpa using hxy)

end OAI.LinearAlgebra.MatrixExponent.Spectrum

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Spectral.Placements -/
/-!
# Extending the coefficient field

A field homomorphism acts entrywise on both tensor factors and local
restriction matrices. It therefore induces a monotone semiring homomorphism.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

variable {K L S : Type} [Field K] [Field L] [Fintype S]

namespace Raw

def map (A : Raw K S) (f : K →+* L) : Raw L S :=
  ⟨A.leg, A.term, fun i s x => f (A.factor i s x)⟩

@[simp] theorem coeff_map (A : Raw K S) (f : K →+* L) (x : ∀ s, A.leg s) :
    (A.map f).coeff x = f (A.coeff x) := by
  change (∑ i : A.term, ∏ s, f (A.factor i s (x s))) = _
  simp only [coeff, map_sum, map_prod]

theorem Restricts.map {A B : Raw K S} (h : A.Restricts B) (f : K →+* L) :
    (A.map f).Restricts (B.map f) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun s x y => f (P s x y), fun x => ?_⟩
  change ∀ s, B.leg s at x
  change (B.map f).coeff x = ∑ i : A.term, ∏ s, ∑ y, f (P s (x s) y) * f (A.factor i s y)
  rw [coeff_map, hP]
  simp only [map_sum, map_prod, map_mul]

end Raw

namespace Tensor

def map (f : K →+* L) : Tensor K S →+* Tensor L S where
  toFun := Quotient.map (fun A => A.map f) fun _ _ h => ⟨h.1.map f, h.2.map f⟩
  map_zero' := by
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun i => Empty.elim i
  map_one' := by
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun _ _ _ => map_one f
  map_mul' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    exact fun _ _ _ => map_mul f _ _
  map_add' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    rintro (i | i) s (x | x)
    · rfl
    · exact map_zero f
    · exact map_zero f
    · rfl

@[simp] theorem map_ofRaw (f : K →+* L) (A : Raw K S) :
    map f (ofRaw A) = ofRaw (A.map f) := rfl

theorem map_mono (f : K →+* L) : Monotone (map (S := S) f) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => Raw.Restricts.map h f

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-!
# Descent of restriction along a finite field extension

One extra diagonal label records one basis index at every site. Its
dimension depends on the field and the sites, and stays fixed even as
the local dimensions grow under tensor powers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K L S : Type} [Field K] [Field L] [Algebra K L] [Fintype S]

private theorem project_prod [DecidableEq S] {d : ℕ} (b : Module.Basis (Fin d) K L)
    (π : L →ₗ[K] K) (v : S → L) :
    π (∏ s, v s) = ∑ j : S → Fin d, (∏ s, b.repr (v s) (j s)) * π (∏ s, b (j s)) := by
  have e : (∏ s, v s) = ∏ s, ∑ i, b.repr (v s) i • b i :=
    Finset.prod_congr rfl fun s _ => (b.sum_repr _).symm
  rw [e, Fintype.prod_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem repr_sum {d : ℕ} (b : Module.Basis (Fin d) K L) (j : Fin d)
    {X : Type} [Fintype X] (u : X → L) (v : X → K) :
    b.repr (∑ y, u y * algebraMap K L (v y)) j = ∑ y, b.repr (u y) j * v y := by
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

open Classical in
theorem descend [Nonempty S] [Module.Finite K L] {A B : Raw K S}
    (h : (A.map (algebraMap K L)).Restricts (B.map (algebraMap K L))) :
    (diag K S (S → Fin (Module.finrank K L)) * A).Restricts B := by
  classical
  obtain ⟨P, hP⟩ := h
  change (s : S) → B.leg s → A.leg s → L at P
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have hbase (c : K) : π (algebraMap K L c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul, mul_one]
  let b := Module.finBasis K L
  let J := S → Fin (Module.finrank K L)
  let w (j : J) (s : S) := if s = Classical.arbitrary S then π (∏ a, b (j a)) else 1
  let Q (s : S) (x : B.leg s) (z : J × A.leg s) :=
    b.repr (P s x z.2) (z.1 s) * w z.1 s
  have localSum (i : A.term) (j : J) (s : S) (x : B.leg s) :
      (∑ z : J × A.leg s, Q s x z * ((if z.1 = j then 1 else 0) * A.factor i s z.2)) =
      b.repr (∑ y, P s x y * algebraMap K L (A.factor i s y)) (j s) * w j s := by
    rw [repr_sum, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Q, J, mul_ite, ite_mul, mul_right_comm]
  refine ⟨Q, fun x => ?_⟩
  have hh : algebraMap K L (B.coeff x) =
      ∑ i : A.term, ∏ s, ∑ y : A.leg s, P s (x s) y * algebraMap K L (A.factor i s y) :=
    (B.coeff_map _ x).symm.trans (hP x)
  rw [← hbase (B.coeff x), hh, map_sum]
  change _ = ∑ t : J × A.term, ∏ s, ∑ z : J × A.leg s, Q s (x s) z *
    ((if z.1 = t.1 then 1 else 0) * A.factor t.2 s z.2)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_prod b π]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [localSum, Finset.prod_mul_distrib]
  simp [w]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

section
/-!
# Specializing a tensor restriction

The equations in the local matrix entries have coefficients in the base
field. A maximal ideal containing the kernel of evaluation preserves all
the equations simultaneously. Its residue field is a finite extension by
Zariski's lemma.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K L S : Type} [Field K] [Field L] [Algebra K L] [Fintype S]

theorem specialize {A B : Raw K S}
    (h : (A.map (algebraMap K L)).Restricts (B.map (algebraMap K L))) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E),
      (A.map (algebraMap K E)).Restricts (B.map (algebraMap K E)) := by
  classical
  obtain ⟨M, hM⟩ := h
  change (s : S) → B.leg s → A.leg s → L at M
  let R := MvPolynomial (Σ s, B.leg s × A.leg s) K
  let X (s : S) (x : B.leg s) (y : A.leg s) : R := MvPolynomial.X ⟨s, x, y⟩
  let f : R →ₐ[K] L := MvPolynomial.aeval (fun t => M t.1 t.2.1 t.2.2)
  obtain ⟨m, hm, hker⟩ := Ideal.exists_le_maximal (RingHom.ker f.toRingHom)
    (RingHom.ker_ne_top f.toRingHom)
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let g := Ideal.Quotient.mkₐ K m
  refine ⟨R ⧸ m, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing K _,
    fun s x y => g (X s x y), fun x => ?_⟩
  let t : R := ∑ i : B.term, ∏ s, algebraMap K R (B.factor i s (x s))
  let d : R := ∑ i : A.term, ∏ s, ∑ y : A.leg s, X s (x s) y * algebraMap K R (A.factor i s y)
  have hf : f t = f d := by
    simp only [t, d, map_sum, map_prod, map_mul, AlgHom.commutes]
    simp only [f, X, R, MvPolynomial.aeval_X]
    exact hM x
  have hg : g t = g d := Ideal.Quotient.eq.mpr (hker (by
    change f (t - d) = 0
    rw [map_sub, hf, sub_self]))
  simp only [t, d, map_sum, map_prod, map_mul, AlgHom.commutes] at hg
  exact hg

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-!
# Extension of spectral points under extension of scalars

One restriction specializes to a single finite extension. All powers
then descend with the same overhead, so every spectral point respects
the new comparison. Compact spectral extension yields agreement on
every tensor over the base field simultaneously.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open scoped NNReal

variable {K S : Type} [Field K] [Fintype S]

theorem powers_le {A B : Tensor K S} (h : A ≤ B) (r : ℕ) : A ^ r ≤ B ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ']
    exact (mul_le_mul_left A B _ h).trans (by
      rw [mul_comm]
      exact mul_le_mul_left _ _ B ih)

variable [Nonempty S] {L : Type} [Field L] [Algebra K L]

private theorem finite_descent [Module.Finite K L] (A B : Tensor K S)
    (h : map (algebraMap K L) A ≤ map (algebraMap K L) B) :
    A ≤ ((Module.finrank K L ^ Fintype.card S : ℕ) : Tensor K S) * B := by
  classical
  revert h
  refine Quotient.inductionOn₂ A B fun a b hab => ?_
  have hd : ofRaw a ≤ ofRaw (Raw.diag K S (S → Fin (Module.finrank K L)) * b) :=
    Raw.descend hab
  rw [ofRaw_mul, diag_eq_natCast, Fintype.card_fun, Fintype.card_fin] at hd
  exact hd

theorem descent_powers (A B : Tensor K S)
    (h : map (algebraMap K L) A ≤ map (algebraMap K L) B) :
    ∃ C : ℕ, ∀ r : ℕ, A ^ r ≤ (C : Tensor K S) * B ^ r := by
  revert h
  refine Quotient.inductionOn₂ A B fun a b hab => ?_
  obtain ⟨E, _, _, _, hE⟩ := Raw.specialize (L := L) (A := b) (B := a) hab
  have he : map (algebraMap K E) (ofRaw a) ≤ map (algebraMap K E) (ofRaw b) := hE
  refine ⟨Module.finrank K E ^ Fintype.card S, fun r => finite_descent (L := E) (ofRaw a ^ r) (ofRaw b ^ r) ?_⟩
  rw [map_pow, map_pow]
  exact powers_le he r

theorem extend_field (L : Type) [Field L] [Algebra K L]
    (f : Tensor K S →+* ℝ≥0) (hf : Monotone f) :
    ∃ g : Tensor L S →+* ℝ≥0, Monotone g ∧ ∀ A, g (map (algebraMap K L) A) = f A := by
  apply Spectrum.extension add_le_add_right mul_le_mul_left zero_le one_le exists_bound
  intro A B h
  obtain ⟨C, hc⟩ := descent_powers A B h
  apply Spectrum.le_of_powers_le (C := C)
  intro r
  rw [← map_pow, ← map_pow, ← map_natCast f, ← map_mul f]
  exact hf (hc r)

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Moving a single leg along a wire

The old and new sites both pin the wire label to the corresponding
leg coordinate. For each target assignment there is exactly one
source assignment satisfying these local conditions and the wire.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

private theorem shared_on {U : Finset S} (hU : U.Nonempty) {n : ℕ} (i : Fin n) :
    (shared K U n).coeff (fun s => port U s i) = 1 := by
  change (∑ j : Fin n, ∏ s, if port U s i = port U s j then (1 : K) else 0) = 1
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    obtain ⟨s, hs⟩ := hU
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [port, hs, hj.symm])

private theorem shared_support {U : Finset S} {n : ℕ} (x : S → Fin n)
    (h : (shared K U n).coeff x ≠ 0) : ∃ i, ∀ s, x s = port U s i := by
  change (∑ i : Fin n, ∏ s, if x s = port U s i then (1 : K) else 0) ≠ 0 at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, fun s => by
    by_contra he
    exact hi (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg he))⟩

theorem integral_move {O : Subring K} (A : Raw K T) (f g : T → S) (t : T) (h : ∀ u, u ≠ t → f u = g u) :
    Valued.Restricts O (A.group f * wire K (f t) (g t) (Fintype.card (A.leg t))) (A.group g) := by
  classical
  let e := Fintype.equivFin (A.leg t)
  let U : Finset S := {f t, g t}
  let W := shared K U (Fintype.card (A.leg t))
  let C := A.group f * W
  let ok (s : S) (x : (A.group g).leg s) (y : C.leg s) :=
    (∀ u (hf : f u = s) (hg : g u = s), y.1 ⟨u, hf⟩ = x ⟨u, hg⟩) ∧
    (∀ hf : f t = s, e (y.1 ⟨t, hf⟩) = y.2) ∧
    (∀ hg : g t = s, e (x ⟨t, hg⟩) = y.2)
  change Valued.Restricts O C (A.group g)
  refine (Valued.restricts_iff _ _).mpr ⟨fun s x y => if ok s x y then 1 else 0,
    fun s x y => by by_cases h : ok s x y <;> simp [h], fun x => ?_⟩
  let v (u : T) := x (g u) ⟨u, rfl⟩
  have hv u s (hg : g u = s) : x s ⟨u, hg⟩ = v u := by subst s; rfl
  let z := e (v t)
  let y₀ (s : S) : C.leg s := (fun u => v u, port U s z)
  have ho (s : S) : ok s (x s) (y₀ s) := by
    refine ⟨fun u hf hg => (hv u s hg).symm, ?_, ?_⟩
    · rintro rfl
      simp [y₀, port, U, z]
    · rintro rfl
      simp [y₀, port, U, z, v]
  rw [Fintype.sum_eq_single y₀]
  · simp only [ho, ↓reduceIte, Finset.prod_const_one, one_mul]
    change (A.group g).coeff x = (A.group f * W).coeff y₀
    rw [coeff_mul, coeff_group, coeff_group]
    change A.coeff v = A.coeff v * (shared K U _).coeff (fun s => port U s z)
    rw [shared_on (by simp [U]), mul_one]
  · intro y hy
    by_cases he : ∀ s, ok s (x s) (y s)
    swap
    · obtain ⟨s, hs⟩ := not_forall.mp he
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)) _
    by_cases hw : W.coeff (fun s => (y s).2) = 0
    · simp only [C, coeff_mul, hw, mul_zero]
    obtain ⟨i, hi⟩ := shared_support (fun s => (y s).2) hw
    have hin (s : S) (hs : s ∈ U) : (y s).2 = i := (hi s).trans (if_pos hs)
    have hiz : i = z := (hin (g t) (by simp [U])).symm.trans ((he (g t)).2.2 rfl).symm
    subst i
    exfalso
    apply hy
    funext s
    refine Prod.ext ?_ (hi s)
    funext u
    rcases u with ⟨u, hu⟩
    by_cases hut : u = t
    · subst u
      exact e.injective (((he s).2.1 hu).trans (hin s (by simp [U, hu])))
    · have hg : g u = s := (h u hut).symm.trans hu
      exact ((he s).1 u hu hg).trans (hv u s hg)

theorem move (A : Raw K T) (f g : T → S) (t : T) (h : ∀ u, u ≠ t → f u = g u) :
    (A.group f * wire K (f t) (g t) (Fintype.card (A.leg t))).Restricts (A.group g) :=
  (integral_move (O := ⊤) A f g t h).forget

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-!
# Transporting a tensor between placements
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S T : Type} [Field K] [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [Fintype S] [DecidableEq S] in
/-- Iterate a transport bound proved for one leg at a time. -/
theorem move_all {M : Type*} [CommMonoid M] [Preorder M]
    (V : (T → S) → M) (W : T → S → S → M)
    (hmul : ∀ a b c : M, a ≤ b → c * a ≤ c * b)
    (move : ∀ (f g : T → S) (t : T), (∀ u, u ≠ t → f u = g u) →
      V g ≤ V f * W t (f t) (g t)) (f g : T → S) :
    V g ≤ V f * ∏ t, W t (f t) (g t) := by
  let mix (U : Finset T) (t : T) := if t ∈ U then g t else f t
  have step (U : Finset T) : V (mix U) ≤ V f * ∏ t ∈ U, W t (f t) (g t) := by
    induction U using Finset.induction_on with
    | empty => simp [mix]
    | @insert t U ht ih =>
      have hm := move (mix U) (mix (insert t U)) t (by intro u hu; simp [mix, hu])
      have hfg : mix U t = f t := if_neg ht
      have hgg : mix (insert t U) t = g t := if_pos (Finset.mem_insert_self _ _)
      rw [hfg, hgg, mul_comm] at hm
      rw [Finset.prod_insert ht, mul_left_comm]
      exact hm.trans (hmul _ _ _ ih)
  simpa [mix] using step Finset.univ

theorem transport (A : Raw K T) (f g : T → S) :
    place g (ofRaw A) ≤ place f (ofRaw A) * ∏ t, wire K (f t) (g t) (Fintype.card (A.leg t)) :=
  move_all (fun f => place f (ofRaw A)) (fun t i j => wire K i j (Fintype.card (A.leg t)))
    mul_le_mul_left (Raw.move A) f g

variable [Nonempty T] (p : Tensor K S →+* ℝ) (hp : Monotone p)
include hp

theorem price_place_pos (f : T → S) {A : Tensor K T} (h : A ≠ 0) :
    0 < p (place f A) := by
  have e := hp (place_mono f (one_le A h))
  rw [place_one, map_one] at e
  exact zero_lt_one.trans_le e

omit [Nonempty T] [DecidableEq T] in
/-- Convert multiplicative wire bounds into an additive estimate on logs. -/
theorem log_transport (V : (T → S) → ℝ) (n : T → ℕ)
    (pos : ∀ f, 0 < V f) (dim : ∀ t, 0 < n t)
    (h : ∀ f g, V g ≤ V f * ∏ t, p (wire K (f t) (g t) (n t))) (f g : T → S) :
    |Real.log (V f) - Real.log (V g)| ≤ ∑ t, dist p (f t) (g t) * Real.log (n t) := by
  have bound (f g : T → S) :
      Real.log (V g) - Real.log (V f) ≤
        ∑ t, dist p (f t) (g t) * Real.log (n t) := by
    have hg := pos g
    have hf := pos f
    have hW (t : T) : 0 < p (wire K (f t) (g t) (n t)) := by
      rw [price_wire p hp _ _ (dim t)]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (dim t)) _
    have he := Real.log_le_log hg (h f g)
    rw [Real.log_mul hf.ne' (Finset.prod_pos fun t _ => hW t).ne',
      Real.log_prod (fun t _ => (hW t).ne')] at he
    apply sub_le_iff_le_add'.mpr
    refine he.trans_eq (congrArg _ (Finset.sum_congr rfl fun t _ => ?_))
    rw [price_wire p hp _ _ (dim t), Real.log_rpow (Nat.cast_pos.mpr (dim t))]
  refine abs_sub_le_iff.mpr ⟨?_, bound f g⟩
  simpa only [dist_comm p (g _) (f _)] using bound g f

theorem price_transport (A : Raw K T) (h : ofRaw A ≠ 0) (f g : T → S) :
    |Real.log (p (place f (ofRaw A))) - Real.log (p (place g (ofRaw A)))| ≤
      ∑ t, dist p (f t) (g t) * Real.log (Fintype.card (A.leg t)) := by
  have dim (t : T) : 0 < Fintype.card (A.leg t) := by
    obtain ⟨x, _⟩ := not_forall.mp (fun he => h ((ofRaw_eq_zero A).mpr he))
    exact Fintype.card_pos_iff.mpr ⟨x t⟩
  refine log_transport p hp (fun v => p (place v (ofRaw A))) _ (fun v => price_place_pos p hp v h)
    dim ?_ f g
  intro v w
  have H := hp (transport A v w)
  rwa [p.map_mul, map_prod] at H

theorem price_place_eq (f g : T → S) (h : ∀ t, dist p (f t) (g t) = 0) (A : Tensor K T) :
    p (place f A) = p (place g A) := by
  refine Quotient.inductionOn A fun a => ?_
  change p (place f (ofRaw a)) = p (place g (ofRaw a))
  by_cases hz : ofRaw a = 0
  · simp only [hz, place_zero]
  have he := price_transport p hp a hz f g
  simp only [h, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at he
  exact Real.log_injOn_pos (price_place_pos p hp f hz) (price_place_pos p hp g hz) he

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end


