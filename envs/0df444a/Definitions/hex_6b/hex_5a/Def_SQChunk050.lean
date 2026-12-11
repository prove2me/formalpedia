-- Prove2me | Definitions.hex_6b.hex_5a.Def_SQChunk050
-- name    : SQChunk050
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:34:14.317584+00:00
-- url     : https://prove2.me/theorems/6b5ae795-c435-595e-af57-11c75db3d530
-- title:
--   SQChunk050
-- statement:
--   SQChunk050 following staged handoff handoffs/squareexp/chunk_50.lean. Square-exponent chunk 50 continuing the OAI SpectralBooks MatrixExponent assembly; predecessor in sequence SQChunk049 now published (job 7146c6c4 PUBLISHED tid 1ea0e855-af64-5f97-a256-b695bc1c7549). Sandbox-validated under Lean v4.33.1 per handoff metadata (STAGED-READY, log logs-chunk46-98/chunk_050.log).
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_50.lean (gate run145).

import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_89.hex_6b.Def_SQChunk016
import Definitions.hex_58.hex_bb.Def_SQChunk018
import Definitions.hex_08.hex_7d.Def_SQChunk019
import Definitions.hex_24.hex_db.Def_SQChunk043
import Definitions.hex_dc.hex_08.Def_SQChunk044
import Definitions.hex_a7.hex_4c.Def_SQChunk048
import Definitions.hex_1e.hex_a0.Def_SQChunk049
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.AdjoinRoot

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing.Form -/

section
/-! # Splitting a binary form between its two affine charts -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Polynomial Finset

variable {R α : Type*} [CommRing R]

namespace BinaryForm

theorem x (R : Type*) [CommRing R] : BinaryForm 1 (X : R[X]) 1 := by
  refine ⟨natDegree_X_le, ?_⟩
  simp

theorem y (R : Type*) [CommRing R] : BinaryForm 1 (1 : R[X]) X := by
  simp [BinaryForm, reflect_one]

theorem sub {d : ℕ} {p q a b : R[X]} (h : BinaryForm d p q) (g : BinaryForm d a b) :
    BinaryForm d (p - a) (q - b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 g.1), by rw [reflect_sub, h.2, g.2]⟩

theorem neg {d : ℕ} {p q : R[X]} (h : BinaryForm d p q) : BinaryForm d (-p) (-q) := by
  simpa using (BinaryForm.zero d).sub h

theorem nat (R : Type*) [CommRing R] (m : ℕ) : BinaryForm 0 (m : R[X]) (m : R[X]) := by
  simpa using BinaryForm.const (m : R)

theorem sign (R : Type*) [CommRing R] (m : ℕ) : BinaryForm 0 ((-1 : R[X]) ^ m) ((-1 : R[X]) ^ m) := by
  simpa using BinaryForm.const ((-1 : R) ^ m)

/-- Evaluate at the common diagonal by taking complementary initial jets. -/
theorem split {d : ℕ} {p q : R[X]} (h : BinaryForm d p q) (m : ℕ) :
    p.eval 1 = (∑ i ∈ range m, p.coeff i) + ∑ i ∈ range (d + 1 - m), q.coeff i := by
  have hd := h.1
  rw [eval_eq_sum_range' (by omega : p.natDegree < m + (d + 1 - m))]
  simp only [one_pow, mul_one, sum_range_add]
  congr 1
  rw [← sum_range_reflect q.coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← h.2, coeff_reflect, revAt_le (by omega)]
  congr 1
  omega

end BinaryForm

theorem wick_form_standard (w : α → ℕ) (k l : α → α → R[X])
    (h : ∀ x y, BinaryForm (w x + w y) (k x y) (l x y)) (xs : List α) :
    BinaryForm (xs.map w).sum (wick k xs) (wick l xs) := by
  have aux (x : α) (ys : List α) (d : ℕ) (P Q : List α → R[X])
      (hp : ∀ zs : List α, zs.length + 1 = ys.length → BinaryForm (d + (zs.map w).sum) (P zs) (Q zs)) :
      BinaryForm (d + w x + (ys.map w).sum) (contract (k x) P ys) (contract (l x) Q ys) := by
    induction ys generalizing d P Q with
    | nil => exact BinaryForm.zero _
    | cons y ys ih =>
      rw [contract_cons, contract_cons, List.map_cons, List.sum_cons]
      apply BinaryForm.sub
      · rw [show d + w x + (w y + (ys.map w).sum) = w x + w y + (d + (ys.map w).sum) by omega]
        exact (h x y).mul (hp ys rfl)
      · rw [show d + w x + (w y + (ys.map w).sum) = d + w y + w x + (ys.map w).sum by omega]
        refine ih _ _ _ fun zs hz => ?_
        simpa only [List.map_cons, List.sum_cons, add_assoc] using hp (y :: zs) (by simp [hz])
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simpa using BinaryForm.const (1 : R)
    | cons x xs =>
      rw [wick_cons, wick_cons, List.map_cons, List.sum_cons, ← zero_add (w x)]
      refine aux x xs 0 _ _ fun ys hy => ?_
      rw [zero_add]
      exact ih ys.length (by simp only [List.length_cons] at hn; omega) ys rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# A polynomial four-site sphere

Place the four marks at zero, X², Y² and infinity. Remove the poles
at zero by scaling every incident generator by its doubled energy.
At X² = Y² share the pole between the two middle marks asymmetrically,
charging mode m by m+1 on one side and by m on the other. On blocks
of equal length these two corrections to total degree cancel.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

inductive Corner where
  | a | b | c | d
  deriving DecidableEq

abbrev Label := Corner × Mode 1

def tag (t : Corner) (xs : List (Mode 1)) : List Label := xs.map (t, ·)

def labels (a b c d : List (Mode 1)) : List Label :=
  tag .a a ++ tag .b b ++ tag .c c ++ tag .d d.reverse

variable {R : Type*} [CommRing R]

def wt (x : Mode 1) := 2 * x.2 + 1

def exponent (flip : Bool) (x : Mode 1) := if flip then x.2 else x.2 + 1

def gap (flip : Bool) (X Y : R) := if flip then X ^ 2 - Y ^ 2 else Y ^ 2 - X ^ 2

def near (R : Type*) [CommRing R] (x y : Mode 1) : R := (-1) ^ y.2 * (x.2 + y.2).choose y.2

def upper (flip : Bool) (X Y : R) : Label → Label → R
  | (.a, x), (.b, y) => Y ^ wt x * gap flip X Y ^ exponent flip y * near R x y
  | (.a, x), (.c, y) => X ^ wt x * gap flip X Y ^ exponent (!flip) y * near R x y
  | (.a, x), (.d, y) => if x = y then (X * Y) ^ wt x else 0
  | (.b, x), (.c, y) => X ^ wt x * Y ^ wt y * (if flip then -near R y x else near R x y)
  | (.b, x), (.d, y) => X ^ wt y * gap flip X Y ^ exponent flip x * y.2.choose x.2
  | (.c, x), (.d, y) => Y ^ wt y * gap flip X Y ^ exponent (!flip) x * y.2.choose x.2
  | _, _ => 0

def kernel (flip : Bool) (X Y : R) (x y : Label) := upper flip X Y x y - upper flip X Y y x

def form (flip : Bool) (X Y : R) (a b c d : List (Mode 1)) :=
  wick (kernel flip X Y) (labels a b c d)

theorem skew (flip : Bool) (X Y : R) (x y : Label) : kernel flip X Y y x = -kernel flip X Y x y :=
  (neg_sub _ _).symm

private def swap : Label → Label
  | (.b, x) => (.c, x)
  | (.c, x) => (.b, x)
  | x => x

private theorem swap_pair (X Y : R) (x y : Label) :
    kernel true Y X (swap x) (swap y) = kernel false X Y x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> simp [kernel, upper, swap, gap, mul_comm]

theorem swap_form (X Y : R) (a b c d : List (Mode 1)) :
    form false X Y a b c d = (-1 : R) ^ (b.length * c.length) * form true Y X a c b d := by
  have he : (labels a b c d).map swap = tag .a a ++ tag .c b ++ tag .b c ++ tag .d d.reverse := by
    simp [labels, tag, swap, Function.comp_def]
  have e := wick_swap_blocks (skew true Y X) (tag .a a) (tag .c b) (tag .b c) (tag .d d.reverse)
  rw [← he, wick_map] at e
  simpa only [swap_pair, form, labels, tag, List.length_map] using e

variable {S : Type*} [CommRing S] (f : R →+* S)

private theorem map_upper (flip : Bool) (X Y : R) (x y : Label) :
    f (upper flip X Y x y) = upper flip (f X) (f Y) x y := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  cases s <;> cases t <;> simp [upper, near, gap, apply_ite f]

theorem map_form (flip : Bool) (X Y : R) (a b c d : List (Mode 1)) :
    f (form flip X Y a b c d) = form flip (f X) (f Y) a b c d := by
  unfold form
  rw [wick_hom]
  simp only [kernel, map_sub, map_upper]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

section
/-! # Degree of the four-site crossing form -/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

open Polynomial

variable (R : Type*) [CommRing R]

private def degree : Label → ℕ
  | (.b, x) => 2 * (x.2 + 1)
  | (.c, x) => 2 * x.2
  | (_, x) => wt x

private theorem upper_form (u v : Label) :
    BinaryForm (degree u + degree v) (upper false (X : R[X]) 1 u v) (upper false 1 X u v) := by
  obtain ⟨s, x⟩ := u
  obtain ⟨t, y⟩ := v
  have hx := BinaryForm.x R
  have hy := BinaryForm.y R
  have hg := (hy.pow 2).sub (hx.pow 2)
  have hnear : BinaryForm 0 (near R[X] x y) (near R[X] x y) :=
    (BinaryForm.sign R y.2).mul (BinaryForm.nat R _)
  cases s <;> cases t
  case a.b =>
    simpa [degree, upper, gap, exponent] using ((hy.pow (wt x)).mul (hg.pow (y.2 + 1))).mul hnear
  case a.c =>
    simpa [degree, upper, gap, exponent] using ((hx.pow (wt x)).mul (hg.pow y.2)).mul hnear
  case a.d =>
    by_cases h : x = y
    · simpa [degree, upper, h, two_mul] using (hx.mul hy).pow (wt x)
    · simp only [upper, if_neg h]
      exact BinaryForm.zero _
  case b.c =>
    have h : degree (.b, x) + degree (.c, y) = wt x + wt y := by simp [degree, wt]; omega
    rw [h]
    simpa [upper] using ((hx.pow (wt x)).mul (hy.pow (wt y))).mul hnear
  case b.d =>
    simpa [degree, upper, gap, exponent, add_comm] using
      ((hx.pow (wt y)).mul (hg.pow (x.2 + 1))).mul (BinaryForm.nat R (y.2.choose x.2))
  case c.d =>
    simpa [degree, upper, gap, exponent, add_comm] using
      ((hy.pow (wt y)).mul (hg.pow x.2)).mul (BinaryForm.nat R (y.2.choose x.2))
  all_goals exact BinaryForm.zero _

private theorem tag_degree (s : Corner) (xs : List (Mode 1)) :
    ((tag s xs).map degree).sum + (if s = .c then xs.length else 0) =
      energy xs + (if s = .b then xs.length else 0) := by
  induction xs with
  | nil => simp [tag, energy]
  | cons x xs ih =>
    cases s <;> simp [tag, energy, degree, wt, Function.comp_def] at ih ⊢ <;> omega

theorem form_degree (a b c d : List (Mode 1)) (he : b.length = c.length) :
    BinaryForm (energy a + energy b + energy c + energy d)
      (form false (X : R[X]) 1 a b c d) (form false 1 X a b c d) := by
  have h : ((labels a b c d).map degree).sum = energy a + energy b + energy c + energy d := by
    have ha := tag_degree .a a
    have hb := tag_degree .b b
    have hc := tag_degree .c c
    have hd := tag_degree .d d.reverse
    simp only [labels, List.map_append, List.sum_append]
    have : energy d.reverse = energy d := by simp [energy]
    simp [this] at ha hb hc hd
    omega
  rw [← h]
  apply wick_form_standard
  intro x y
  exact (upper_form R x y).sub (add_comm (degree y) (degree x) ▸ upper_form R y x)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

section
/-!
# The diagonal specialization

At the collision the second corner can pair only with the third. Equal
lengths force those two corners to pair fully with each other, leaving
the ordinary Kronecker pairing of the two remaining wedges.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {R α β : Type*} [CommRing R]

private theorem isolate (k : α → α → R) (f : β → α) (h : ∀ i j, k (f i) (f j) = 0)
    (xs : List β) (ys zs : List α) (hl : xs.length = ys.length)
    (hz : ∀ i z, z ∈ zs → k (f i) z = 0) :
    wick k (xs.map f ++ ys ++ zs) = wick k (xs.map f ++ ys) * wick k zs := by
  have front (x : β) (u : List β) (v : List α) :
      wick k ((x :: u).map f ++ v) =
        (-1 : R) ^ u.length * contract (k (f x)) (fun l => wick k (u.map f ++ l)) v := by
    rw [List.map_cons, List.cons_append, wick_cons]
    exact contract_skip _ _ _ _ _ (fun _ _ _ _ => by rw [h, zero_mul])
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp hl.symm
    simp [this]
  | cons x xs ih =>
    rw [List.append_assoc, front, front, contract_append _ _ _ _ (hz x)]
    have eq : contract (k (f x)) (fun l => wick k (xs.map f ++ (l ++ zs))) ys =
        contract (k (f x)) (fun l => wick k zs * wick k (xs.map f ++ l)) ys := by
      apply contract_congr
      intro l he
      rw [← List.append_assoc, ih l (by simp only [List.length_cons] at hl; omega), mul_comm]
    rw [eq, contract_scale]
    ring

namespace Crossing

variable (R)

private def chart : Label → Mark 1
  | (.b, x) => (.origin, x)
  | (_, x) => (.middle, x)

private theorem middle (b c : List (Mode 1)) :
    wick (kernel false (1 : R) 1) (tag .b b ++ tag .c c) = fusion R b c [] := by
  have h : marks .origin b ++ marks .middle c = (tag .b b ++ tag .c c).map chart := by
    simp [marks, tag, chart, Function.comp_def]
  simp only [fusion, List.reverse_nil, show marks .infinity ([] : List (Mode 1)) = [] from rfl,
    List.append_nil, h, wick_map]
  apply wick_eq_on
  simp only [tag, List.forall_mem_append, List.forall_mem_map]
  constructor <;> intro x _ <;> constructor <;> intro y _
  all_goals simp [kernel, upper, chart, pairing, Subsingleton.elim x.1 y.1]
  all_goals rfl

private theorem outside (a d : Wedge 1) :
    wick (kernel false (1 : R) 1) (tag .a a.val ++ tag .d d.val.reverse) =
      if a.val = d.val then 1 else 0 := by
  apply wick_dual (skew false 1 1) <;> intros <;> simp [kernel, upper]

theorem diagonal (a b c d : Wedge 1) (he : b.val.length = c.val.length) :
    form false (1 : R) 1 a.val b.val c.val d.val =
      (if a.val = d.val then 1 else 0) * fusion R b.val c.val [] := by
  let A := tag .a a.val
  let B := tag .b b.val
  let C := tag .c c.val
  let D := tag .d d.val.reverse
  let k := kernel false (1 : R) 1
  have heven : Even (A.length * (B ++ C).length) := by
    simp only [B, C, List.length_append, tag, List.length_map, he]
    exact ⟨A.length * c.val.length, mul_add _ _ _⟩
  have swap := wick_swap_blocks (skew false (1 : R) 1) [] A (B ++ C) D
  have hi : wick k (B ++ C ++ (A ++ D)) = wick k (B ++ C) * wick k (A ++ D) := by
    apply isolate k (fun i => (.b, i)) (by simp [k, kernel, upper]) b.val C (A ++ D)
    · simpa [C, tag] using he
    · intro i
      simp only [A, D, tag, List.forall_mem_append, List.forall_mem_map]
      simp [k, kernel, upper, gap, exponent, pow_succ]
  calc
    _ = wick k (B ++ C ++ (A ++ D)) := by
      change wick k (A ++ B ++ C ++ D) = _
      simpa only [List.nil_append, heven.neg_one_pow, one_mul, List.append_assoc] using swap
    _ = _ := by rw [hi, middle, outside, mul_comm]

end Crossing
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

/-- A four-site pairing split at fixed levels. The middle two ordered
wedges have the same length. -/
def CrossingSlice (K : Type*) [Field K] : Prop :=
  ∀ a b c l M N : ℕ, 2 * a + b + c < M + N →
    ∃ (P Q : Wedge 1 → Wedge 1 → LevelLE 1 M → K)
      (S T : Wedge 1 → Wedge 1 → LevelLE 1 N → K),
      ∀ x y z w : Wedge 1, energy x.val = a → energy y.val = b → energy z.val = c →
        energy w.val = a → y.val.length = l → z.val.length = l →
        (if x.val = w.val then 1 else 0) * fusion K y.val z.val [] =
          (∑ i, P x y i * Q w z i) + (∑ i, S x z i * T w y i)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

/-- Finite-energy bounds on the two alternative factorizations. -/
def FiniteCrossing (K : Type*) [Field K] : Prop :=
  ∀ a b H M N : ℕ, width b 0 ≤ H → 2 * a + b + H < M + N →
    Crossing K (Fintype.card (Level 1 a)) (Fintype.card (Level 1 b))
      ((H + 1) ^ 2 * Fintype.card (LevelLE 1 M)) ((H + 1) ^ 2 * Fintype.card (LevelLE 1 N))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-!
# Crossing independent wires

At the second corner use the fusion preimage of each matrix unit with
vacuum output. Record the energy and length of the preimage on each cut.
The length filter makes unequal-length input pairs vanish.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Finset Classical

variable {K : Type*} [Field K]

private theorem crossing_of_fintype {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A B : X → Y → U → K) (C D : X → Y → V → K)
    (h : ∀ i i' j j', (if i = i' ∧ j = j' then 1 else 0) =
      (∑ z, A i j z * B i' j' z) + (∑ z, C i j' z * D i' j z)) :
    Crossing K (Fintype.card X) (Fintype.card Y) (Fintype.card U) (Fintype.card V) := by
  let x := (Fintype.equivFin X).symm
  let y := (Fintype.equivFin Y).symm
  let u := (Fintype.equivFin U).symm
  let v := (Fintype.equivFin V).symm
  refine ⟨fun i j k => A (x i) (y j) (u k), fun i j k => B (x i) (y j) (u k),
    fun i j k => C (x i) (y j) (v k), fun i j k => D (x i) (y j) (v k), ?_⟩
  intro i i' j j'
  have e := h (x i) (x i') (y j) (y j')
  rw [← u.sum_comp, ← v.sum_comp] at e
  simpa only [x.injective.eq_iff, y.injective.eq_iff] using e

private abbrev Tag (H : ℕ) := Fin (H + 1) × Fin (H + 1)
private abbrev Cut (H M : ℕ) := Tag H × LevelLE 1 M

private def key (H : ℕ) (t : Wedge 1) : Tag H :=
  (⟨min (energy t.val) H, by omega⟩, ⟨min t.val.length H, by omega⟩)

private theorem key_ok {H : ℕ} (t : Wedge 1) (ht : energy t.val ≤ H) :
    (key H t).1.val = energy t.val ∧ (key H t).2.val = t.val.length := by
  have hn := t.length_sq_le
  have hl : t.val.length ≤ H := by nlinarith
  simp [key, ht, hl]

private abbrev Slice (K : Type*) (H M : ℕ) := Tag H → Wedge 1 → Wedge 1 → LevelLE 1 M → K

private def weighted {H M : ℕ} (P : Slice K H M) (x : Wedge 1)
    (v : Wedge 1 →₀ K) (s : Cut H M) : K :=
  ∑ t ∈ v.support, if key H t = s.1 then v t * P s.1 x t s.2 else 0

private def plain {H M : ℕ} (Q : Slice K H M) (w z : Wedge 1) (s : Cut H M) : K :=
  if z.val.length = s.1.2.val then Q s.1 w z s.2 else 0

private theorem collect {H M : ℕ} (P Q : Slice K H M) (x w z : Wedge 1)
    (v : Wedge 1 →₀ K) :
    ∑ s, weighted P x v s * plain Q w z s =
      ∑ t ∈ v.support, if z.val.length = (key H t).2.val then
        v t * ∑ j, P (key H t) x t j * Q (key H t) w z j else 0 := by
  unfold weighted
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, plain]
  split_ifs <;> simp [mul_sum, mul_assoc]

theorem finite_of_slice (K : Type*) [Field K] (h : CrossingSlice K) : FiniteCrossing K := by
  intro a b H M N hH hMN
  let vac : Wedge 1 := ⟨[], by simp⟩
  choose v hv he using fun y : Level 1 b => fusion_width_length K y.val vac
  have bound (y : Level 1 b) (t : Wedge 1) (ht : t ∈ (v y).support) :
      energy t.val ≤ H ∧ t.val.length = y.val.val.length := by
    obtain ⟨hl, hl'⟩ := hv y t ht
    rw [y.property, show energy vac.val = 0 from rfl] at hl
    exact ⟨Nat.cast_le.mp (hl.trans hH), hl'⟩
  choose P Q S T hp using fun i : Tag H =>
    h a i.1.val b i.2.val M N (by have := i.1.isLt; omega)
  have size (L : ℕ) : Fintype.card (Cut H L) = (H + 1) ^ 2 * Fintype.card (LevelLE 1 L) := by
    simp [Cut, Tag, pow_two]
  rw [← size M, ← size N]
  apply crossing_of_fintype
    (fun x y => weighted P x.val (v y)) (fun w z => plain Q w.val z.val)
    (fun x z => plain S x.val z.val) (fun w y => weighted T w.val (v y))
  intro x w y z
  have eqy : y.val = z.val ↔ y = z := Subtype.ext_iff.symm
  have eqx : x.val.val = w.val.val ↔ x = w := Subtype.ext_iff.symm.trans Subtype.ext_iff.symm
  have ey : (∑ t ∈ (v y).support, v y t * fusion K t.val z.val.val []) =
      if y = z then 1 else 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, eqy] using
      he y z.val vac (z.property.trans y.property.symm) rfl
  simp_rw [mul_comm (plain S _ _ _)]
  rw [collect, collect, ← sum_add_distrib]
  by_cases hl : y.val.val.length = z.val.val.length
  · calc
      _ = (if x = w then 1 else 0) *
          (∑ t ∈ (v y).support, v y t * fusion K t.val z.val.val []) := by
        simp only [ey, ite_and, ite_mul, one_mul, zero_mul]
        split_ifs <;> rfl
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        obtain ⟨hb, hy⟩ := bound y t ht
        obtain ⟨h₁, h₂⟩ := key_ok t hb
        have hz := (h₂.trans (hy.trans hl)).symm
        have hi := hp (key H t) x.val t z.val w.val x.property h₁.symm z.property w.property h₂.symm hz
        simp only [eqx] at hi
        rw [if_pos hz, if_pos hz, mul_left_comm, hi, mul_add]
        simp only [mul_comm]
  · have hyz : y ≠ z := by rintro rfl; exact hl rfl
    rw [if_neg (fun h => hyz h.2)]
    symm
    apply sum_eq_zero
    intro t ht
    obtain ⟨hb, hy⟩ := bound y t ht
    have hz : z.val.val.length ≠ (key H t).2.val := by
      rw [(key_ok t hb).2, hy]
      exact Ne.symm hl
    rw [if_neg hz, if_neg hz, zero_add]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Shifted crossings from finite energies

Take the input levels just under two quadratic energy budgets. Shrinking
the output budgets slightly leaves room for the polynomial factors in the
finite crossing and for the loss in level selection.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Real Filter

private theorem level_exists {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (hc' : c < entropy) :
    ∀ᶠ x : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ (v * x) ^ 2 ∧ exp (v * (c * x)) ≤ Fintype.card (Level 1 e) := by
  have h := (tendsto_id.const_mul_atTop hv).eventually (entropy_attained (sub_pos.mpr hc'))
  filter_upwards [h, eventually_gt_atTop 0] with x hx hpos
  obtain ⟨e, he, hb⟩ := hx
  rw [sub_sub_cancel, id_eq, mul_left_comm] at hb
  have hcard : 0 < (Fintype.card (Level 1 e) : ℝ) := by
    have hlog := (show 0 < v * (c * x) by positivity).trans_le hb
    by_contra! h
    have : (Fintype.card (Level 1 e) : ℝ) = 0 := le_antisymm h (by positivity)
    simp [this] at hlog
  exact ⟨e, he, (le_log_iff_exp_le hcard).mp hb⟩

private theorem cut_cost {u v A : ℝ} (hu : 0 < u) (hv : 0 < v) (hA : entropy * v < A) :
    ∀ᶠ x : ℝ in atTop, ∀ H M : ℕ, (H : ℝ) ≤ (u * x) ^ 2 + u * x + 1 → (M : ℝ) ≤ (v * x) ^ 2 →
      (((H + 1) ^ 2 * Fintype.card (LevelLE 1 M) : ℕ) : ℝ) ≤ exp (A * x) := by
  let C := (u ^ 2 + u + 2) ^ 2 * (v ^ 2 + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop 6 (sub_pos.mpr hA)).const_mul_left C
  filter_upwards [eventually_ge_atTop 1, h.bound zero_lt_one] with x hx hl
  intro H M hH hM
  have hxx : x ≤ x ^ 2 := by nlinarith
  have h₁ : (H : ℝ) + 1 ≤ (u ^ 2 + u + 2) * x ^ 2 := by
    nlinarith only [hH, mul_le_mul_of_nonneg_left hxx hu.le, hxx, hx]
  have h₂ : (M : ℝ) + 1 ≤ (v ^ 2 + 1) * x ^ 2 := by nlinarith only [hM, hx, hxx]
  have h₃ : sqrt (M : ℝ) ≤ v * x := sqrt_le_iff.mpr ⟨by positivity, hM⟩
  have h₄ : C * x ^ 6 ≤ exp ((A - entropy * v) * x) := by
    simpa [norm_eq_abs, abs_of_nonneg hC, abs_of_nonneg (by linarith : 0 ≤ x)] using hl
  have := entropy_pos
  push_cast
  calc
    _ ≤ ((H : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) * exp (entropy * sqrt M)) := by
      gcongr; exact card_levelLE_exp M
    _ ≤ ((u ^ 2 + u + 2) * x ^ 2) ^ 2 * (((v ^ 2 + 1) * x ^ 2) * exp (entropy * (v * x))) := by gcongr
    _ = C * x ^ 6 * exp (entropy * (v * x)) := by unfold C; ring
    _ ≤ exp ((A - entropy * v) * x) * exp (entropy * (v * x)) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem levelLE_pos (e : ℕ) : 0 < Fintype.card (LevelLE 1 e) :=
  Fintype.card_pos_iff.mpr ⟨⟨⟨[], by simp⟩, by simp [energy]⟩⟩

theorem shifted_of_finite (K : Type*) [Field K] (h : FiniteCrossing K) : ShiftedCrossing K := by
  intro t u α β ht hu hα hβ gap N
  obtain ⟨w, hw, hw'⟩ := exists_between gap
  let s := sqrt (w / (α ^ 2 + β ^ 2))
  have hw₀ : 0 < w := (show 0 < 2 * (t ^ 2 + u ^ 2) by positivity).trans hw
  have hs : 0 < s := by unfold s; positivity
  have hs₂ : s ^ 2 * (α ^ 2 + β ^ 2) = w := by
    rw [show s ^ 2 = w / (α ^ 2 + β ^ 2) from sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  have hs' : s < 1 := by
    have : s ^ 2 < 1 := (mul_lt_mul_iff_left₀ (show 0 < α ^ 2 + β ^ 2 by positivity)).mp
      (by simpa [hs₂] using hw')
    nlinarith
  obtain ⟨c, hc, hc'⟩ := exists_between (mul_lt_of_lt_one_right entropy_pos hs')
  have hc₀ : 0 < c := (mul_pos entropy_pos hs).trans hc
  let Δ := w - 2 * (t ^ 2 + u ^ 2)
  have hΔ : 0 < Δ := sub_pos.mpr hw
  have hcut (v : ℝ) (hv : 0 < v) : entropy * (s * v) < v * c := by
    rw [← mul_assoc, mul_comm v]
    exact mul_lt_mul_of_pos_right hc hv
  obtain ⟨x, hx, hN, hd, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hM, hL⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (N / c)).and
      ((eventually_gt_atTop ((u + 3) / Δ)).and ((level_exists ht hc₀ hc').and
        ((level_exists hu hc₀ hc').and ((cut_cost hu (mul_pos hs hα) (hcut α hα)).and
          (cut_cost hu (mul_pos hs hβ) (hcut β hβ)))))))).exists
  let H := ⌈width b 0⌉₊
  let M := ⌊(s * α * x) ^ 2⌋₊
  let L := ⌊(s * β * x) ^ 2⌋₊
  have hH : (H : ℝ) ≤ (u * x) ^ 2 + u * x + 1 := by
    have he : width b 0 = b + sqrt (b : ℝ) := by simp [width]
    have hk : sqrt (b : ℝ) ≤ u * x := sqrt_le_iff.mpr ⟨by positivity, hb⟩
    unfold H
    rw [he]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (b : ℝ) + sqrt b by positivity), hk, hb]
  have hin : 2 * a + b + H < M + L := by
    have step := mul_lt_mul_of_pos_right ((div_lt_iff₀ hΔ).mp hd) (by linarith : 0 < x)
    have he : (s * α * x) ^ 2 + (s * β * x) ^ 2 = w * x ^ 2 := by rw [← hs₂]; ring
    have hm : (s * α * x) ^ 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl : (s * β * x) ^ 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold Δ at step
    have : 2 * (a : ℝ) + b + H < M + L := by linarith only [step, hx, he, hm, hl, ha, hb, hH]
    exact_mod_cast this
  have cross := h a b H M L (Nat.le_ceil _) hin
  refine ⟨c * x, _, _, _, _, ?_, Nat.mul_pos (by positivity) (levelLE_pos _),
    Nat.mul_pos (by positivity) (levelLE_pos _), ha', hb', ?_, ?_, cross⟩
  · rw [mul_comm]; exact (div_le_iff₀ hc₀).mp hN
  · rw [← mul_assoc]
    exact hM H M hH (Nat.floor_le (sq_nonneg _))
  · rw [← mul_assoc]
    exact hL H L hH (Nat.floor_le (sq_nonneg _))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-!
# The two local charts of the crossing

At zero, fuse the first two finite sites. Interchanging the middle
blocks gives the expansion at infinity. In either chart the cleared
pole contributes one common polynomial factor at fixed energies.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

variable (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]

private def point : Label → Cluster.Leg F 1
  | (.a, x) => .moving 0 (0, x)
  | (.b, x) => .moving 0 (1, x)
  | (.c, x) => .fused (1, x)
  | (.d, x) => .test 0 x

private def charge (f : Bool) : Label → ℕ
  | (.b, x) => exponent f x
  | (.c, x) => exponent (!f) x
  | _ => 0

private theorem coeff_eq (x y : Mode 1) (z : R) :
    coeff x y z = near R x y * z ^ (x.2 + y.2 + 1) := by
  simp only [coeff, near, if_pos (Subsingleton.elim x.1 y.1)]

private theorem translate_one (x y : Mode 1) : translate ((1 : F), x) y = y.2.choose x.2 := by
  simp [translate, Subsingleton.elim x.1 y.1]

private theorem near_swap (x y : Mode 1) :
    (-1 : R) ^ (x.2 + y.2 + 1) * near R x y = -near R y x := by
  simpa only [coeff_eq, one_pow, mul_one, one_mul, mul_comm] using coeff_skew y x (1 : R)

variable (u : R) (N : ℕ) (f : Bool)

private theorem gap_cancel (hu : u ^ N = 0) (x y : Mode 1) :
    gap f u 1 ^ exponent f x * gap f u 1 ^ exponent (!f) y *
      coeff x y (shifted u 1 1 N) = if f then -near R y x else near R x y := by
  have e : exponent f x + exponent (!f) y = x.2 + y.2 + 1 := by
    cases f <;> simp [exponent] <;> omega
  have h : (1 - u ^ 2) * shifted u 1 1 N = 1 := by
    simpa [mul_comm] using shifted_mul u 1 1 N hu
  rw [coeff_eq, ← pow_add, e, mul_comm (near R x y), ← mul_assoc, ← mul_pow]
  cases f with
  | false => simp [gap, h]
  | true =>
    have ht : gap true u 1 * shifted u 1 1 N = -1 := by
      simp only [gap, ↓reduceIte, one_pow, ← neg_sub (1 : R), neg_mul, h]
    simp only [ht, ↓reduceIte, near_swap]

private theorem local_pair (hu : u ^ N = 0) (x y : Label) :
    kernel f u 1 x y = gap f u 1 ^ charge f x * gap f u 1 ^ charge f y *
      Cluster.pair u N (point F x) (point F y) := by
  let P (i j : Corner) := ∀ x y : Mode 1, kernel f u 1 (i, x) (j, y) =
    gap f u 1 ^ charge f (i, x) * gap f u 1 ^ charge f (j, y) *
      Cluster.pair u N (point F (i, x)) (point F (j, y))
  have symm {i j} (h : P i j) : P j i := by
    intro x y
    rw [skew f u 1 (i, y), h, Cluster.pair_skew u N (point F (i, y)), mul_neg]
    ac_rfl
  have hh (i : Corner) : P i i := by
    intro x y
    cases i <;> simp [kernel, upper, Cluster.pair, point, fieldKernel, coeff]
  have ab : P .a .b := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, fieldKernel, coeff_eq, near]
  have ac : P .a .c := by
    intro x y
    have h : shifted u 1 0 N = 1 := by simpa using shifted_mul u 1 0 N hu
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.sep, Cluster.weight, wt, h, coeff_eq]
    ring
  have ad : P .a .d := by
    intro x y
    simp only [kernel, upper, sub_zero, charge, point, Cluster.pair, Cluster.movingDual,
      ↓reduceIte, pow_zero, one_mul, mul_one, translate_zero]
    by_cases h : x = y <;> simp [h, wt, Cluster.weight]
  have bc : P .b .c := by
    intro x y
    simp only [kernel, upper, sub_zero, charge, point, Cluster.pair, Cluster.sep, Cluster.weight,
      wt, sub_zero, inv_one, map_one, one_pow, mul_one]
    rw [← gap_cancel u N f hu]
    ring
  have bd : P .b .d := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.movingDual,
      Cluster.weight, wt, translate_one]
    ring
  have cd : P .c .d := by
    intro x y
    simp [kernel, upper, charge, point, Cluster.pair, Cluster.dualCoeff, translate_one]
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  suffices P i j from this x y
  cases i <;> cases j <;> first | exact hh _ | assumption | apply symm; assumption

private theorem charge_sum (a b c d : List (Mode 1)) (he : b.length = c.length) :
    ((labels a b c d).map (charge f)).sum = (energy b + energy c) / 2 := by
  have hi (b : List (Mode 1)) :
      2 * (b.map (exponent true)).sum + b.length = energy b ∧
      2 * (b.map (exponent false)).sum = energy b + b.length := by
    induction b with
    | nil => simp [energy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, exponent, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, energy] at *
      omega
  have hb := hi b
  have hc := hi c
  cases f <;> simp [labels, tag, charge, Function.comp_def]
  · change (b.map (exponent false)).sum + (c.map (exponent true)).sum = _
    omega
  · change (b.map (exponent true)).sum + (c.map (exponent false)).sum = _
    omega

private theorem prod_pow (q : R) (xs : List Label) :
    (xs.map (fun x => q ^ charge f x)).prod = q ^ (xs.map (charge f)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, ih, pow_add]

private theorem dualCoeff_eq (x : Site F 1) (y : Mode 1) :
    Cluster.dualCoeff x 0 y = algebraMap F R (translate x y) := by
  obtain ⟨c, i⟩ := x
  by_cases h : c = 0
  · subst c
    rw [translate_zero]
    simp [Cluster.dualCoeff, apply_ite (algebraMap F R)]
  · simp [Cluster.dualCoeff, h]

private theorem after_fusion (b c : List (Mode 1)) (d : Wedge 1) :
    wick (Cluster.pair u N)
      (b.map (fun i => .fused ((0 : F), i)) ++ c.map (fun i => .fused (1, i)) ++
        d.val.reverse.map (Cluster.Leg.test 0)) = algebraMap F R (fusion F b c d.val) := by
  let place : Site F 1 ⊕ Mode 1 → Cluster.Leg F 1 := Sum.elim .fused (.test 0)
  have hp (x y : Site F 1 ⊕ Mode 1) :
      Cluster.pair u N (place x) (place y) = algebraMap F R (blockPair x y) := by
    cases x <;> cases y <;> simp [place, Cluster.pair, dualCoeff_eq, blockPair]
  have h := wick_map (Cluster.pair u N) place
    ((offsets F b c).map Sum.inl ++ d.val.reverse.map Sum.inr)
  simp only [hp, ← wick_hom] at h
  rw [← blockCoeff_offsets]
  simpa [blockCoeff, offsets, Function.comp_def, place] using h

/-- In a nilpotent chart the four-site form factors through one mode
space. The shared pole factor depends only on the incident energies. -/
theorem local_chart (hu : u ^ N = 0) (a b c d : Wedge 1) (he : b.val.length = c.val.length) :
    form f u 1 a.val b.val c.val d.val =
      gap f u 1 ^ ((energy b.val + energy c.val) / 2) *
        ∑ z : LevelLE 1 N, u ^ energy z.val.val *
          algebraMap F R (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  unfold form
  rw [funext fun x => funext (local_pair F u N f hu x), wick_scale_rows,
    prod_pow, charge_sum f _ _ _ _ he, ← wick_map]
  congr 1
  let ys := c.val.map (fun i => Cluster.Leg.fused ((1 : F), i)) ++
    d.val.reverse.map (Cluster.Leg.test (0 : F))
  have ha : (labels a.val b.val c.val d.val).map (point F) =
      (offsets F a.val b.val).map (Cluster.Leg.moving 0) ++ ys := by
    simp [labels, tag, point, offsets, ys, Function.comp_def]
  rw [ha]
  have h := Cluster.block u N (0 : F) hu (offsets F a.val b.val) [] ys (by simp) (by
    simp only [ys, List.forall_mem_append, List.forall_mem_map, Cluster.belongs,
      not_false_eq_true, implies_true, and_self])
  simp only [List.nil_append, blockCoeff_offsets] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_mul, ← mul_assoc, ← after_fusion F u N z.val.val c.val d]
  simp only [ys, List.append_assoc]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

/-! # Factoring the low-degree coefficients in either chart -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing

open Polynomial
variable (F : Type*) [Field F]

def cutWeight (f : Bool) (m t e : ℕ) : F :=
  ∑ i ∈ Finset.range m, (gap f (X : F[X]) 1 ^ t * X ^ e).coeff i

private theorem truncated (f : Bool) (a b c d : Wedge 1) (he : b.val.length = c.val.length)
    (N : ℕ) : X ^ N ∣ form f (X : F[X]) 1 a.val b.val c.val d.val -
      gap f X 1 ^ ((energy b.val + energy c.val) / 2) *
        ∑ z : LevelLE 1 N, X ^ energy z.val.val *
          C (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  let q := AdjoinRoot.mk (X ^ N : F[X])
  have hu : q X ^ N = 0 := by rw [← map_pow, AdjoinRoot.mk_eq_zero]
  apply AdjoinRoot.mk_eq_mk.mp
  change q _ = q _
  have hg : q (gap f X 1) = gap f (q X) 1 := by cases f <;> simp [gap]
  have hc (z : F) : q (C z) = algebraMap F (AdjoinRoot (X ^ N : F[X])) z := rfl
  simp only [map_form, map_one, map_mul, map_sum, map_pow, hg, hc]
  simpa only [map_mul] using local_chart F (q X) N f hu a b c d he

theorem cut (f : Bool) (a b c d : Wedge 1) (he : b.val.length = c.val.length)
    (m N : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.range m, (form f (X : F[X]) 1 a.val b.val c.val d.val).coeff i) =
      ∑ z : LevelLE 1 N, cutWeight F f m ((energy b.val + energy c.val) / 2) (energy z.val.val) *
        (fusion F a.val b.val z.val.val * fusion F z.val.val c.val d.val) := by
  have h := X_pow_dvd_iff.mp (truncated F f a b c d he N)
  unfold cutWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  specialize h i ((Finset.mem_range.mp hi).trans_le hm)
  rw [coeff_sub, sub_eq_zero, Finset.mul_sum, finsetSum_coeff] at h
  simpa only [← mul_assoc, coeff_mul_C] using h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Crossing
end

/-!
# Shifted crossing by splitting a binary form

At equal coordinates the four-site polynomial is a product of two
pairings. The first coefficients factor across one cut. Read the
remaining coefficients backwards in the other chart for the other
cut. Fusion with vacuum output converts the middle pairing to a wire.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Polynomial

namespace Crossing

variable (F : Type*) [Field F]

private theorem eval_one (x y z w : List (Mode 1)) :
    (form false (X : F[X]) 1 x y z w).eval 1 = form false (1 : F) 1 x y z w := by
  simpa using map_form (evalRingHom (1 : F)) false X 1 x y z w

private theorem other (x y z w : Wedge 1) (he : y.val.length = z.val.length)
    (m N : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.range m, (form false 1 (X : F[X]) x.val y.val z.val w.val).coeff i) =
      (-1 : F) ^ (y.val.length * z.val.length) *
        ∑ b : LevelLE 1 N, cutWeight F true m ((energy z.val + energy y.val) / 2) (energy b.val.val) *
          (fusion F x.val z.val b.val.val * fusion F b.val.val y.val w.val) := by
  rw [← cut F true x z y w he.symm m N hm, swap_form, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (-1 : F[X]) ^ (y.val.length * z.val.length) =
    C ((-1 : F) ^ (y.val.length * z.val.length)) by simp, coeff_C_mul]

theorem slice : CrossingSlice F := by
  intro a b c l M N h
  let m := 2 * a + b + c + 1 - M
  refine ⟨fun x y i => cutWeight F false M ((b + c) / 2) (energy i.val.val) * fusion F x.val y.val i.val.val,
    fun w z i => fusion F i.val.val z.val w.val,
    fun x z i => (-1 : F) ^ (l * l) * cutWeight F true m ((c + b) / 2) (energy i.val.val) *
      fusion F x.val z.val i.val.val,
    fun w y i => fusion F i.val.val y.val w.val, ?_⟩
  intro x y z w hx hy hz hw hyl hzl
  have he := hyl.trans hzl.symm
  have eq := (form_degree F x.val y.val z.val w.val he).split M
  rw [eval_one, diagonal F x y z w he, hx, hy, hz, hw,
    show a + b + c + a + 1 - M = m by unfold m; omega,
    cut F false x y z w he M M le_rfl, other F x y z w he m N (by unfold m; omega)] at eq
  simpa only [hy, hz, hyl, hzl, Finset.mul_sum, mul_assoc] using eq

end Crossing

theorem shifted_crossing (K : Type*) [Field K] : ShiftedCrossing K :=
  shifted_of_finite K (finite_of_slice K (Crossing.slice K))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Transcript.Match.Runs -/

section
/-! # Matching by source and occurrence rank -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Finset
open scoped Classical

abbrev RowFmt (h k : ℕ) := Format.pair (.vec h .bit) (.pair (.vec h .bit)
  (.pair (.vec h (.addr k)) (.pair (.vec h (.addr k)) (.vec h (.addr k)))))

abbrev Rows (h k : ℕ) :=
  (B h → Bool) × (B h → Bool) × (B h → B k) × (B h → B k) × (B h → B k)

namespace Rows
variable {h k : ℕ} (x : Rows h k)

abbrev active := x.1
abbrev thick := x.2.1
abbrev src := x.2.2.1
abbrev item := x.2.2.2.1
abbrev dest := x.2.2.2.2

def isThin (i : B h) : Prop := x.active i = true ∧ x.thick i = false
def isThick (i : B h) : Prop := x.active i = true ∧ x.thick i = true

def key (i : B h) := (x.active i, x.thick i, x.src i)

/-- Only contiguity of the relevant runs matters, not the order of the runs. -/
structure sorted : Prop where
  source : ∀ i j k, i ≤ j → j ≤ k →
    x.isThin i → x.isThin k → x.src i = x.src k → x.isThin j ∧ x.src j = x.src i
  item : ∀ i j k, i ≤ j → j ≤ k →
    x.isThin i → x.isThin k → x.src i = x.src k → x.item i = x.item k → x.item j = x.item i
  bin : ∀ i j k, i ≤ j → j ≤ k →
    x.isThick i → x.isThick k → x.src i = x.src k → x.dest i = x.dest k → x.dest j = x.dest i

def friends (friend : B h → B h) : Prop :=
  ∀ i, x.isThin i →
    (∀ j, x.isThick j → x.src j = x.src i → Control.rank x.key j = Control.rank x.key i →
      friend i = j) ∧
    (friend i ≠ i → x.isThick (friend i) ∧ x.src (friend i) = x.src i ∧
      Control.rank x.key (friend i) = Control.rank x.key i)

def passes (friend : B h → B h) (i : B h) : Prop :=
  x.isThin i ∧ friend i ≠ i ∧
    ∀ j, x.isThin j → x.src j = x.src i → x.item j = x.item i →
      friend j ≠ j ∧ x.dest (friend j) = x.dest (friend i)

variable {friend : B h → B h}

theorem eligible_iff (hf : x.friends friend) {i : B h} (hi : x.isThin i) :
    friend i ≠ i ↔ Control.rank x.key i < Control.histogram x.key (true, true, x.src i) none := by
  rw [← Control.rank_range]
  constructor
  · intro he
    obtain ⟨ht, hs, hr⟩ := (hf i hi).2 he
    exact ⟨friend i, Prod.ext ht.1 (Prod.ext ht.2 hs), hr⟩
  · rintro ⟨j, he, hr⟩
    obtain ⟨ha, ht, hs⟩ := by simpa only [key, Prod.mk.injEq] using he
    rw [(hf i hi).1 j ⟨ha, ht⟩ hs hr]
    intro e
    rw [e, hi.2] at ht
    cases ht

theorem friend_injective (hf : x.friends friend) : Set.InjOn friend {i | x.passes friend i} := by
  intro i hi j hj he
  obtain ⟨_, si, ri⟩ := (hf i hi.1).2 hi.2.1
  obtain ⟨_, sj, rj⟩ := (hf j hj.1).2 hj.2.1
  rw [he] at si ri
  apply Control.rank_injective x.key
  exact Prod.ext (Prod.ext (hi.1.1.trans hj.1.1.symm)
    (Prod.ext (hi.1.2.trans hj.1.2.symm) (si.symm.trans sj))) (ri.symm.trans rj)

def small (b : ℕ) : Prop :=
  ∀ s t, (univ.filter fun i => x.isThin i ∧ x.src i = s ∧ x.item i = t).card ≤ b

/-- A fixed window suffices to check all occurrences of the thin item. -/
theorem item_span (hs : x.sorted) {b : ℕ} (hb : x.small b) {i j : B h}
    (hi : x.isThin i) (hj : x.isThin j) (he : x.src i = x.src j) (ht : x.item i = x.item j) :
    j.val < i.val + b := by
  by_cases hle : i ≤ j
  · have bound : (Icc i j).card ≤ b := by
      refine le_trans (card_le_card ?_) (hb (x.src i) (x.item i))
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hp
      obtain ⟨htp, hep⟩ := hs.source _ _ _ h₁ h₂ hi hj he
      exact mem_filter.mpr ⟨mem_univ _, htp, hep, hs.item _ _ _ h₁ h₂ hi hj he ht⟩
    rw [Fin.card_Icc] at bound
    omega
  · exact (Nat.lt_of_not_ge hle).trans_le (Nat.le_add_right _ _)

end Rows
end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # Counting eligible rows by source -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Finset Control
open scoped Classical

variable {h k : ℕ} (x : Rows h k) {friend : B h → B h}

/-- Within each source the eligible thin rows are in bijection with
the ranks attained by both thin and thick rows. -/
theorem eligible_count (hf : x.friends friend) (s : B k) :
    min (univ.filter (fun i => x.isThin i ∧ x.src i = s)).card
      (univ.filter (fun i => x.isThick i ∧ x.src i = s)).card =
      (univ.filter (fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s)).card := by
  let S := univ.filter fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s
  let n (t : Bool) := histogram x.key (true, t, s) none
  have hm (i : B h) : i ∈ S ↔ x.key i = (true, false, s) ∧ rank x.key i < n true := by
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, he⟩, hs⟩
      exact ⟨Prod.ext hi.1 (Prod.ext hi.2 hs), by simpa [n, hs] using (x.eligible_iff hf hi).mp he⟩
    · rintro ⟨hk, hr⟩
      obtain ⟨ha, ht, hs⟩ := by simpa only [key, Prod.mk.injEq] using hk
      exact ⟨⟨⟨ha, ht⟩, (x.eligible_iff hf ⟨ha, ht⟩).mpr (by simpa [hs, n] using hr)⟩, hs⟩
  have hi : Set.InjOn (rank x.key) ↑S := by
    intro i hi j hj e
    exact rank_injective x.key (Prod.ext (((hm i).mp hi).1.trans ((hm j).mp hj).1.symm) e)
  have he : S.image (rank x.key) = range (min (n false) (n true)) := by
    ext r
    simp only [mem_image, hm, mem_range, lt_min_iff]
    constructor
    · rintro ⟨i, ⟨hk, hb⟩, rfl⟩
      exact ⟨(rank_range _ _ _).mp ⟨i, hk, rfl⟩, hb⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨i, hk, rfl⟩ := (rank_range _ _ _).mpr ha
      exact ⟨i, ⟨hk, hb⟩, rfl⟩
  change _ = S.card
  rw [← card_image_of_injOn hi, he, card_range]
  simp only [n, histogram_none, key, Prod.mk.injEq, isThin, isThick, and_assoc]

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section
/-! # A local array encoding the outgoing units of a single source tag -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Packing

variable {E P : Type} {r h k : ℕ}

/-- Tags need only distinguish items and destinations within the colony.
Other source tags may use the same array. -/
structure Represents (x : Rows h k) (src dst : E → P) (ix : E → Cell r)
    (c : Color r) (p : P) (pos : E → B h) (tag : B k) : Prop where
  inj : ∀ e f, src e = p → src f = p → pos e = pos f → e = f
  active : ∀ e, src e = p → x.active (pos e) = true
  onto : ∀ i, x.active i = true → x.src i = tag → ∃ e, src e = p ∧ pos e = i
  source : ∀ e, src e = p → x.src (pos e) = tag
  thick : ∀ e, src e = p → (x.thick (pos e) = true ↔ Packing.thick c (ix e))
  dest : ∀ e f, src e = p → src f = p → (x.dest (pos e) = x.dest (pos f) ↔ dst e = dst f)
  item : ∀ e f, src e = p → src f = p → (x.item (pos e) = x.item (pos f) ↔ ix e = ix f)

namespace Represents
variable {x : Rows h k} {src dst : E → P} {ix : E → Cell r} {c : Color r}
  {p : P} {pos : E → B h} {tag : B k} (z : x.Represents src dst ix c p pos tag)

include z

theorem isThin (e : E) (he : src e = p) : x.isThin (pos e) ↔ ¬Packing.thick c (ix e) := by
  simp only [Rows.isThin, z.active e he, true_and, ← z.thick e he]
  cases x.thick (pos e) <;> decide

theorem isThick (e : E) (he : src e = p) : x.isThick (pos e) ↔ Packing.thick c (ix e) := by
  simp only [Rows.isThick, z.active e he, true_and, z.thick e he]

end Represents
end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

/-! # Whole-item matching by an ordered list of friends -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Finset
open scoped Classical

variable {h k : ℕ} (x : Rows h k) {friend : B h → B h}

/-- Within each thin source run, the eligible positions form a prefix,
and their friends occur in order in the thick source run. -/
private theorem earlier (hf : x.friends friend) {i j : B h} (hij : i ≤ j)
    (hi : x.isThin i) (hj : x.isThin j) (he : x.src i = x.src j) (hne : friend j ≠ j) :
    friend i ≠ i ∧ friend i ≤ friend j := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact ⟨hne, le_rfl⟩
  have hk : x.key i = x.key j := Prod.ext (hi.1.trans hj.1.symm) (Prod.ext (hi.2.trans hj.2.symm) he)
  have hr := Control.rank_mono x.key hk hlt
  have hni : friend i ≠ i := by
    rw [x.eligible_iff hf hi, he]
    exact hr.trans ((x.eligible_iff hf hj).mp hne)
  refine ⟨hni, le_of_not_gt ?_⟩
  intro hji
  obtain ⟨ti, si, ri⟩ := (hf i hi).2 hni
  obtain ⟨tj, sj, rj⟩ := (hf j hj).2 hne
  have hfkey : x.key (friend i) = x.key (friend j) :=
    Prod.ext (ti.1.trans tj.1.symm) (Prod.ext (ti.2.trans tj.2.symm) (si.trans (he.trans sj.symm)))
  exact (Control.rank_mono x.key hfkey.symm hji).not_ge (ri.trans_le (hr.le.trans_eq rj.symm))

private abbrev Thin (s : B k) := {i // x.isThin i ∧ x.src i = s}

variable {s : B k}

private def block (i : x.Thin s) := (x.src i.val, x.item i.val)

private def bucket (friend : B h → B h) (i : x.Thin s) :=
  if friend i.val ≠ i.val then some (x.src i.val, x.dest (friend i.val)) else none

private theorem bucket_some (i : x.Thin s) : (x.bucket friend i).isSome ↔ friend i.val ≠ i.val := by
  by_cases he : friend i.val = i.val <;> simp [bucket, he]

private theorem bucket_interval (hs : x.sorted) (hf : x.friends friend)
    (i j k : x.Thin s) (hij : i ≤ j) (hjk : j ≤ k)
    (he : x.bucket friend i = x.bucket friend k) (hi : (x.bucket friend i).isSome) :
    x.bucket friend j = x.bucket friend i := by
  have ni := (x.bucket_some i).mp hi
  have nk := (x.bucket_some k).mp (he ▸ hi)
  simp only [bucket, if_pos ni, if_pos nk, Option.some.injEq, Prod.mk.injEq] at he
  have sj := (hs.source _ _ _ hij hjk i.property.1 k.property.1 he.1).2
  obtain ⟨nj, fjk⟩ := x.earlier hf hjk j.property.1 k.property.1 (sj.trans he.1) nk
  have fij := (x.earlier hf hij i.property.1 j.property.1 sj.symm nj).2
  obtain ⟨ti, si, _⟩ := (hf _ i.property.1).2 ni
  obtain ⟨tk, sk, _⟩ := (hf _ k.property.1).2 nk
  have d := hs.bin _ _ _ fij fjk ti tk (si.trans (he.1.trans sk.symm)) he.2
  simp only [bucket, if_pos ni, if_pos nj, sj, d]

private theorem pass_of_plan (i : x.Thin s) (hp : (Packing.plan x.block (x.bucket friend) i).isSome) :
    x.passes friend i.val := by
  unfold Packing.plan at hp
  split_ifs at hp with hg
  · have hi := (x.bucket_some i).mp hp
    refine ⟨i.property.1, hi, ?_⟩
    intro j hj hs ht
    have e := hg ⟨j, hj, hs.trans i.property.2⟩ (Prod.ext hs ht)
    have hn := (x.bucket_some ⟨j, hj, hs.trans i.property.2⟩).mp (e.symm ▸ hp)
    simp only [bucket, if_pos hi, if_pos hn, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨hn, e.2⟩
  · cases hp

theorem matching_count (hs : x.sorted) (hf : x.friends friend) (s : B k) {b : ℕ}
    (hb : ∀ t, (univ.filter fun i => x.isThin i ∧ x.src i = s ∧ x.item i = t).card ≤ b) :
    min (univ.filter fun i => x.isThin i ∧ x.src i = s).card
      (univ.filter fun i => x.isThick i ∧ x.src i = s).card ≤
      (univ.filter fun i => x.passes friend i ∧ x.src i = s).card +
        b * ((univ.filter fun i => x.isThick i ∧ x.src i = s).image
          fun i => (x.src i, x.dest i)).card := by
  let bins := (univ.filter fun i => x.isThick i ∧ x.src i = s).image fun i => (x.src i, x.dest i)
  let eligible := univ.filter fun i : x.Thin s => (x.bucket friend i).isSome
  have block_interval (i j k : x.Thin s) (hij : i ≤ j) (hjk : j ≤ k)
      (he : x.block i = x.block k) : x.block j = x.block i :=
    Prod.ext (hs.source _ _ _ hij hjk i.property.1 k.property.1 (congrArg Prod.fst he)).2
      (hs.item _ _ _ hij hjk i.property.1 k.property.1 (congrArg Prod.fst he) (congrArg Prod.snd he))
  have pre (i j : x.Thin s) (hij : i ≤ j) (he : x.block i = x.block j)
      (hj : (x.bucket friend j).isSome) : (x.bucket friend i).isSome :=
    (x.bucket_some i).mpr (x.earlier hf hij i.property.1 j.property.1
      (congrArg Prod.fst he) ((x.bucket_some j).mp hj)).1
  have size (p : B k × B k) : (univ.filter fun i : x.Thin s => x.block i = p).card ≤ b := by
    apply le_trans _ (hb p.2)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro i hi
    have he := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, i.property.1, i.property.2, congrArg Prod.snd he⟩
  have H := Packing.straddles x.block (x.bucket friend) block_interval (x.bucket_interval hs hf)
    pre b size
  have elig : eligible.card = (univ.filter fun i => (x.isThin i ∧ friend i ≠ i) ∧ x.src i = s).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ⟨i.property.1, (x.bucket_some i).mp (mem_filter.mp hi).2⟩, i.property.2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro i hi
      obtain ⟨_, ⟨ht, hn⟩, hh⟩ := mem_filter.mp hi
      exact ⟨⟨i, ht, hh⟩, mem_filter.mpr ⟨mem_univ _, (x.bucket_some _).mpr hn⟩, rfl⟩
  have passed : (univ.filter fun i : x.Thin s => (Packing.plan x.block (x.bucket friend) i).isSome).card ≤
      (univ.filter fun i => x.passes friend i ∧ x.src i = s).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, x.pass_of_plan i (mem_filter.mp hi).2, i.property.2⟩
  have used : (eligible.image (x.bucket friend)).card ≤ bins.card := by
    apply le_trans _ (card_image_le (s := bins) (f := some))
    apply card_le_card
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have hn := (x.bucket_some i).mp (mem_filter.mp hi).2
    obtain ⟨ht, he, _⟩ := (hf _ i.property.1).2 hn
    rw [bucket, if_pos hn, ← he]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, ht, he.trans i.property.2⟩))
  rw [x.eligible_count hf s, ← elig]
  exact H.trans (Nat.add_le_add passed (Nat.mul_le_mul_left b used))

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section
/-! # Transferring the array matching bound to one source colony -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows.Represents
open Finset Packing
open scoped Classical

variable {E P : Type} [Fintype E] {r h k : ℕ} {src dst : E → P}
  {ix : E → Cell r} {c : Color r} {p : P} {pos : E → B h} {x : Rows h k}
  {tag : B k} (z : x.Represents src dst ix c p pos tag)

include z

private theorem count (q : B h → Prop) (t : E → Prop) [DecidablePred q] [DecidablePred t]
    (active : ∀ i, q i → x.active i = true ∧ x.src i = tag)
    (spec : ∀ e, src e = p → (q (pos e) ↔ t e)) :
    (univ.filter q).card = (univ.filter fun e => src e = p ∧ t e).card := by
  symm
  apply card_bij (fun e _ => pos e)
  · intro e he
    obtain ⟨_, hs, ht⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, (spec e hs).mpr ht⟩
  · exact fun e he f hf eq => z.inj _ _ (mem_filter.mp he).2.1 (mem_filter.mp hf).2.1 eq
  · intro i hi
    obtain ⟨e, he, rfl⟩ := z.onto _ (active _ (mem_filter.mp hi).2).1
      (active _ (mem_filter.mp hi).2).2
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, he, (spec e he).mp (mem_filter.mp hi).2⟩, rfl⟩

theorem small (b : ℕ)
    (hsize : ∀ t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b) :
    ∀ t, (univ.filter fun i => x.isThin i ∧ x.src i = tag ∧ x.item i = t).card ≤ b := by
  intro t
  let q := fun i => x.isThin i ∧ x.src i = tag ∧ x.item i = t
  change (univ.filter q).card ≤ b
  rw [z.count q (q ∘ pos) (fun _ hi => ⟨hi.1.1, hi.2.1⟩) (fun _ _ => Iff.rfl)]
  by_cases he : ∃ e, src e = p ∧ q (pos e)
  · obtain ⟨e, he, hq⟩ := he
    refine le_trans (card_le_card ?_) (hsize (ix e))
    intro f hf
    obtain ⟨_, hf, hq'⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _, hf, (z.item _ _ hf he).mp (hq'.2.2.trans hq.2.2.symm)⟩
  · simp only [not_exists] at he
    simp [he]

private theorem bins :
    ((univ.filter fun i => x.isThick i ∧ x.src i = tag).image fun i => (x.src i, x.dest i)).card ≤
      ((univ.filter fun e => src e = p).image dst).card := by
  let A := (univ.filter fun i => x.isThick i ∧ x.src i = tag).image fun i => (x.src i, x.dest i)
  let D := (univ.filter fun e => src e = p).image dst
  have repr (a : A) : ∃ e, src e = p ∧ (tag, x.dest (pos e)) = a.val := by
    obtain ⟨i, hi, heq⟩ := mem_image.mp a.property
    obtain ⟨e, he, rfl⟩ := z.onto _ (mem_filter.mp hi).2.1.1 (mem_filter.mp hi).2.2
    exact ⟨e, he, by simpa only [z.source e he] using heq⟩
  choose e he hval using repr
  let f (a : A) : D := ⟨dst (e a), mem_image_of_mem dst (mem_filter.mpr ⟨mem_univ _, he a⟩)⟩
  have hinj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    rw [← hval a, ← hval b, (z.dest _ _ (he a) (he b)).mpr (congrArg Subtype.val eq)]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem local_count {fr : B h → B h} (hs : x.sorted) (hf : x.friends fr) (b K : ℕ)
    (hsize : ∀ t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (hd : ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card ≤
      (univ.filter fun e => src e = p ∧ x.passes fr (pos e)).card + b * K := by
  have H := x.matching_count hs hf tag (z.small b hsize)
  have thin := z.count (fun i => x.isThin i ∧ x.src i = tag) (fun e => ¬Packing.thick c (ix e))
    (fun _ hi => ⟨hi.1.1, hi.2⟩) (fun e he => by simp only [z.source e he, and_true, z.isThin e he])
  have thick := z.count (fun i => x.isThick i ∧ x.src i = tag) (fun e => Packing.thick c (ix e))
    (fun _ hi => ⟨hi.1.1, hi.2⟩) (fun e he => by simp only [z.source e he, and_true, z.isThick e he])
  have passed := z.count (fun i => x.passes fr i ∧ x.src i = tag) (fun e => x.passes fr (pos e))
    (fun _ hi => ⟨hi.1.1.1, hi.2⟩) (fun e he => by simp [z.source e he])
  rw [thin, thick, passed] at H
  exact H.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (z.bins.trans hd)) _)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows.Represents
end

section
/-!
# Occurrence ranks by stable sorting and pointer doubling

In sorted order, each position points to its predecessor with the same
key, or to itself at a boundary. After doubling `h` times all pointers
give the start of their run.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
open Finset

variable {h k : ℕ}

def previous (i : B h) : B h := ⟨i.val - 1, by have := i.isLt; omega⟩

def back (f : B h → B k) (i : B h) := if f (previous i) = f i then previous i else i

def leader (f : B h → B k) : B h → B h := (fun g : B h → B h => g ∘ g)^[h] (back f)

theorem leader_eq (f : B h → B k) : leader f = (back f)^[2 ^ h] := by
  have go (n : ℕ) : (fun g : B h → B h => g ∘ g)^[n] (back f) = (back f)^[2 ^ n] := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_two, Function.iterate_add]
  exact go h

theorem leader_spec (f : B h → B k) (hf : Monotone f) (i : B h) :
    f (leader f i) = f i ∧ ∀ j, f j = f i → leader f i ≤ j := by
  let s := univ.filter fun j => f j = f i
  have hn : s.Nonempty := ⟨i, by simp [s]⟩
  let l := s.min' hn
  have he : f l = f i := (mem_filter.mp (min'_mem _ hn)).2
  have hl (j : B h) (hj : f j = f i) : l ≤ j := min'_le _ _ (by simpa [s])
  have range (j : B h) (lo : l ≤ j) (hi : j ≤ i) : f j = f i :=
    le_antisymm (hf hi) (he ▸ hf lo)
  have hb (j : B h) (lo : l ≤ j) (hi : j ≤ i) :
      (back f j).val = max l.val (j.val - 1) := by
    unfold back
    split_ifs with hj
    · have h := hl (previous j) (hj.trans (range j lo hi))
      exact (max_eq_right (show l.val ≤ j.val - 1 from h)).symm
    · have h : previous j < l := by
        by_contra! h
        exact hj ((range (previous j) h (le_trans (show previous j ≤ j from Nat.sub_le _ _) hi)).trans (range j lo hi).symm)
      have hl : l.val ≤ j.val := lo
      have ht : j.val - 1 < l.val := h
      omega
  have li := hl i rfl
  have go (n : ℕ) : ((back f)^[n] i).val = max l.val (i.val - n) := by
    induction n with
    | zero => simpa using (max_eq_right (show l.val ≤ i.val from li)).symm
    | succ n ih =>
      have h₁ : l.val ≤ ((back f)^[n] i).val := ih.symm ▸ le_max_left _ _
      have h₂ : ((back f)^[n] i).val ≤ i.val := ih.symm ▸ max_le li (Nat.sub_le _ _)
      rw [Function.iterate_succ_apply', hb _ h₁ h₂, ih]
      omega
  have eq : leader f i = l := by
    apply Fin.ext
    rw [leader_eq, go]
    have := i.isLt
    omega
  exact eq.symm ▸ ⟨he, hl⟩

theorem rank_sorted (f : B h → B k) (hf : Monotone f) (i : B h) :
    (i - leader f i).val = Control.rank f i := by
  obtain ⟨he, hl⟩ := leader_spec f hf i
  have hz : (univ.filter fun j => f j = f i ∧ j < i) = Ico (leader f i) i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Ico]
    exact ⟨fun h => ⟨hl j h.1, h.2⟩, fun h => ⟨le_antisymm (hf h.2.le) (he ▸ hf h.1), h.2⟩⟩
  rw [Control.rank, Control.histogram_some, hz, Fin.card_Ico]
  exact Fin.sub_val_of_le (hl _ rfl)

/-- Stably sort all keys. -/
abbrev order (f : B h → B k) := permutation f (fun _ => true)

theorem order_le (f : B h → B k) {i j : B h} (h : i ≤ j) :
    f (order f i) < f (order f j) ∨ (f (order f i) = f (order f j) ∧ order f i ≤ order f j) := by
  have e := Tuple.monotone_sort (fun i => toLex (false, toLex (f i, i))) h
  rcases Prod.Lex.toLex_le_toLex.mp e with he | ⟨_, he⟩
  · exact (lt_irrefl _ he).elim
  · exact Prod.Lex.toLex_le_toLex.mp he

theorem order_mono (f : B h → B k) : Monotone (f ∘ order f) :=
  fun _ _ h => (order_le f h).elim LT.lt.le (fun e => e.1.le)

theorem rank_order (f : B h → B k) (i : B h) :
    Control.rank (f ∘ order f) i = Control.rank f (order f i) := by
  simp only [Control.rank, Control.histogram_some]
  apply card_equiv (order f)
  intro j
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨e, h⟩
    have hle := ((order_le f h.le).resolve_left (not_lt.mpr e.ge)).2
    exact ⟨e, hle.lt_of_ne ((order f).injective.ne h.ne)⟩
  · rintro ⟨e, h⟩
    refine ⟨e, lt_of_not_ge fun hj => ?_⟩
    exact h.not_ge ((order_le f hj).resolve_left (not_lt.mpr e.le)).2

def groupRank (f : B h → B k) : B h → B h :=
  (fun i => i - leader (f ∘ order f) i) ∘ (order f).symm

theorem groupRank_val (f : B h → B k) (i : B h) : (groupRank f i).val = Control.rank f i := by
  simp only [groupRank, Function.comp_apply, rank_sorted _ (order_mono f), rank_order,
    Equiv.apply_symm_apply]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal -/

section
/-! # Sorting the two sides of a matching by source, then item or bin -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows

variable {h k : ℕ}

def gather (x : Rows h k) (f : B h → B h) : Rows h k :=
  (x.active ∘ f, x.thick ∘ f, x.src ∘ f, x.item ∘ f, x.dest ∘ f)

private abbrev row (h k : ℕ) :=
  Format.lex (.lex .bit (.lex .bit (.addr k))) (.lex (.addr k) (.addr h))

private def entry (x : Rows h k) (i : B h) : (row h k).obj :=
  toLex (toLex (x.active i, toLex (x.thick i, x.src i)),
    toLex (if x.thick i then x.dest i else x.item i, i))

def perm (x : Rows h k) : Equiv.Perm (B h) := Tuple.sort (entry x)

theorem gather_sorted (x : Rows h k) : (x.gather x.perm).sorted := by
  let z := x.gather x.perm
  let key i := toLex (z.active i, toLex (z.thick i, z.src i))
  let val i := if z.thick i then z.dest i else z.item i
  have order {i j} (hij : i ≤ j) : key i < key j ∨ (key i = key j ∧ val i ≤ val j) := by
    have e := Tuple.monotone_sort (entry x) hij
    rcases Prod.Lex.toLex_le_toLex.mp e with a | ⟨a, b⟩
    · exact .inl a
    · exact .inr ⟨a, (Prod.Lex.toLex_le_toLex.mp b).elim LT.lt.le (fun hb => hb.1.le)⟩
  have between {i j p} (ij : i ≤ j) (jp : j ≤ p)
      (ha : z.active i = z.active p) (hb : z.thick i = z.thick p) (hs : z.src i = z.src p) :
      z.active j = z.active i ∧ z.thick j = z.thick i ∧ z.src j = z.src i ∧
        val i ≤ val j ∧ val j ≤ val p := by
    have e : key i = key p := by unfold key; rw [ha, hb, hs]
    have h₁ := order ij
    have h₂ := order jp
    have he : key j = key i := by grind
    have h₃ : z.key j = z.key i := he
    exact ⟨congrArg Prod.fst h₃, congrArg (fun t => t.2.1) h₃,
      congrArg (fun t => t.2.2) h₃, by grind, by grind⟩
  change z.sorted
  constructor
  · intro i j p ij jp hi hp hs
    obtain ⟨ha, hb, he, _⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    exact ⟨⟨ha.trans hi.1, hb.trans hi.2⟩, he⟩
  · intro i j p ij jp hi hp hs ht
    obtain ⟨_, hb, _, lo, up⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    simp [val, hb, hi.2, hp.2, ←ht] at lo up
    exact le_antisymm up lo
  · intro i j p ij jp hi hp hs ht
    obtain ⟨_, hb, _, lo, up⟩ := between ij jp (hi.1.trans hp.1.symm) (hi.2.trans hp.2.symm) hs
    simp [val, hb, hi.2, hp.2, ←ht] at lo up
    exact le_antisymm up lo

private theorem prepared (F : Type) [Field F] (h k : ℕ) :
    Circuit F (RowFmt h k) (.vec h (row h k)) entry
      ((RowFmt h k).width + 134 * (Format.vec h (row h k)).width) := by
  classical
  let enc := (Format.vec h (row h k)).code ∘ entry ∘ (RowFmt h k).code.symm
  have t : Install.Depends enc 3 := by
    rintro ⟨i, (j | j | j) | (j | j)⟩
    · refine ⟨{.inl (i, j)}, by simp, fun x y e => ?_⟩
      exact e (.inl (i, j)) (by simp)
    · refine ⟨{.inr (.inl (i, j))}, by simp, fun x y e => ?_⟩
      exact e (.inr (.inl (i, j))) (by simp)
    · refine ⟨{.inr (.inr (.inl (i, j)))}, by simp, fun x y e => ?_⟩
      change (Format.addr k).code ((Format.addr k).code.symm _) _ =
        (Format.addr k).code ((Format.addr k).code.symm _) _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e (.inr (.inr (.inl (i, j)))) (by simp)
    · let flag : (RowFmt h k).pins := .inr (.inl (i, ()))
      let data (b : Bool) (l : (Format.addr k).pins) : (RowFmt h k).pins :=
        .inr (.inr (.inr (if b then .inr (i, l) else .inl (i, l))))
      have value (x : (RowFmt h k).pins → Bool) :
          enc x (i, .inr (.inl j)) = x (data (x flag) j) := by
        change (Format.addr k).code (if x flag then (Format.addr k).code.symm (x ∘ data true)
          else (Format.addr k).code.symm (x ∘ data false)) j = _
        cases x flag <;> simp
      refine ⟨{flag, data false j, data true j}, Finset.card_le_three, fun x y e => ?_⟩
      rw [value, value, e flag (by simp)]
      cases y flag <;> exact e _ (by simp)
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  exact t.bnet F

theorem cheap_perm (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k + 1) (RowFmt h k) (Perm h) (fun x => ⇑(perm x)) 5 := by
  have flag := Coloring.small (F := F) (A := .pair .bit .bit) (by simp) (fun x => decide (x.1 < x.2))
  have cmp := lex_lt (lex_lt flag (lex_lt flag (numeric_lt F k))) (lex_lt (numeric_lt F k) (numeric_lt F h))
  have out := Circuit.project (F := F) (A := .vec h (row h k)) (D := Perm h)
    (f := fun x i => (x i).2.2) (fun z => (z.1, .inr (.inr z.2))) (fun _ _ => rfl)
  have hs := cmp.sort h
  have net := ((prepared F h k).comp hs).comp out
  refine ⟨_, net, ?_⟩
  simp only [Format.width_pair, Format.width_lex, Format.width_addr, Format.width_vec]
  rw [Format.width_bit]
  ring_nf
  omega

theorem cheap_gather (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (h + k + 1) (.pair (RowFmt h k) (Perm h)) (RowFmt h k)
      (fun x => gather x.1 x.2) 20 := by
  let A := Format.pair (RowFmt h k) (Perm h)
  have hw : A.width ≤ 2 ^ h * (100 + (h + k + 1)) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_bit]
    ring_nf
    omega
  have x := Cheap.id F hw
  have bit := Cheap.lookup F h (h + k + 1) .bit (by omega) (by simp)
  have addr := Cheap.lookup F h (h + k + 1) (.addr k) (by omega) (by simp; omega)
  have a := (x.fst.fst.pair x.snd).comp bit
  have b := (x.fst.snd.fst.pair x.snd).comp bit
  have c := (x.fst.snd.snd.fst.pair x.snd).comp addr
  have d := (x.fst.snd.snd.snd.fst.pair x.snd).comp addr
  have e := (x.fst.snd.snd.snd.snd.pair x.snd).comp addr
  exact (a.pair (b.pair (c.pair (d.pair e)))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section
/-! # Circuits computing one rank per row with no factor for alphabet size -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type) [Field F] {h k t : ℕ}

abbrev Column (h k : ℕ) := Format.vec h (.addr k)

theorem column_width (h : ℕ) (hk : k ≤ t) : (Column h k).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  simp only [Column, Format.width_vec, Format.width_addr, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

theorem cheap_eq (hk : k ≤ t) :
    Cheap F 0 t (.pair (.addr k) (.addr k)) .bit (fun z => decide (z.1 = z.2)) 2 := by
  refine ⟨_, numeric_eq F k, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_back (hh : h ≤ t) (hk : k ≤ t) :
    Cheap F h t (Column h k) (Perm h) back 10 := by
  let A := Format.pair (.addr k) (.addr k)
  let D := Format.pair (.addr h) (.addr h)
  have ha : A.width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [A]; ring_nf; omega
  have hd : D.width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [D]; ring_nf; omega
  have pick (i : B h) : Cheap F 0 t A (.addr h)
      (fun z => if z.1 = z.2 then previous i else i) 6 := by
    have H := ((Cheap.const F ha hd (previous i, i)).pair (cheap_eq F hk)).comp ((cheap_select F h).widen hh)
    convert H.mono (d := 6) (by decide) using 1
    funext z
    simp
  have hw := column_width h hk
  have prev : Cheap F h t (Column h k) (Column h k) (fun f => f ∘ previous) 2 :=
    Cheap.project F hw hw (fun i => (previous i.1, i.2)) (fun _ _ => rfl)
  exact (((prev.pair (Cheap.id F hw)).zip.comp (Cheap.map _ pick)).mono (by decide))

theorem cheap_leader (hh : h ≤ t) (hk : k ≤ t) :
    Cheap F h t (Column h k) (Perm h) leader 15 := by
  have a := Cheap.id F (column_width h hh)
  have square := (a.pair a).comp (Cheap.lookup F h t (.addr h) hh (by simpa))
  exact ((cheap_back F hh hk).comp (square.iterate hh)).mono (by decide)

private theorem cheap_offset (hh : h ≤ t) :
    Cheap F h t (Perm h) (Perm h) (fun a i => i - a i) 15 := by
  have width := column_width h hh
  have base := Cheap.id F width
  have get := Cheap.lookup F h t (.addr h) hh (by simpa)
  have neg := ((Cheap.const F width width (fun i => -i)).pair base).comp get
  have inp := ((Cheap.const F width width id).pair neg).zip
  have add : Cheap F 0 t (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 4 := by
    refine ⟨_, numeric_add F h, ?_⟩
    simp only [Format.width_pair, Format.width_addr]
    ring_nf
    omega
  convert (inp.comp (Cheap.map (fun _ => _) (fun _ => add))).mono (d := 15) (by decide) using 1
  funext a i
  exact sub_eq_add_neg _ _

theorem cheap_order (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) (fun f => ⇑(order f)) 41 := by
  have ha := column_width h (Nat.le_add_left k h)
  have hb : (Format.vec h .bit).width ≤ 2 ^ h * (100 + (h + k)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have H := ((Cheap.id F ha).pair (Cheap.const F ha hb (fun _ => true))).comp (cheap_permutation F h k)
  exact H.mono (by decide)

theorem cheap_sorted_leader (h k : ℕ) : Cheap F h (h + k) (Column h k) (Perm h)
    (fun f => leader (f ∘ order f)) 44 := by
  have hh := Nat.le_add_right h k
  have hk := Nat.le_add_left k h
  have sorted := ((Cheap.id F (column_width h hk)).pair (cheap_order F h k)).comp
    (Cheap.lookup F h (h + k) (.addr k) hh (by simp))
  exact (sorted.comp (cheap_leader F hh hk)).mono (by decide)

theorem cheap_inverse_order (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) (fun f => ⇑(order f).symm) 101 := by
  obtain ⟨g, hg, he⟩ := cheap_inverse F h
  have H := (cheap_order F h k).comp (hg.widen (Nat.le_add_right h k))
  have eq : g ∘ (fun f : B h → B k => ⇑(order f)) = fun f => ⇑(order f).symm := funext fun f => he _
  rwa [eq] at H

theorem cheap_groupRank (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupRank 103 := by
  have hh := Nat.le_add_right h k
  have a := (cheap_sorted_leader F h k).comp (cheap_offset F hh)
  have H := (a.pair (cheap_inverse_order F h k)).comp (Cheap.lookup F h (h + k) (.addr h) hh (by simp))
  exact H.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-! # First, last and other occurrences of a key -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring
variable {h k : ℕ} (f : B h → B k)

def groupFirst := order f ∘ leader (f ∘ order f) ∘ (order f).symm

def groupLast := Fin.rev ∘ groupFirst (f ∘ Fin.rev) ∘ Fin.rev

def other (i : B h) := if groupFirst f i = i then groupLast f i else groupFirst f i

theorem first_spec (i : B h) :
    f (groupFirst f i) = f i ∧ ∀ j, f j = f i → groupFirst f i ≤ j := by
  let e := order f
  obtain ⟨he, hl⟩ := leader_spec (f ∘ e) (order_mono f) (e.symm i)
  have ht : f (groupFirst f i) = f i := he.trans (congrArg f (e.apply_symm_apply i))
  refine ⟨ht, fun j hj => ?_⟩
  have hle := hl (e.symm j) (by simpa using hj)
  have h := order_le f hle
  change f (groupFirst f i) < f (e (e.symm j)) ∨
    f (groupFirst f i) = f (e (e.symm j)) ∧ groupFirst f i ≤ e (e.symm j) at h
  rw [Equiv.apply_symm_apply, ht, hj] at h
  exact (h.resolve_left (lt_irrefl _)).2

theorem last_spec (i : B h) :
    f (groupLast f i) = f i ∧ ∀ j, f j = f i → j ≤ groupLast f i := by
  obtain ⟨he, hl⟩ := first_spec (f ∘ Fin.rev) i.rev
  refine ⟨by simpa [groupLast] using he, fun j hj => ?_⟩
  simpa [groupLast] using Fin.rev_le_rev.mpr (hl j.rev (by simpa using hj))

theorem other_spec (i : B h) :
    f (other f i) = f i ∧ ∀ j, f j = f i → j ≠ i → other f i ≠ i := by
  obtain ⟨he, hl⟩ := first_spec f i
  obtain ⟨he', hr⟩ := last_spec f i
  unfold other
  split_ifs with h
  · exact ⟨he', fun j hj hn h' => hn (le_antisymm ((hr j hj).trans_eq h')
      (h.symm.trans_le (hl j hj)))⟩
  · exact ⟨he, fun _ _ _ => h⟩

def lastRank := groupRank f ∘ groupLast f

theorem lastRank_val (i : B h) : (lastRank f i).val + 1 = Control.histogram f (f i) none := by
  obtain ⟨he, hr⟩ := last_spec f i
  rw [lastRank, Function.comp_apply, groupRank_val, Control.rank, Control.histogram_some, he,
    Control.histogram_none]
  let S := Finset.univ.filter fun j => f j = f i
  have hi : groupLast f i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  change _ = S.card
  rw [← Finset.card_erase_add_one hi]
  congr 2
  ext j
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, (hr j h.2).lt_of_ne h.1⟩⟩

variable (F : Type) [Field F]

theorem cheap_first (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupFirst 103 := by
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp)
  have a := ((cheap_order F h k).pair (cheap_sorted_leader F h k)).comp get
  exact ((a.pair (cheap_inverse_order F h k)).comp get).mono (by decide)

theorem cheap_last (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) groupLast 110 := by
  have hw := column_width h (Nat.le_add_left k h)
  have hi := column_width h (Nat.le_add_right h k)
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp)
  have rev : Cheap F h (h + k) (Column h k) (Column h k) (fun f => f ∘ Fin.rev) 2 :=
    Cheap.project F hw hw (fun i => (i.1.rev, i.2)) (fun _ _ => rfl)
  have a := rev.comp (cheap_first F h k)
  have r := Cheap.const F hw hi Fin.rev
  have b := (a.pair r).comp get
  exact ((r.pair b).comp get).mono (by decide)

theorem cheap_other (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) other 120 := by
  have hh := Nat.le_add_right h k
  have i := Cheap.const F (column_width h (Nat.le_add_left k h)) (column_width h hh) id
  have a := cheap_first F h k
  have b := cheap_last F h k
  have eq := (a.pair i).zip.comp (Cheap.map (fun _ => _) (fun _ => cheap_eq F hh))
  have H := (((b.pair a).zip.pair eq).zip.comp (Cheap.map (fun _ => _) (fun _ => (cheap_select F h).widen hh)))
  convert H.mono (d := 120) (by decide) using 1
  funext x i
  simp [other]

theorem cheap_lastRank (h k : ℕ) :
    Cheap F h (h + k) (Column h k) (Perm h) lastRank 112 :=
  (((cheap_groupRank F h k).pair (cheap_last F h k)).comp
    (Cheap.lookup F h (h + k) (.addr h) (by omega) (by simp))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-! # Treating a tuple of fixed-width fields as one comparison key -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ} (A : Format)

private def layout : slots (word A.width) ≃ A.pins :=
  @Fintype.equivOfCardEq _ _ (slotsFintype _) A.finite
    ((card_slots _).trans (wd_word _))

def Format.serial : A.obj ≃ B A.width :=
  (A.code.trans ((layout A).symm.arrowCongr (Equiv.refl _))).trans (Format.addr _).code.symm

def Format.keys (f : B h → A.obj) := A.serial ∘ f

theorem cheap_keys (F : Type) [Field F] (h : ℕ) (ha : A.width ≤ k) :
    Cheap F h k (.vec h A) (Column h A.width) A.keys 2 := by
  have b : (Format.vec h A).width ≤ 2 ^ h * (100 + k) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Cheap.project F b (column_width h ha) (fun i => (i.1, layout A i.2))
  intro f i
  change (Format.addr A.width).code (A.serial (f i.1)) i.2 = _
  rw [Format.serial, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem keys_rank [DecidableEq A.obj] (f : B h → A.obj) (i : B h) :
    (groupRank (A.keys f) i).val = Control.rank f i := by
  rw [groupRank_val, Control.rank, Control.rank, Control.histogram_some, Control.histogram_some]
  congr 1
  ext j
  simp [Format.keys]

theorem keys_last [DecidableEq A.obj] (f : B h → A.obj) (i : B h) :
    (lastRank (A.keys f) i).val + 1 = (Finset.univ.filter fun j => f j = f i).card := by
  rw [lastRank_val, Control.histogram_none]
  congr 1
  ext j
  simp [Format.keys]

/-- Comparing the counts in two fibers tests whether all rows in the
first fiber agree on their additional field. -/
theorem same_group {D : Format} [DecidableEq A.obj] [DecidableEq D.obj]
    (f : B h → A.obj) (g : B h → D.obj) (i : B h) :
    lastRank (A.keys f) i = lastRank ((A.pair D).keys (fun j => (f j, g j))) i ↔
      ∀ j, f j = f i → g j = g i := by
  have hl := keys_last A f i
  have hr := keys_last (A.pair D) (fun j => (f j, g j)) i
  let s := Finset.univ.filter fun j => f j = f i
  let t := Finset.univ.filter fun j => (f j, g j) = (f i, g i)
  have sub : t ⊆ s := fun j h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, congrArg Prod.fst (Finset.mem_filter.mp h).2⟩
  constructor
  · intro h j he
    rw [h] at hl
    have eq : t = s := Finset.eq_of_subset_of_card_le sub (hl.symm.trans hr).le
    have hm : j ∈ t := eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    exact congrArg Prod.snd (Finset.mem_filter.mp hm).2
  · intro h
    have eq : s = t := Finset.Subset.antisymm (fun j he => by
      obtain ⟨_, he⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext he (h j he)⟩) sub
    exact Fin.ext (Nat.succ_inj.mp (hl.trans ((congrArg Finset.card eq).trans hr.symm)))

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# Matching rows at equal rank

The first key distinguishes the two colors. The second key erases the
color and adds its within-color rank. Every active fiber of that key
contains at most one row of each color. Comparing two group counts
then tests that a thin item lies entirely in one thick bin.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows

variable {h k : ℕ} (x : Rows h k)

abbrev ColorKey (k : ℕ) := Format.pair .bit (.pair .bit (.addr k))
abbrev RankKey (h k : ℕ) := Format.pair .bit (.pair (.addr k) (.addr h))
abbrev ItemKey (k : ℕ) := (ColorKey k).pair (.addr k)
abbrev BinKey (k : ℕ) := Format.pair .bit (.addr k)

def ordinal := groupRank ((ColorKey k).keys x.key)

def rankKey (i : B h) : (RankKey h k).obj := (x.active i, x.src i, x.ordinal i)

def friend := other ((RankKey h k).keys x.rankKey)

theorem friend_spec : x.friends x.friend := by
  intro i hi
  let f := (RankKey h k).keys x.rankKey
  let a := x.friend i
  have ord j : (x.ordinal j).val = Control.rank x.key j := keys_rank (ColorKey k) x.key j
  have eqn (j : B h) : f j = f i ↔ x.active j = true ∧ x.src j = x.src i ∧
      Control.rank x.key j = Control.rank x.key i := by
    simp only [f, Format.keys, Function.comp_apply, Equiv.apply_eq_iff_eq, rankKey,
      Prod.mk.injEq, hi.1, Fin.ext_iff, ord]
  have ho := other_spec f i
  obtain ⟨active, src, rank⟩ := (eqn a).mp ho.1
  have thick (ha : a ≠ i) : x.isThick a := by
    refine ⟨active, ?_⟩
    cases h : x.thick a
    · apply False.elim
      apply ha
      apply Control.rank_injective x.key
      exact Prod.ext (Prod.ext (active.trans hi.1.symm) (Prod.ext (h.trans hi.2.symm) src)) rank
    · rfl
  refine ⟨?_, fun h => ⟨thick h, src, rank⟩⟩
  intro j hj hs hr
  have ne : j ≠ i := by intro eq; subst j; simp [isThin, isThick] at hi hj; grind
  have ha := thick (ho.2 j ((eqn _).mpr ⟨hj.1, hs, hr⟩) ne)
  apply Control.rank_injective x.key
  exact Prod.ext (Prod.ext (ha.1.trans hj.1.symm) (Prod.ext (ha.2.trans hj.2.symm) (src.trans hs.symm)))
    (rank.trans hr.symm)

def itemKey (i : B h) : (ItemKey k).obj := (x.key i, x.item i)

def binKey (i : B h) : (BinKey k).obj := (decide (x.friend i = i), x.dest (x.friend i))

def sameBin (i : B h) :=
  decide (lastRank ((ItemKey k).keys x.itemKey) i =
    lastRank (((ItemKey k).pair (BinKey k)).keys (fun j => (x.itemKey j, x.binKey j))) i)

def mask (i : B h) := x.active i && !x.thick i && !(x.binKey i).1 && x.sameBin i

theorem mask_iff (i : B h) : x.mask i = true ↔ x.passes x.friend i := by
  have he : x.sameBin i = true ↔ ∀ j, x.itemKey j = x.itemKey i → x.binKey j = x.binKey i := by
    rw [sameBin, decide_eq_true_eq, same_group]
  simp only [mask, Bool.and_eq_true, Bool.not_eq_true', he, itemKey, key, binKey,
    decide_eq_false_iff_not, Prod.mk.injEq, passes, isThin]
  grind

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section
/-!
# Bounded-fan-in costs for ordered matching

Use two rank comparisons per row. The costs depend polynomially on
the address and label widths and linearly on the padded array length.
They do not depend on the number of distinct keys or the item size.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
variable (F : Type) [Field F] (h k : ℕ)

def overhead (h k : ℕ) := 2 * h + 4 * k + 4

private theorem widths :
    h + (ColorKey k).width ≤ overhead h k ∧
    h + (RankKey h k).width ≤ overhead h k ∧
    h + (ItemKey k).width ≤ overhead h k ∧
    h + ((ItemKey k).pair (BinKey k)).width ≤ overhead h k := by
  simp only [ColorKey, RankKey, ItemKey, BinKey, Format.width_pair, Format.width_addr, overhead]
  rw [Format.width_bit]
  omega

theorem row_width : (RowFmt h k).width ≤ 2 ^ h * (100 + overhead h k) ^ 1 := by
  simp only [RowFmt, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
  rw [Format.width_bit]
  exact Nat.mul_le_mul_left _ (by unfold overhead; omega)

private theorem cheap_color :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (ColorKey k)) key 10 := by
  have x := Cheap.id F (row_width h k)
  exact ((x.fst.pair (x.snd.fst.pair x.snd.snd.fst).zip).zip).mono (by decide)

theorem cheap_friend : Cheap F h (overhead h k) (RowFmt h k) (Perm h) friend 122 := by
  have hc := (widths h k).1
  have hr := (widths h k).2.1
  have x := Cheap.id F (row_width h k)
  have key := (cheap_color F h k).comp (cheap_keys (ColorKey k) F h (by omega))
  have rank := key.comp ((cheap_groupRank F h _).widen hc)
  have row := (x.fst.pair (x.snd.snd.fst.pair rank).zip).zip
  have keys := row.comp (cheap_keys (RankKey h k) F h (by omega))
  exact (keys.comp ((cheap_other F h _).widen hr)).mono (by decide)

private theorem cheap_missed :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) (fun x i => decide (friend x i = i)) 125 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have idx := Cheap.const F (row_width h k) (column_width h hh) id
  have eq := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_eq F hh)
  exact (((cheap_friend F h k).pair idx).zip.comp eq).mono (by decide)

private theorem cheap_item :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (ItemKey k)) itemKey 12 := by
  have x := Cheap.id F (row_width h k)
  exact ((cheap_color F h k).pair x.snd.snd.snd.fst).zip.mono (by decide)

private theorem cheap_bin :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h (BinKey k)) binKey 127 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have hk : k ≤ overhead h k := by unfold overhead; omega
  have x := Cheap.id F (row_width h k)
  have addr := (x.snd.snd.snd.snd.pair (cheap_friend F h k)).comp
    (Cheap.lookup F h (overhead h k) (.addr k) hh (by simpa))
  exact ((cheap_missed F h k).pair addr).zip.mono (by decide)

private theorem cheap_sameBin :
    Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) sameBin 135 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have count (A : Format) (hw : h + A.width ≤ overhead h k) :=
    (cheap_keys A F h (by omega)).comp ((cheap_lastRank F h _).widen hw)
  have first := cheap_item F h k
  have both := (first.pair (cheap_bin F h k)).zip
  have a := first.comp (count _ (widths h k).2.2.1)
  have b := both.comp (count _ (widths h k).2.2.2)
  have eq := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_eq F hh)
  exact ((a.pair b).zip.comp eq).mono (by decide)

private theorem cheap_bool (f : Bool × Bool → Bool) :
    Cheap F 0 (overhead h k) (.pair .bit .bit) .bit f 2 := by
  refine ⟨_, Coloring.small (A := .pair .bit .bit) (by simp) f, ?_⟩
  change 2 + 1 + 200 ≤ _
  ring_nf
  omega

theorem cheap_mask : Cheap F h (overhead h k) (RowFmt h k) (.vec h .bit) mask 140 := by
  have x := Cheap.id F (row_width h k)
  have notAnd := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_bool F h k (fun z => z.1 && !z.2))
  have andNet := Cheap.map (h := h) (fun _ => _) (fun _ => cheap_bool F h k (fun z => z.1 && z.2))
  have thin := (x.fst.pair x.snd.fst).zip.comp notAnd
  have matched := (thin.pair (cheap_missed F h k)).zip.comp notAnd
  exact ((matched.pair (cheap_sameBin F h k)).zip.comp andNet).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

/-! # Returning the matching mask and mate addresses in the original order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
variable {h k : ℕ}

def control (x : Rows h k) : (B h → Bool) × (B h → B h) :=
  let y := x.gather x.perm
  (y.mask ∘ x.perm.symm, x.perm ∘ y.friend ∘ x.perm.symm)

theorem cheap_control (F : Type) [Field F] (h k : ℕ) :
    Cheap F h (overhead h k) (RowFmt h k) (.pair (.vec h .bit) (Perm h)) control 150 := by
  have hh : h ≤ overhead h k := by unfold overhead; omega
  have hk : h + k + 1 ≤ overhead h k := by unfold overhead; omega
  have forward := (cheap_perm F h k).widen hk
  have backward : Cheap F h (overhead h k) (RowFmt h k) (Perm h)
      (fun x => ⇑(perm x).symm) 101 := by
    obtain ⟨g, hg, he⟩ := cheap_inverse F h
    have H := forward.comp (hg.widen hh)
    have eq : g ∘ (fun x : Rows h k => ⇑(perm x)) = fun x => ⇑(perm x).symm := funext fun x => he _
    rwa [eq] at H
  have sorted := ((Cheap.id F (row_width h k)).pair forward).comp ((cheap_gather F h k).widen hk)
  have bit := Cheap.lookup F h (overhead h k) .bit hh (by rw [Format.width_bit]; omega)
  have addr := Cheap.lookup F h (overhead h k) (.addr h) hh (by simpa)
  have keep := ((sorted.comp (cheap_mask F h k)).pair backward).comp bit
  have mate := ((sorted.comp (cheap_friend F h k)).pair backward).comp addr
  exact (keep.pair ((forward.pair mate).comp addr)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

/-!
# The matching decoded from the row circuit

The selected mask is constant on each thin item. On this mask the friend
pointer gives a distinct thick mate, with common destination for the item.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
open Packing Finset
open scoped Classical

variable {E P : Type} {r h k : ℕ} {src dst : E → P} {ix : E → Cell r}
  (x : P → Rows h k) (pos : E → B h) {tag : P → B k}

/-- Both the mask and the mate address are specified, for every unit. -/
private structure SortedControls (m : Matching src dst ix) : Prop where
  mask : ∀ e, (m.plan (src e) (ix e)).isSome = (x (src e)).mask (pos e)
  mate : ∀ e, pos (m.mate e) = (x (src e.val)).friend (pos e.val)

private theorem decode {c : Color r} (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p)) :
    ∃ m : Matching src dst ix, m.color = c ∧ SortedControls x pos m := by
  let take e := (x (src e)).passes (x (src e)).friend (pos e)
  have pick (e : E) : ∃ d : E, take e → src d = src e ∧
      pos d = (x (src e)).friend (pos e) ∧ Packing.thick c (ix d) := by
    by_cases he : take e
    · have ht := ((x (src e)).friend_spec _ he.1).2 he.2.1
      obtain ⟨d, hd, hp⟩ := (enc _).onto _ ht.1.1 (ht.2.1.trans ((enc _).source e rfl))
      exact ⟨d, fun _ => ⟨hd, hp, ((enc _).isThick d hd).mp (hp.symm ▸ ht.1)⟩⟩
    · exact ⟨e, fun h => (he h).elim⟩
  choose mate hm using pick
  have same (e d : E) (he : take e) (hs : src d = src e) (hi : ix d = ix e) :
      take d ∧ dst (mate d) = dst (mate e) := by
    let z := enc (src e)
    have ht := (z.isThin d hs).mpr (hi.symm ▸ (z.isThin e rfl).mp he.1)
    have hsrc := (z.source d hs).trans (z.source e rfl).symm
    have hit := (z.item d e hs rfl).mpr hi
    obtain ⟨hne, hdst⟩ := he.2.2 (pos d) ht hsrc hit
    have hd : take d := by
      unfold take
      rw [hs]
      refine ⟨ht, hne, fun j hj h₁ h₂ => ?_⟩
      obtain ⟨hn, h⟩ := he.2.2 j hj (h₁.trans hsrc) (h₂.trans hit)
      exact ⟨hn, h.trans hdst.symm⟩
    refine ⟨hd, (z.dest _ _ ((hm d hd).1.trans hs) (hm e he).1).mp ?_⟩
    rw [(hm d hd).2.1, (hm e he).2.1, hs]
    exact hdst
  let plan p t :=
    if h : ∃ e, src e = p ∧ ix e = t ∧ take e then some (dst (mate h.choose)) else none
  have used p t (h : (plan p t).isSome) : ∃ e, src e = p ∧ ix e = t ∧ take e := by
    by_contra hn
    simp only [plan, dif_neg hn, Option.isSome_none, Bool.false_eq_true] at h
  have spec (e : E) (he : take e) : plan (src e) (ix e) = some (dst (mate e)) := by
    have h : ∃ d, src d = src e ∧ ix d = ix e ∧ take d := ⟨e, rfl, rfl, he⟩
    unfold plan
    rw [dif_pos h, (same e _ he h.choose_spec.1 h.choose_spec.2.1).2]
  have selected (e : E) : (plan (src e) (ix e)).isSome ↔ take e := by
    constructor
    · intro h
      obtain ⟨d, hs, hi, hd⟩ := used _ _ h
      exact (same d e hd hs.symm hi.symm).1
    · intro he
      simp [spec e he]
  let f : {e // (plan (src e) (ix e)).isSome} ↪ E := ⟨fun e => mate e.val, by
    rintro ⟨e, he⟩ ⟨d, hd⟩ eq
    have te := (selected e).mp he
    have td := (selected d).mp hd
    have hs := (hm d td).1.symm.trans ((congrArg src eq.symm).trans (hm e te).1)
    have hp := (hm e te).2.1.symm.trans ((congrArg pos eq).trans (hm d td).2.1)
    unfold take at td
    rw [hs] at hp td
    exact Subtype.ext ((enc _).inj e d rfl hs ((x _).friend_injective (x _).friend_spec te td hp))⟩
  let m : Matching src dst ix := {
    color := c
    plan := plan
    thin p t h := by
      obtain ⟨e, _, rfl, he⟩ := used p t h
      exact ((enc _).isThin e rfl).mp he.1
    used p t h := by
      obtain ⟨e, hs, hi, _⟩ := used p t h
      exact ⟨e, hs, hi⟩
    mate := f
    spec e := by
      have he := (selected e.val).mp e.property
      exact ⟨(hm _ he).2.2, (hm _ he).1, spec _ he⟩ }
  refine ⟨m, rfl, ?_, fun e => (hm _ ((selected _).mp e.property)).2.1⟩
  intro e
  exact Bool.eq_iff_iff.mpr ((selected e).trans ((x _).mask_iff _).symm)

private theorem decoded_count [Fintype E] [Fintype P] {c : Color r}
    (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p)) (sorted : ∀ p, (x p).sorted)
    (b K : ℕ) (size : ∀ p t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (deg : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K)
    {m : Matching src dst ix} (hm : SortedControls x pos m) :
    (∑ p, min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card) ≤
      m.count + b * K * Fintype.card P := by
  let selected := univ.filter fun e => (m.plan (src e) (ix e)).isSome
  have ht (p : P) :
      (univ.filter fun e => src e = p ∧ (x p).passes (x p).friend (pos e)) =
        selected.filter fun e => src e = p := by
    ext e
    simp only [selected, mem_filter, mem_univ, true_and, hm.mask, mask_iff]
    by_cases hp : src e = p <;> simp [hp]
  have h := sum_le_sum (s := univ) fun p _ =>
    (enc p).local_count (sorted p) (x p).friend_spec b K (size p) (deg p)
  simp_rw [ht] at h
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (fun e _ => mem_univ (src e)),
    sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm (Fintype.card P)] at h
  exact h

private theorem gather_enc {c : Color r} (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p))
    (p : P) : ((x p).gather (x p).perm).Represents src dst ix c p
      (fun e => (x (src e)).perm.symm (pos e)) (tag p) := by
  let z := enc p
  constructor
  · intro e f he hf eq
    rw [he, hf] at eq
    exact z.inj e f he hf ((x p).perm.symm.injective eq)
  · intro e he
    simpa only [gather, active, he, Function.comp_apply, Equiv.apply_symm_apply] using z.active e he
  · intro i hi ht
    obtain ⟨e, he, hp⟩ := z.onto _ hi ht
    exact ⟨e, he, by rw [he, hp, Equiv.symm_apply_apply]⟩
  · intro e he
    simpa only [gather, Rows.src, he, Function.comp_apply, Equiv.apply_symm_apply] using z.source e he
  · intro e he
    simpa only [gather, Rows.thick, he, Function.comp_apply, Equiv.apply_symm_apply] using z.thick e he
  · intro e f he hf
    simpa only [gather, dest, he, hf, Function.comp_apply, Equiv.apply_symm_apply] using z.dest e f he hf
  · intro e f he hf
    simpa only [gather, item, he, hf, Function.comp_apply, Equiv.apply_symm_apply] using z.item e f he hf

/-- The controls in original row order determine the entire matching. -/
structure Controls (m : Matching src dst ix) : Prop where
  mask : ∀ e, (m.plan (src e) (ix e)).isSome = (x (src e)).control.1 (pos e)
  mate : ∀ e, pos (m.mate e) = (x (src e.val)).control.2 (pos e.val)

theorem controlled_matching [Fintype E] [Fintype P] {c : Color r}
    (enc : ∀ p, (x p).Represents src dst ix c p pos (tag p))
    (b K : ℕ) (size : ∀ p t, (univ.filter fun e => src e = p ∧ ix e = t).card ≤ b)
    (deg : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, m.color = c ∧ Controls x pos m ∧
      (∑ p, min (univ.filter fun e => src e = p ∧ ¬Packing.thick c (ix e)).card
        (univ.filter fun e => src e = p ∧ Packing.thick c (ix e)).card) ≤
        m.count + b * K * Fintype.card P := by
  let row p := (x p).gather (x p).perm
  let loc e := (x (src e)).perm.symm (pos e)
  have rep := gather_enc x pos enc
  obtain ⟨m, hc, hm⟩ := decode row loc rep
  refine ⟨m, hc, ⟨hm.mask, ?_⟩, decoded_count row loc rep (fun p => (x p).gather_sorted)
    b K size deg hm⟩
  intro e
  have he := hm.mate e
  unfold loc at he
  rw [(m.spec e).2.1] at he
  exact (x _).perm.symm_apply_eq.mp he

/-- Different colonies may share an array, with one source tag per colony.
Array positions and tags may depend on the affine coloring. -/
theorem controlled_subround [Fintype E] [Fintype P] (src dst : E → P) (ix : E → Cell r)
    (rows : Color r → P → Rows h k) (loc : Color r → E → B h) (key : Color r → P → B k)
    (enc : ∀ c p, (rows c p).Represents src dst ix c p (loc c) (key c p))
    (u L : ℝ) (K : ℕ) (hu : 0 < u) (hL : 0 ≤ L)
    (hs : ∀ p t, u * (univ.filter fun e => src e = p ∧ ix e = t).card ≤ L)
    (hd : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, Controls (rows m.color) (loc m.color) m ∧
      u * Fintype.card E * (3 / 8) ≤ u * m.count + L * (K + 1) * Fintype.card P := by
  apply subround_of_matching src dst ix u L K hu hL hs
  intro c b hb
  obtain ⟨m, hm, hc, hn⟩ := controlled_matching (rows c) (loc c) (enc c) b K hb hd
  exact ⟨m, by rw [hm]; exact hc, hn⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

section
/-!
# Reading a matching in either direction

The friend address is an involution even for an unused row. Looking
up the mask at that address therefore identifies all used thick units.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring.Rows

variable {h k : ℕ} (x : Rows h k)

private theorem equal_of_rankKey {i j : B h}
    (eq : x.rankKey i = x.rankKey j) (he : x.thick i = x.thick j) : i = j := by
  obtain ⟨ha, hs⟩ := Prod.mk.inj eq
  obtain ⟨hs, hr⟩ := Prod.mk.inj hs
  have ord i : (x.ordinal i).val = Control.rank x.key i := keys_rank (ColorKey k) x.key i
  exact Control.rank_injective x.key (Prod.ext (Prod.ext ha (Prod.ext he hs))
    ((ord i).symm.trans ((congrArg Fin.val hr).trans (ord j))))

private theorem friend_key (i : B h) : x.rankKey (x.friend i) = x.rankKey i :=
  (RankKey h k).serial.injective (other_spec ((RankKey h k).keys x.rankKey) i).1

private theorem friend_involutive : Function.Involutive x.friend := by
  intro i
  by_cases he : x.friend i = i
  · rw [he, he]
  let j := x.friend i
  have h₁ := x.friend_key i
  have h₂ := x.friend_key j
  have hn : x.friend j ≠ j :=
    (other_spec ((RankKey h k).keys x.rankKey) j).2 i
      (congrArg (RankKey h k).serial h₁.symm) (Ne.symm he)
  apply x.equal_of_rankKey (h₂.trans h₁)
  have hi : x.thick j ≠ x.thick i := mt (x.equal_of_rankKey h₁) he
  have hj : x.thick (x.friend j) ≠ x.thick j := mt (x.equal_of_rankKey h₂) hn
  cases ha : x.thick j <;> simp [ha] at hi hj <;> exact hj.trans hi.symm

theorem control_involutive : Function.Involutive x.control.2 := by
  intro i
  simp only [control, Function.comp_apply, Equiv.symm_apply_apply,
    friend_involutive (x.gather x.perm) _, Equiv.apply_symm_apply]

theorem control_source (i : B h) :
    x.active (x.control.2 i) = x.active i ∧ x.src (x.control.2 i) = x.src i := by
  let y := x.gather x.perm
  obtain ⟨ha, hs⟩ := Prod.mk.inj (y.friend_key (x.perm.symm i))
  have h := And.intro ha (Prod.mk.inj hs).1
  simpa only [control, y, gather, active, src, Function.comp_apply, Equiv.apply_symm_apply] using h

variable {E P : Type} {r : ℕ} {src dst : E → P} {ix : E → Packing.Cell r}
  {rows : P → Rows h k} {pos : E → B h} {m : Packing.Matching src dst ix}
  (ctl : Controls rows pos m)

include ctl

theorem Controls.back (i : {e // (m.plan (src e) (ix e)).isSome}) :
    (rows (src i.val)).control.2 (pos (m.mate i)) = pos i.val := by
  rw [ctl.mate]
  exact (rows _).control_involutive _

theorem Controls.used_iff {tag : P → B k}
    (enc : ∀ p, (rows p).Represents src dst ix m.color p pos (tag p)) (e : E) :
    (rows (src e)).control.1 ((rows (src e)).control.2 (pos e)) = true ↔
      ∃ i, m.mate i = e := by
  let x := rows (src e)
  constructor
  · intro h
    obtain ⟨ha, hs⟩ := x.control_source (pos e)
    obtain ⟨t, ht, hi⟩ := (enc _).onto _ (ha.trans ((enc _).active e rfl)) (hs.trans ((enc _).source e rfl))
    have hp : (m.plan (src t) (ix t)).isSome := by rw [ctl.mask, ht, hi]; exact h
    refine ⟨⟨t, hp⟩, (enc _).inj _ _ ((m.spec ⟨t, hp⟩).2.1.trans ht) rfl ?_⟩
    rw [ctl.mate]
    change (rows (src t)).control.2 (pos t) = _
    rw [ht, hi]
    exact x.control_involutive _
  · rintro ⟨i, rfl⟩
    rw [(m.spec i).2.1, ctl.back, ← ctl.mask]
    exact i.property

end OAI.LinearAlgebra.MatrixExponent.Coloring.Rows
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood -/

/-!
# The exterior payload bank of a stage

Only the occupied prefix of each assigned slot stores data.
All other positions are pinned to zero. The physical width
depends on the total length allowance, up to a factor for the
number of dyadic levels.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Transcript
open scoped Classical

namespace Fmt

abbrev Port (m V k : ℕ) := Σ s : Slot (2 ^ m) V k, Fin (capacity s)

abbrev payload (m V k : ℕ) : Format := ⟨Port m V k → Bool, Port m V k, Equiv.refl _⟩

theorem width_payload (m V k : ℕ) : (payload m V k).width ≤ (k + 1) * (2 * V) := by
  simpa only [Format.width, payload, Fintype.card_sigma, Fintype.card_fin] using
    sum_capacity (2 ^ m) V k

end Fmt

variable {m V k : ℕ}

/-- An empty host takes one unit, so the usual dyadic capacity
bounds apply without an exception at zero. -/
structure Payload (m V k : ℕ) where
  length : B m → ℕ
  total : ∑ i, max 1 (length i) ≤ V
  longest : ∀ i, length i ≤ 2 ^ k

namespace Payload
variable (p : Payload m V k)

abbrev Bit := Σ i, Fin (p.length i)

def seat : Selector (B m) (Slot (2 ^ m) V k) :=
  Selector.packed (fun i => max 1 (p.length i)) (fun _ => lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (by simp)
    p.total (fun i => max_le (Nat.two_pow_pos k) (p.longest i))

theorem fits (i : B m) : p.length i ≤ capacity (p.seat.write i) :=
  (le_max_right 1 _).trans (Selector.packed_size (fun t => max 1 (p.length t)) _ _ _ _ i)

/-- Number each channel's bits in their original order. -/
def wire : p.Bit ↪ Fmt.Port m V k :=
  Function.Embedding.sigmaMap ⟨p.seat.write, p.seat.injective⟩ (fun i => Fin.castLEEmb (p.fits i))

def store (f : p.Bit → Bool) : (Fmt.payload m V k).obj :=
  Function.extend p.wire f (fun _ => false)

@[simp] theorem read_store (f : p.Bit → Bool) (i : p.Bit) : p.store f (p.wire i) = f i :=
  p.wire.injective.extend_apply _ _ _

theorem padding (f : p.Bit → Bool) (i : Fmt.Port m V k) (hi : i ∉ Set.range p.wire) :
    p.store f i = false := Function.extend_apply' _ _ _ hi

theorem store_unique (f : p.Bit → Bool) (x : (Fmt.payload m V k).obj)
    (hr : ∀ i, x (p.wire i) = f i) (hz : ∀ i ∉ Set.range p.wire, x i = false) :
    x = p.store f := by
  funext i
  by_cases hi : i ∈ Set.range p.wire
  · obtain ⟨j, rfl⟩ := hi
    rw [hr, read_store]
  · rw [hz _ hi, padding _ _ _ hi]

theorem store_injective : Function.Injective p.store := by
  intro x y he
  funext i
  simpa using congrFun he (p.wire i)

end Payload
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Ordered bundles on a common host

Patterns use short neighbor indices at every occurrence. The decoding
table is independent of the global host names and the block number.
Port order inside each span is the same at its two ends. Width zero
permits unused seats, including a scalar with no arguments.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

structure Pattern (F : Type) (d k e : ℕ) where
  width : B k → B e → ℕ
  direction : B k → B e → Bool
  peer : B k → B e → Option (B d × B k × B e)
  value : (j : B k) → (∀ s : B e, Fin (width j s) → Bool) → F

structure Scheme (F : Type) where
  m : ℕ
  d : ℕ
  h : ℕ
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Pattern F d k e

namespace Scheme
variable {F : Type} (S : Scheme F)

abbrev format := Fmt.rows S.m S.d S.h (.addr S.ℓ)
abbrev Vtx := B S.m × B S.h × B S.k
abbrev Span := S.Vtx × B S.e

variable (r : S.format.obj)

def pattern (v : S.Vtx) := S.decode ((r v.1).2 v.2.1)

def width (p : S.Span) := (S.pattern r p.1).width p.1.2.2 p.2

def direction (p : S.Span) := (S.pattern r p.1).direction p.1.2.2 p.2

def peer (p : S.Span) : Option S.Span :=
  ((S.pattern r p.1).peer p.1.2.2 p.2).map
    fun t => (((r p.1.1).1 t.1, p.1.2.1, t.2.1), t.2.2)

def Proper : Prop := ∀ p q, S.peer r p = some q →
  S.peer r q = some p ∧ S.width r p = S.width r q ∧ S.direction r p ≠ S.direction r q

abbrev Pin := Σ p : S.Span, Fin (S.width r p)
abbrev LocalPin (v : S.Vtx) := Σ s : B S.e, Fin (S.width r (v, s))
abbrev exposed := {p : S.Pin r // S.peer r p.1 = none}

def port (v : S.Vtx) (p : S.LocalPin r v) : S.Pin r := ⟨(v, p.1), p.2⟩

def table (v : S.Vtx) (x : S.LocalPin r v → Bool) :=
  (S.pattern r v).value v.2.2 fun s i => x ⟨s, i⟩

def Joins (p q : S.Pin r) : Prop := S.peer r p.1 = some q.1 ∧ p.2.val = q.2.val

def Agrees (x : S.exposed r → Bool) (y : S.Pin r → Bool) : Prop :=
  (∀ p, y p.val = x p) ∧ ∀ p q, S.Joins r p q → y p = y q

def eval [Field F] (x : S.exposed r → Bool) :=
  ∑ y : S.Pin r → Bool, if S.Agrees r x y then ∏ v, S.table r v (y ∘ S.port r v) else 0

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Station tables in span order

Each side lists the spans in increasing order and the bits of each
span in increasing offset. Only the pattern and local station label
are needed to construct the table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Pattern
open Coloring Transcript

variable {F : Type} {d k e : ℕ} (P : Pattern F d k e) (j : B k)

abbrev Pin := Σ s, Fin (P.width j s)
private abbrev Side (b : Bool) := {s // P.direction j s = b}
private abbrev lengths (b : Bool) (s : P.Side j b) := P.width j s.1
private abbrev Group (b : Bool) := Σ s, Fin (P.lengths j b s)

def wire (b : Bool) := word (Fintype.card (Lex (P.Group j b)))

private def serial (b : Bool) : slots (P.wire j b) ≃ P.Group j b :=
  ((positions (P.wire j b)).trans (finCongr (wd_word _))).trans
    ((Fintype.orderIsoFinOfCardEq (Lex (P.Group j b)) rfl).toEquiv.trans ofLex)

private def flat (b : Bool) (q : P.Group j b) : P.Pin j := ⟨q.1.1, q.2⟩

private theorem flat_inj (b : Bool) : Function.Injective (P.flat j b) := by
  rintro ⟨⟨s, h⟩, i⟩ ⟨⟨t, h'⟩, l⟩ he
  have eq : s = t := congrArg Sigma.fst he
  subst t
  have : i = l := Fin.ext (congrArg (fun x => x.2.val) he)
  rw [this]

private def sides : P.Group j false ⊕ P.Group j true ≃ P.Pin j :=
  Equiv.ofBijective (Sum.elim (P.flat j false) (P.flat j true)) (by
    constructor
    · rintro (i|i) (l|l) h
      · exact congrArg Sum.inl (P.flat_inj j _ h)
      · have he : i.1.1 = l.1.1 := congrArg Sigma.fst h
        have := i.1.2
        rw [he, l.1.2] at this
        cases this
      · have he : i.1.1 = l.1.1 := congrArg Sigma.fst h
        have := i.1.2
        rw [he, l.1.2] at this
        cases this
      · exact congrArg Sum.inr (P.flat_inj j _ h)
    · rintro ⟨s, i⟩
      cases h : P.direction j s
      · exact ⟨.inl ⟨⟨s, h⟩, i⟩, rfl⟩
      · exact ⟨.inr ⟨⟨s, h⟩, i⟩, rfl⟩)

def orderedPin : slots (P.wire j false) ⊕ slots (P.wire j true) ≃ P.Pin j :=
  ((P.serial j false).sumCongr (P.serial j true)).trans (P.sides j)

theorem pin_side (i : slots (P.wire j false) ⊕ slots (P.wire j true)) :
    P.direction j (P.orderedPin j i).1 = i.isRight := by
  cases i with
  | inl i => exact (P.serial j false i).1.2
  | inr i => exact (P.serial j true i).1.2

def orderedTable : Table F :=
  ⟨P.wire j false, P.wire j true, fun x y => P.value j fun s i =>
    Sum.elim (bits (P.wire j false) x) (bits (P.wire j true) y) ((P.orderedPin j).symm ⟨s, i⟩)⟩

theorem sample_ordered (t : P.Pin j → Bool) :
    sample (P.orderedTable j) (t ∘ P.orderedPin j) = P.value j (fun s i => t ⟨s, i⟩) := by
  unfold sample orderedTable
  apply congrArg (P.value j)
  funext s i
  simp only [Equiv.apply_symm_apply]
  have h (x : slots (P.wire j false) ⊕ slots (P.wire j true)) :
      Sum.elim (t ∘ P.orderedPin j ∘ Sum.inl) (t ∘ P.orderedPin j ∘ Sum.inr) x =
        t (P.orderedPin j x) := by cases x <;> rfl
  rw [← Function.comp_assoc, ← Function.comp_assoc] at h
  rw [h, Equiv.apply_symm_apply]

def start (s : B e) :=
  Processor.start (P.lengths j (P.direction j s)) ⟨s, rfl⟩

private theorem start_eq (b : Bool) (s : P.Side j b) :
    P.start j s.1 = Processor.start (P.lengths j b) s := by
  obtain ⟨s, h⟩ := s
  subst b
  rfl

theorem start_left {s t : B e} (h : P.direction j s = P.direction j t) (ht : s < t) :
    P.start j s + P.width j s ≤ P.start j t := by
  rw [P.start_eq j _ ⟨s, h⟩]
  exact Processor.start_left (P.lengths j _) ⟨s, h⟩ ⟨t, rfl⟩ ht

private theorem serial_position (b : Bool) (i : slots (P.wire j b)) :
    (positions (P.wire j b) i).val = P.start j (P.serial j b i).1.1 + (P.serial j b i).2.val := by
  rw [P.start_eq]
  let g := Fintype.orderIsoFinOfCardEq (Lex (P.Group j b)) rfl
  let x := (finCongr (wd_word (Fintype.card (Lex (P.Group j b))))) (positions (P.wire j b) i)
  calc
    _ = (g.symm (g x)).val := by rw [OrderIso.symm_apply_apply]; rfl
    _ = _ := Processor.serial_rank (P.lengths j b) rfl (g x)

theorem position_left (i : slots (P.wire j false)) :
    (positions (P.wire j false) i).val = P.start j (P.orderedPin j (.inl i)).1 +
      (P.orderedPin j (.inl i)).2.val := P.serial_position j false i

theorem position_right (i : slots (P.wire j true)) :
    (positions (P.wire j true) i).val = P.start j (P.orderedPin j (.inr i)).1 +
      (P.orderedPin j (.inr i)).2.val := P.serial_position j true i

end OAI.LinearAlgebra.MatrixExponent.Assembly.Pattern
end

/-!
# Computing the matching at one host position

The neighbor list is common to all blocks of the position. Only a
short index into that list and the neighbor's colony key enter a row.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring

abbrev Input (d h e k ℓ : ℕ) :=
  Format.pair (.vec h .bit) (.pair (.vec h (Fmt.occ d h e k ℓ)) (.vec h (.vec d (.addr ℓ))))

abbrev Labels (h ℓ d : ℕ) := Format.pair (.addr h) (.pair (.addr ℓ) (.addr d))

def rowIndex (h e : ℕ) : B (h + e) ≃ B h × B e :=
  (finCongr (pow_add 2 h e)).trans finProdFinEquiv.symm

variable {d h e k ℓ : ℕ}

def rows (x : (Input d h e k ℓ).obj) : Rows (h + e) (Labels h ℓ d).width :=
  let block i := (rowIndex h e i).1
  let stub i := (x.2.1 (block i)).2 (rowIndex h e i).2
  let code := (Labels h ℓ d).serial
  (fun i => (stub i).1, fun i => x.1 (block i),
   fun i => code (0, (x.2.1 (block i)).1, 0), fun i => code (block i, 0, 0),
   fun i => code (0, x.2.2 (block i) (stub i).2.1, (stub i).2.1))

theorem width_labels (h ℓ d : ℕ) : (Labels h ℓ d).width = h + (ℓ + d) := by simp [Labels]

variable (F : Type) [Field F]

theorem read_one (U : Format) {t : ℕ} (hh : d ≤ t) (hl : U.width ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F 0 t (.pair (.addr d) (.vec d U)) U (fun x => x.2 x.1) 12 := by
  let A := Format.pair (.addr d) (.vec d U)
  have ha : A.width ≤ 2 ^ d * (100 + t) ^ 2 := by
    simp only [A, Format.width_pair, Format.width_vec, Format.width_addr]
    calc
      _ ≤ 2 ^ d * d + 2 ^ d * U.width := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
      _ ≤ _ := by rw [← mul_add]; gcongr; ring_nf; omega
  have hi : (Perm d).width ≤ 2 ^ d * (100 + t) ^ 2 :=
    (column_width _ hh).trans (by gcongr <;> omega)
  have hv : Cheap F d t A (Perm d) (fun x _ => x.1) 3 :=
    Cheap.project F ha hi (fun j => Sum.inl j.2) (fun _ _ => rfl)
  have hs := ((Cheap.id F ha).snd.pair hv).comp (Cheap.lookup F d t U hh hl)
  have hk : U.width ≤ 2 ^ d * (100 + t) ^ 1 := by
    rw [pow_one]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.mul_le_mul_left _ (by omega))
  have hm : (Format.vec d U).width ≤ 2 ^ d * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have out : Cheap F d t (.vec d U) U (fun x => x 0) 2 :=
    Cheap.project F hm hk (fun j => (0, j)) (fun _ _ => rfl)
  obtain ⟨m, hm, hc⟩ := (hs.comp out).mono (d := 11) (by decide)
  refine ⟨m, hm, hc.trans ?_⟩
  rw [pow_zero, one_mul, show 12 = 11 + 1 from rfl, pow_succ' (100 + t) 11]
  exact Nat.mul_le_mul_right _ (by omega)

theorem input_bound (t : ℕ) (h₁ : d ≤ t) (h₂ : k ≤ t) (h₃ : ℓ ≤ t) (hd : 2 ^ d ≤ t) :
    (Input d h e k ℓ).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
  unfold Input
  rw [Format.width_pair, Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec,
    Fmt.width_occ, Format.width_vec, Format.width_vec, Format.width_addr, ← mul_add, ← mul_add,
    pow_add, mul_assoc]
  apply Nat.mul_le_mul_left
  have he : 0 < 2 ^ e := by positivity
  calc
    _ ≤ 2 ^ e * (1 + (ℓ + (1 + (d + k)) + 2 ^ d * ℓ)) := by
      simp only [mul_add]
      have := Nat.le_mul_of_pos_left ℓ he
      have := Nat.le_mul_of_pos_left (2 ^ d * ℓ) he
      omega
    _ ≤ _ := by gcongr; nlinarith only [h₁, h₂, h₃, Nat.mul_le_mul hd h₃]

theorem cheap_rows (d h e k ℓ t : ℕ) (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t)
    (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ) (RowFmt (h + e) (Labels h ℓ d).width) rows 30 := by
  let A := Input d h e k ℓ
  let b i := (rowIndex h e i).1
  let j i := (rowIndex h e i).2
  let stub (x : A.obj) i := (x.2.1 (b i)).2 (j i)
  have wt := ht
  rw [Rows.overhead, width_labels] at wt
  have ha := input_bound (h := h) (e := e) t (show d ≤ t by omega) hw (show ℓ ≤ t by omega) hd
  have hc (i : ℕ) (hi : i ≤ t) : (Column (h + e) i).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 :=
    (column_width _ hi).trans (by gcongr <;> omega)
  have hb : (Format.vec (h + e) .bit).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_bit]
    exact Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  have hn : (Format.vec (h + e) (.vec d (.addr ℓ))).width ≤ 2 ^ (h + e) * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have active : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x i => (stub x i).1) 3 :=
    Cheap.project F ha hb (fun z => .inr (.inl (b z.1, .inr (j z.1, .inl z.2)))) (fun _ _ => rfl)
  have thick : Cheap F (h + e) t A (.vec (h + e) .bit) (fun x i => x.1 (b i)) 3 :=
    Cheap.project F ha hb (fun z => .inl (b z.1, z.2)) (fun _ _ => rfl)
  have label : Cheap F (h + e) t A (Column (h + e) ℓ) (fun x i => (x.2.1 (b i)).1) 3 :=
    Cheap.project F ha (hc ℓ (by omega)) (fun z => .inr (.inl (b z.1, .inl z.2))) (fun _ _ => rfl)
  have near : Cheap F (h + e) t A (Column (h + e) d) (fun x i => (stub x i).2.1) 3 :=
    Cheap.project F ha (hc d (by omega))
      (fun z => .inr (.inl (b z.1, .inr (j z.1, .inr (.inl z.2))))) (fun _ _ => rfl)
  have remote : Cheap F (h + e) t A (.vec (h + e) (.vec d (.addr ℓ))) (fun x i => x.2.2 (b i)) 3 :=
    Cheap.project F ha hn (fun z => .inr (.inr (b z.1, z.2))) (fun _ _ => rfl)
  have addr := (near.pair remote).zip.comp
    (Cheap.map (fun _ => _) (fun _ => read_one (d := d) F (.addr ℓ) (by omega) (by simp; omega) hd))
  have zero (i : ℕ) (hi : i ≤ t) : Cheap F (h + e) t A (Column (h + e) i) (fun _ _ => 0) 3 :=
    Cheap.const F ha (hc i hi) (fun _ => 0)
  have keys := cheap_keys (Labels h ℓ d) F (h + e) (show (Labels h ℓ d).width ≤ t by rw [width_labels]; omega)
  have block := Cheap.const F ha (hc h (by omega)) b
  have src := ((zero h (by omega)).pair (label.pair (zero d (by omega))).zip).zip.comp keys
  have item := (block.pair ((zero ℓ (by omega)).pair (zero d (by omega))).zip).zip.comp keys
  have dest := ((zero h (by omega)).pair (addr.pair near).zip).zip.comp keys
  exact (active.pair (thick.pair (src.pair (item.pair dest)))).mono (by decide)

theorem cheap_match (d h e k ℓ t : ℕ) (ht : Rows.overhead (h + e) (Labels h ℓ d).width ≤ t)
    (hw : k ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F (h + e) t (Input d h e k ℓ) (.pair (.vec (h + e) .bit) (Perm (h + e)))
      (fun x => (rows x).control) 151 :=
  ((cheap_rows F d h e k ℓ t ht hw hd).comp ((Rows.cheap_control F _ _).widen ht)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Packing the exterior bits of a scheme by host and occurrence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme

open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def owner (i : S.exposed r) : B S.m := i.val.1.1.1

abbrev fiber (i : B S.m) := {a : S.exposed r // S.owner r a = i}

def load (i : B S.m) := Fintype.card (S.fiber r i)

def Fits (V k : ℕ) : Prop :=
  (∑ i, max 1 (S.load r i)) ≤ V ∧ ∀ i, S.load r i ≤ 2 ^ k

def spanRows := S.h + S.k + S.e

def hostSpan : B S.m × B S.spanRows ≃ S.Span :=
  ((Equiv.refl _).prodCongr
    ((Match.rowIndex (S.h + S.k) S.e).trans
      ((Match.rowIndex S.h S.k).prodCongr (.refl _)))).trans (Equiv.prodAssoc _ _ _).symm

def spanIndex (p : S.Span) := (S.hostSpan.symm p).2

@[simp] theorem hostSpan_owner (i : B S.m) (t : B S.spanRows) : (S.hostSpan (i, t)).1.1 = i := rfl

@[simp] theorem spanIndex_hostSpan (i : B S.m) (t : B S.spanRows) :
    S.spanIndex (S.hostSpan (i, t)) = t := by rw [spanIndex, Equiv.symm_apply_apply]

@[simp] theorem hostSpan_spanIndex (p : S.Span) : S.hostSpan (p.1.1, S.spanIndex p) = p :=
  S.hostSpan.apply_symm_apply p

def extent (i : B S.m) (t : B S.spanRows) :=
  let p := S.hostSpan (i, t)
  if S.peer r p = none then S.width r p else 0

private def localBits (i : B S.m) : S.fiber r i ≃ Σ t, Fin (S.extent r i t) := by
  have he (a : S.fiber r i) : S.hostSpan (i, S.spanIndex a.val.val.1) = a.val.val.1 :=
    (congrArg (fun z => S.hostSpan (z, S.spanIndex a.val.val.1)) a.2.symm).trans
      (S.hostSpan_spanIndex _)
  let f : S.fiber r i → Σ t, Fin (S.extent r i t) := fun a =>
    ⟨S.spanIndex a.val.val.1, a.val.val.2.val, by
      unfold extent
      rw [he]
      simp only [a.val.property, ite_true]
      exact a.val.val.2.isLt⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b heq
    have h₁ : S.spanIndex a.val.val.1 = S.spanIndex b.val.val.1 := congrArg Sigma.fst heq
    have h₂ : a.val.val.2.val = b.val.val.2.val := congrArg (fun i => i.2.val) heq
    have h₃ : a.val.val.1 = b.val.val.1 := by rw [← he a, ← he b, h₁]
    exact Subtype.ext (Subtype.ext (Sigma.ext h₃ ((Fin.heq_ext_iff (congrArg _ h₃)).mpr h₂)))
  · rintro ⟨t, b⟩
    let u := S.hostSpan (i, t)
    have hb : b.val < if S.peer r u = none then S.width r u else 0 := b.isLt
    split at hb
    swap
    · omega
    rename_i hu
    let p : S.fiber r i := ⟨⟨⟨u, ⟨b.val, hb⟩⟩, hu⟩, rfl⟩
    have hp : (f p).1 = t := S.spanIndex_hostSpan _ _
    exact ⟨p, Sigma.ext hp ((Fin.heq_ext_iff (congrArg _ hp)).mpr rfl)⟩

theorem load_eq (i : B S.m) : S.load r i = ∑ j, S.extent r i j := by
  unfold load
  rw [Fintype.card_congr (S.localBits r i), Fintype.card_sigma]
  simp

/-- Order within one host is lexicographic by block, station, span
and offset within the span. -/
def serial (i : B S.m) : S.fiber r i ≃ Fin (S.load r i) :=
  (S.localBits r i).trans (finSigmaFinEquiv.trans (finCongr (S.load_eq r i).symm))

variable {V k : ℕ} (h : S.Fits r V k)

def payload : Payload S.m V k := ⟨S.load r, h.1, h.2⟩

def index : S.exposed r ≃ (S.payload r h).Bit :=
  (Equiv.sigmaFiberEquiv (S.owner r)).symm.trans (Equiv.sigmaCongrRight (S.serial r))

def start (i : B S.m) (t : B S.spanRows) := ∑ j with j < t, S.extent r i j

private theorem strict_sum {n : ℕ} (f : Fin n → ℕ) (b : Fin n) :
    (∑ i : Fin b.val, f (i.castLE b.isLt.le)) = ∑ i with i < b, f i := by
  let e : Fin b.val ≃ {i // i < b} :=
    { toFun := fun i => ⟨i.castLE b.isLt.le, i.isLt⟩
      invFun := fun i => ⟨i.val.val, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_subtype (p := (· < b)) _ Finset.mem_filter_univ]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem index_val (a : S.exposed r) :
    (S.index r h a).2.val = S.start r (S.owner r a) (S.spanIndex a.val.1) + a.val.2.val := by
  let i := S.owner r a
  let q := S.localBits r i ⟨a, rfl⟩
  change (finSigmaFinEquiv q).val = _
  rw [finSigmaFinEquiv_apply, strict_sum]
  rfl

def wire : S.exposed r ↪ Fmt.Port S.m V k :=
  (S.index r h).toEmbedding.trans (S.payload r h).wire

def store (x : S.exposed r → Bool) : (Fmt.payload S.m V k).obj :=
  (S.payload r h).store (x ∘ (S.index r h).symm)

@[simp] theorem read_store (x : S.exposed r → Bool) (i : S.exposed r) :
    S.store r h x (S.wire r h i) = x i := by
  simp [store, wire]

theorem store_unique (x : S.exposed r → Bool) (y : (Fmt.payload S.m V k).obj)
    (hx : ∀ i, y (S.wire r h i) = x i) (hy : ∀ i ∉ Set.range (S.wire r h), y i = false) :
    y = S.store r h x := by
  apply Payload.store_unique
  · intro i
    simpa [wire] using hx ((S.index r h).symm i)
  · intro i hi
    exact hy i fun ⟨j, hj⟩ => hi ⟨S.index r h j, hj⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Matching reciprocal neighbor names

Sort by the unordered pair of names and return the other row with
that key. A row naming its own host stays fixed, so self-contacts
may have arbitrary multiplicity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

private abbrev Names (m : ℕ) := Format.pair (.addr m) (.addr m)

private def sorted {m : ℕ} (z : B m × B m) := if z.1 < z.2 then z else z.swap

private theorem sorted_swap {m : ℕ} (a b : B m) : sorted (a, b) = sorted (b, a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [sorted, h, not_lt.mpr h.le]
  · rfl
  · simp [sorted, h, not_lt.mpr h.le]

private theorem cheap_sorted (F : Type) [Field F] {m t : ℕ} (hm : m ≤ t) :
    Cheap F 0 t (Names m) (Names m) sorted 12 := by
  have lt : Cheap F 0 t (Names m) .bit (fun z => decide (z.1 < z.2)) 3 := by
    refine ⟨_, numeric_lt F m, ?_⟩
    simp only [Format.width_pair, Format.width_addr]
    rw [Format.width_bit]
    ring_nf
    omega
  have hw : (Names m).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp [Names]; ring_nf; omega
  have a := Cheap.id F hw
  have l := (a.pair lt).comp ((cheap_select F m).widen hm)
  have r := ((a.snd.pair a.fst).pair lt).comp ((cheap_select F m).widen hm)
  convert (l.pair r).mono (d := 12) (by decide) using 1
  funext z
  obtain ⟨x, y⟩ := z
  by_cases he : x < y <;> simp [sorted, he]

variable {j m : ℕ} (host p : B j → B m)

private def keys := (Names m).keys (fun i => sorted (host i, p i))

private def neighbor (i : B j) :=
  if host i = p i then i else other (keys host p) i

private theorem reverse_eq
    (h : ∀ i, p i ≠ host i → ∃! l, p i = host l ∧ p l = host i)
    (i l : B j) (hi : p i ≠ host i) (hl : p i = host l ∧ p l = host i) :
    neighbor host p i = l := by
  have hn : l ≠ i := fun he => hi (he ▸ hl.1)
  have he : keys host p l = keys host p i := by
    unfold keys Format.keys
    simp only [Function.comp_apply, ← hl.1, hl.2, sorted_swap]
  rw [neighbor, if_neg hi.symm]
  let t := other (keys host p) i
  obtain ⟨ht, hne⟩ := other_spec (keys host p) i
  have hti : t ≠ i := hne l he hn
  have hh : sorted (host t, p t) = sorted (host i, p i) := (Names m).serial.injective ht
  have hk : (host t = host i ∧ p t = p i) ∨ (p i = host t ∧ p t = host i) := by
    unfold sorted at hh
    split_ifs at hh <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hh <;> tauto
  rcases hk with hk | hk
  · have hn' : p l ≠ host l := by rw [hl.2, ← hl.1]; exact hi.symm
    exact (hti ((h l hn').unique ⟨hl.2.trans hk.1.symm, hk.2.trans hl.1⟩ ⟨hl.2, hl.1⟩)).elim
  · exact (h i hi).unique hk hl

theorem contacts (F : Type) [Field F] (j m : ℕ) (host : B j → B m) :
    ∃ f : (B j → B m) → B j → B j,
      Cheap F j (j + 3 * m + 1) (.vec j (.addr m)) (Perm j) f 200 ∧
      ∀ p, (∀ i, p i ≠ host i → ∃! l, p i = host l ∧ p l = host i) →
        Function.Bijective (f p) ∧ ∀ i, host (f p i) = p i := by
  refine ⟨neighbor host, ?_, fun p h => ?_⟩
  · let t := j + 3 * m + 1
    have hm : m ≤ t := by omega
    have hj : j ≤ t := by omega
    have hw : j + (Names m).width ≤ t := by simp [Names]; omega
    have a := column_width j hm
    have pair := ((Cheap.const F a a host).pair (Cheap.id F a)).zip
    have sort := pair.comp (Cheap.map _ (fun _ => cheap_sorted F hm))
    have key := sort.comp (cheap_keys (Names m) F j (k := t) (by omega))
    have peer := key.comp ((cheap_other F j _).widen hw)
    have eq := pair.comp (Cheap.map _ (fun _ => cheap_eq F hm))
    have self := Cheap.const F a (column_width j hj) id
    have pick := (((self.pair peer).zip.pair eq).zip.comp (Cheap.map _ (fun _ => (cheap_select F j).widen hj)))
    convert pick.mono (d := 200) (by decide) using 1
    funext p i
    simp [neighbor, keys]
  · have both (i : B j) : neighbor host p (neighbor host p i) = i ∧
        host (neighbor host p i) = p i := by
      by_cases he : p i = host i
      · have hi : neighbor host p i = i := if_pos he.symm
        rw [hi, hi]
        exact ⟨rfl, he.symm⟩
      · obtain ⟨l, hl, _⟩ := h i he
        have hn : p l ≠ host l := by rw [hl.2, ← hl.1]; exact Ne.symm he
        rw [reverse_eq host p h i l he hl]
        exact ⟨reverse_eq host p h l i hn ⟨hl.2, hl.1⟩, hl.1.symm⟩
    exact ⟨Function.Involutive.bijective (fun i => (both i).1), fun i => (both i).2⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Exchanging full block records across a variable host

Long names are routed only once per incident neighbor, independently
of the number of blocks carried by a record. Empty neighbor entries
name their own host. They need not be distinct.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u v n m d : ℕ} {L : Set (Table F)}
  {I : Type*} (A : Format)

abbrev Fmt.bank (m d : ℕ) (A : Format) := Format.vec m (.pair (.vec d (.addr m)) A)

namespace Fmt

def Reciprocal (x : (bank m d A).obj) := ∀ i j, (x i).1 j ≠ i →
  ∃! l, (x ((x i).1 j)).1 l = i

def gather (x : (bank m d A).obj) (i : B m) (j : B d) := (x ((x i).1 j)).2

end Fmt

private abbrev Col (m d : ℕ) := Format.vec (m + d) (.addr m)
private abbrev Vec (m d : ℕ) (A : Format) := Format.vec (m + d) A

private def targets (x : (Fmt.bank m d A).obj) (j : B (m + d)) :=
  (x (Match.rowIndex m d j).1).1 (Match.rowIndex m d j).2

private def hosts (m d : ℕ) (j : B (m + d)) := (Match.rowIndex m d j).1

private theorem reciprocal_edges (x : (Fmt.bank m d A).obj) (h : Fmt.Reciprocal A x)
    (i : B (m + d)) (hi : targets A x i ≠ hosts m d i) :
    ∃! l, targets A x i = hosts m d l ∧ targets A x l = hosts m d i := by
  let e := Match.rowIndex m d
  obtain ⟨t, ht, hu⟩ := h (e i).1 (e i).2 hi
  refine ⟨e.symm (targets A x i, t), ?_, fun j hj => ?_⟩
  · simpa only [targets, hosts, e, Equiv.apply_symm_apply, true_and] using ht
  · apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext hj.1.symm (hu _ ?_)
    change (x (targets A x i)).1 (e j).2 = (e i).1
    rw [hj.1]
    exact hj.2

private theorem packets (hu : 3 ≤ u) (f : (Col m d).obj → (Perm (m + d)).obj)
    (hf : Circuit F (Col m d) (Perm (m + d)) f n) :
    Map F u L (Fmt.bank m d A) (exchangeIn A (m + d))
      (fun x => (f (targets A x), fun j => (x (hosts m d j)).2))
      (4 * (7 * (Fmt.bank m d A).width + 2 * ((Col m d).width + (Vec m d A).width) + n)) := by
  let X := Fmt.bank m d A
  have select : Circuit F X (Col m d) (targets A) (X.width + 2 * (Col m d).width) :=
    Circuit.project (fun p => let q := Match.rowIndex m d p.1; (q.1, .inl (q.2, p.2))) (fun _ _ => rfl)
  have data : Circuit F X (Vec m d A) (fun x j => (x (hosts m d j)).2)
      (X.width + 2 * (Vec m d A).width) :=
    Circuit.project (fun p => (hosts m d p.1, .inr p.2)) (fun _ _ => rfl)
  exact (Map.circuit hu ((select.comp hf).pair data)).mono (by unfold X; omega)

def gatherCost (m d v n : ℕ) :=
  4 * n + 4 * (2 ^ (m + d) * (100 + (m + d + 3 * m + 1)) ^ 200) + 1100 * 2 ^ (m + d) * (m + d + v + 1)

theorem gather_neighbors (hu : 3 ≤ u) (ht : Access F u L (m + d) v n) (ha : A.width ≤ v)
    (X : I → (Fmt.bank m d A).obj) (hx : ∀ i, Fmt.Reciprocal A (X i)) :
    Computes F u L (Fmt.bank m d A) (.vec m (.vec d A)) X (fun i => Fmt.gather A (X i))
      (fun _ => 1) (gatherCost m d v n) := by
  obtain ⟨f, ⟨c, hf, hc⟩, he⟩ := contacts F (m + d) m (hosts m d)
  let out := Format.vec m (.vec d A)
  have post : Map F u L (exchangeOut A (m + d)) out
      (fun x i j => x ((Match.rowIndex m d).symm (i, j)))
      (4 * ((Vec m d A).width + 2 * out.width)) :=
    Map.circuit hu (Circuit.project (fun z => ((Match.rowIndex m d).symm (z.1, z.2.1), z.2.2))
      fun _ _ => rfl)
  have pre := packets (L := L) A hu f hf
  have k := pre.then_kernel (ht A ha)
  let y i j := (X i (targets A (X i) j)).2
  have relay : Computes F u L (Fmt.bank m d A) (exchangeOut A (m + d))
      X y (fun _ => 1) _ := ⟨_, k, fun i z => by
        obtain ⟨hh, hh'⟩ := he _ (reciprocal_edges A (X i) (hx i))
        have hy : (fun j => (X i (hosts m d j)).2) ∘ f (targets A (X i)) = y i :=
          funext fun j => congrArg (fun l => (X i l).2) (hh' j)
        simp only [exchange, hh, true_and, hy, eq_comm]⟩
  have h := relay.comp (Computes.of_map (x := y) post (y := fun i => Fmt.gather A (X i)) (by
    intro i; funext j l
    simp only [y, targets, Fmt.gather, Equiv.apply_symm_apply]))
  simp only [mul_one] at h
  refine h.mono ?_
  have hc' : c ≤ 2 ^ (m + d) * (100 + (m + d + 3 * m + 1)) ^ 200 :=
    (Nat.le_add_left _ _).trans hc
  have hv : 2 ^ m * A.width ≤ 2 ^ (m + d) * v :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)) ha
  have ha' := Nat.mul_le_mul_left (2 ^ (m + d)) ha
  simp only [out, Fmt.bank, Col, Vec, Format.width_vec, Format.width_pair, Format.width_addr,
    gatherCost, mul_add, ← mul_assoc, ← pow_add]
  simp only [mul_assoc]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Closed neighborhoods of a reciprocal host graph

A walk may stay put at any step. A fixed dictionary enumerates all
walk instructions. At each center keep the first occurrence of each
destination and replace every repeated occurrence by the center.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring

abbrev Rows (m d : ℕ) := Format.vec m (.vec d (.addr m))

variable {m d : ℕ} (g : B m → B d → B m)

def Reach : ℕ → B m → B m → Prop
  | 0, x, y => x = y
  | r + 1, x, y => ∃ z, (z = x ∨ ∃ i, g x i = z) ∧ Reach r z y

theorem Reach.refl (r : ℕ) (x : B m) : Reach g r x x := by
  induction r with
  | zero => rfl
  | succ r ih => exact ⟨x, Or.inl rfl, ih⟩

variable {g} {r : ℕ} {x y z : B m}

theorem Reach.tail (h : Reach g r x y) (he : z = y ∨ ∃ i, g y i = z) :
    Reach g (r + 1) x z := by
  induction r generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact ⟨z, he, rfl⟩
  | succ r ih =>
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, ih h⟩

theorem Reach.symm (h : Reach g r x y) (hg : ∀ i j, g i j ≠ i → ∃ l, g (g i j) l = i) :
    Reach g r y x := by
  induction r generalizing x with
  | zero => exact Eq.symm h
  | succ r ih =>
    obtain ⟨a, ha, h⟩ := h
    apply (ih h).tail
    by_cases he : a = x
    · exact .inl he.symm
    · obtain ⟨i, rfl⟩ := ha.resolve_left he
      exact .inr (hg _ _ he)

def Walk (d : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => Option (B d) × Walk d r

instance walkFinite (d : ℕ) : (r : ℕ) → Fintype (Walk d r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 =>
    let _ := walkFinite d r
    inferInstanceAs (Fintype (Option (B d) × Walk d r))

private def stay (d : ℕ) : (r : ℕ) → Walk d r
  | 0 => ()
  | r + 1 => (none, stay d r)

instance (d r : ℕ) : Nonempty (Walk d r) := ⟨stay d r⟩

private theorem walk_card (d r : ℕ) : Fintype.card (Walk d r) ≤ 2 ^ ((d + 1) * r) := by
  induction r with
  | zero => exact (Fintype.card_unit).le
  | succ r ih =>
    change Fintype.card (Option (B d) × Walk d r) ≤ _
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.mul_succ, pow_add,
      Nat.mul_comm (2 ^ ((d + 1) * r))]
    apply Nat.mul_le_mul _ ih
    rw [pow_succ]
    have := Nat.two_pow_pos d
    omega

private def code (d r : ℕ) : Walk d r ↪ B ((d + 1) * r) :=
  let e := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (walk_card d r))
  e.trans (Equiv.swap (e (stay d r)) 0).toEmbedding

def path (d r : ℕ) := Function.invFun (code d r)

def run (g : B m → B d → B m) : (r : ℕ) → Walk d r → B m → B m
  | 0, _, x => x
  | r + 1, w, x => run g r w.2 (w.1.elim x (g x))

theorem path_surjective (d r : ℕ) : Function.Surjective (path d r) :=
  fun w => ⟨code d r w, Function.leftInverse_invFun (code d r).injective w⟩

def walks (r : ℕ) (g : B m → B d → B m) (x : B m) (i : B ((d + 1) * r)) :=
  run g r (path d r i) x

private theorem reach_iff : Reach g r x y ↔ ∃ w, run g r w x = y := by
  induction r generalizing x with
  | zero => exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  | succ r ih =>
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨w, hw⟩ := ih.mp h
      rcases ha with rfl | ⟨i, rfl⟩
      · exact ⟨(none, w), hw⟩
      · exact ⟨(some i, w), hw⟩
    · rintro ⟨⟨_|i, w⟩, hw⟩
      · exact ⟨x, Or.inl rfl, ih.mpr ⟨w, hw⟩⟩
      · exact ⟨g x i, Or.inr ⟨i, rfl⟩, ih.mpr ⟨w, hw⟩⟩

def dedup {q : ℕ} (x : B m) (a : B q → B m) (i : B q) :=
  if groupFirst a i = i then a i else x

def expand (r : ℕ) (g : B m → B d → B m) (x : B m) : B ((d + 1) * r) → B m :=
  dedup x (fun i => run g r (path d r i) x)

theorem origin : expand r g x 0 = x := by
  have hc : code d r (stay d r) = 0 := Equiv.swap_apply_left _ _
  have he : path d r 0 = stay d r := by
    rw [← hc]
    exact Function.leftInverse_invFun (code d r).injective _
  have hx (n : ℕ) : run g n (stay d n) x = x := by
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  simp only [expand, dedup, he, hx, ite_self]

theorem mem : (∃ i, expand r g x i = y) ↔ Reach g r x y := by
  let a i := run g r (path d r i) x
  constructor
  · rintro ⟨i, rfl⟩
    unfold expand dedup
    split
    · exact reach_iff.mpr ⟨_, rfl⟩
    · exact Reach.refl _ _ _
  · intro h
    obtain ⟨w, hw⟩ := reach_iff.mp h
    let i := code d r w
    have hi : a i = y := by
      unfold a path i
      rw [Function.leftInverse_invFun (code d r).injective]
      exact hw
    let j := groupFirst a i
    have hj : a j = a i := (first_spec a i).1
    have hfix : groupFirst a j = j := le_antisymm ((first_spec a j).2 j rfl)
      ((first_spec a i).2 _ ((first_spec a j).1.trans hj))
    exact ⟨j, (if_pos hfix).trans (hj.trans hi)⟩

theorem unique {i j : B ((d + 1) * r)} (hi : expand r g x i = y) (hj : expand r g x j = y)
    (hy : y ≠ x) : i = j := by
  let a i := run g r (path d r i) x
  have least (t : B ((d + 1) * r)) (ht : expand r g x t = y) :
      a t = y ∧ ∀ v, a v = y → t ≤ v := by
    change (if groupFirst a t = t then a t else x) = y at ht
    split at ht
    next h => exact ⟨ht, fun v hv => h ▸ (first_spec a t).2 v (hv.trans ht.symm)⟩
    next => exact (hy ht.symm).elim
  exact le_antisymm ((least i hi).2 j (least j hj).1) ((least j hj).2 i (least i hi).1)

theorem reciprocal {A D : Format} {a : (Fmt.bank m d A).obj} (ha : Fmt.Reciprocal A a)
    (r : ℕ) (b : B m → D.obj) :
    Fmt.Reciprocal D (fun i => (expand r (fun j => (a j).1) i, b i)) := by
  intro i j h
  let g k := (a k).1
  have he : Reach g r i (expand r g i j) := mem.mp ⟨j, rfl⟩
  obtain ⟨l, hl⟩ := mem.mpr (he.symm fun i j h => (ha i j h).exists)
  exact ⟨l, hl, fun k hk => unique hk hl (Ne.symm h)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Assembly.AppendAddress -/

section
/-! # An exact binary reduction with one additional carry bit per level -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Finset

def total (h k : ℕ) (x : B h → B k) : B (k + h) :=
  ⟨∑ i, (x i).val, by
    have H := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => (x i).isLt)
    simpa [pow_add, mul_comm] using H⟩

private def plus (k : ℕ) (x : B k × B k) : B (k + 1) :=
  ⟨x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; rw [pow_succ]; omega⟩

variable (F : Type) [Field F]

private theorem plus_net (k : ℕ) :
    Circuit F (.pair (.addr k) (.addr k)) (.addr (k + 1)) (plus k) (20000 * (k + 2)) := by
  have t := numeric_extend F k
  have s := (t.par t).comp (numeric_add F (k + 1))
  convert s.mono (n := 20000 * (k + 2)) (by omega) using 1
  funext x
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (plus k x).isLt).symm

private def pairs (h k : ℕ) (x : B (h + 1) → B k) (i : B h) :=
  (x (halves h (.inl i)), x (halves h (.inr i)))

private theorem total_net (h k n : ℕ) (hn : n = k + h) :
    ∃ f : (B h → B k) → B n,
      Circuit F (.vec h (.addr k)) (.addr n) f (2 ^ h * 50000 * (k + 3)) ∧
      ∀ x, (f x).val = ∑ i, (x i).val := by
  induction h generalizing k with
  | zero =>
    simp only [add_zero] at hn
    subst n
    have t := Circuit.project (F := F) (A := .vec 0 (.addr k)) (D := .addr k)
      (f := fun x => x 0) (fun i => (0, i)) (fun _ _ => rfl)
    refine ⟨_, t.mono (by simp; omega), fun x => ?_⟩
    exact (Fin.sum_univ_one (fun i => (x i).val)).symm
  | succ h ih =>
    obtain ⟨f, hf, he⟩ := ih (k + 1) (by omega)
    have t := Circuit.project (F := F) (A := .vec (h + 1) (.addr k))
      (D := .vec h (.pair (.addr k) (.addr k))) (f := pairs h k)
      (fun p => p.2.elim (fun j => (halves h (.inl p.1), j)) (fun j => (halves h (.inr p.1), j)))
      (by rintro x ⟨i, j|j⟩ <;> rfl)
    have s := Circuit.map (A := .pair (.addr k) (.addr k)) (D := .addr (k + 1))
      (fun _ : B h => plus k) (fun _ => plus_net F k)
    refine ⟨_, ((t.comp s).comp hf).mono ?_, fun x => ?_⟩
    · simp only [Format.width_vec, Format.width_pair, Format.width_addr, pow_succ]
      ring_nf
      omega
    · simp only [Function.comp_apply, he, pairs, plus, sum_add_distrib]
      rw [← (halves h).sum_comp (fun i => (x i).val), Fintype.sum_sum_type]

/-- The cost grows linearly with the number of entries for fixed input width. -/
theorem cheap_total (h k : ℕ) :
    Cheap F h k (.vec h (.addr k)) (.addr (k + h)) (total h k) 5 := by
  obtain ⟨f, hf, he⟩ := total_net F h k (k + h) rfl
  have eq : f = total h k := funext fun x => Fin.ext (he x)
  rw [eq] at hf
  refine ⟨_, hf, ?_⟩
  simp only [Format.width_vec, Format.width_addr]
  have hpow : h < 2 ^ h := Nat.lt_pow_self (by decide)
  have hk : k ≤ 2 ^ h * k := Nat.le_mul_of_pos_left _ (by positivity)
  ring_nf at hk ⊢
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Electing a common choice from local scores

Rows have short scores even when the number of rows is large.
Accumulate each column along a carry tree before comparing the totals.
Sort with a deterministic tie break by candidate number.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Finset
open scoped Classical

variable {h k d : ℕ}

def rankAt (i : B k) (x : B k → B d) := permutation x (fun _ => true) i

theorem rankAt_le (x : B k → B d) (i j : B k) (hij : i ≤ j) :
    x (rankAt i x) ≤ x (rankAt j x) := by
  have he := Tuple.monotone_sort (fun j => toLex (false, toLex (x j, j))) hij
  change toLex (false, toLex (x (rankAt i x), rankAt i x)) ≤
    toLex (false, toLex (x (rankAt j x), rankAt j x)) at he
  rw [Prod.Lex.toLex_le_toLex] at he
  rcases he with hh | ⟨_, hh⟩
  · exact (lt_irrefl _ hh).elim
  · rw [Prod.Lex.toLex_le_toLex] at hh
    exact hh.elim (fun h => h.le) (fun h => h.1.le)

def elect (i : B k) (x : B k → B h → B d) := rankAt i (fun j => total h d (x j))

theorem elect_min (x : B k → B h → B d) (j : B k) :
    (∑ v, (x (elect ⊥ x) v).val) ≤ ∑ v, (x j v).val := by
  let y i := total h d (x i)
  have hx := rankAt_le y _ ((permutation y (fun _ => true)).symm j) bot_le
  rw [show rankAt _ y = j from (permutation y _).apply_symm_apply j] at hx
  exact hx

theorem elect_max (x : B k → B h → B d) (j : B k) :
    (∑ v, (x j v).val) ≤ ∑ v, (x (elect ⊤ x) v).val := by
  let y i := total h d (x i)
  have hx := rankAt_le y ((permutation y (fun _ => true)).symm j) _ le_top
  rw [show rankAt _ y = j from (permutation y _).apply_symm_apply j] at hx
  exact hx

variable (F : Type) [Field F]

private theorem cheap_rankAt (k d : ℕ) (i : B k) :
    Cheap F k (k + d) (.vec k (.addr d)) (.addr k) (rankAt i) 42 := by
  have addr (m : ℕ) (hm : m ≤ k + d) :
      (Format.vec k (.addr m)).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]
    gcongr
    omega
  have hv := addr d (by omega)
  have hf : (Format.vec k .bit).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have ho : (Format.addr k).width ≤ 2 ^ k * (100 + (k + d)) ^ 1 := by
    rw [Format.width_addr, pow_one]
    exact le_trans (by omega : k ≤ 100 + (k + d)) (Nat.le_mul_of_pos_left _ (by positivity))
  have flags := (Cheap.id F hv).pair (Cheap.const F hv hf (fun _ => true))
  have get := Cheap.project F (A := .vec k (.addr k)) (D := .addr k) (f := fun x => x i) (addr k (by omega)) ho (fun j => (i, j))
    (fun _ _ => rfl)
  exact (flags.comp (cheap_permutation F k d)).comp get

/-- The polynomial in the host address length is incurred just once per
candidate. Per host and candidate the cost only depends on the score width. -/
theorem election (h k d : ℕ) (i : B k) :
    Circuit F (.vec k (.vec h (.addr d))) (.addr k) (elect i)
      (2 ^ k * (2 ^ h * (100 + d) ^ 5 + (100 + (k + (d + h))) ^ 42)) := by
  obtain ⟨m, hm, hm'⟩ := cheap_total F h d
  obtain ⟨n, hn, hn'⟩ := cheap_rankAt F k (d + h) i
  have net := Circuit.map (A := .vec h (.addr d)) (D := .addr (d + h)) (fun _ : B k => total h d)
    (fun _ => hm)
  refine (net.comp hn).mono ?_
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Applying a common weighted table at each occurrence

Carry the graph once per host. A product of the local weights both
rejects invalid choices and withdraws any prescribed scalar factors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {A D : Format} {u m d h : ℕ} {L : Set (Table F)}

def Fmt.zip (x : (Fmt.rows m d h A).obj × (Format.vec m (.vec h D)).obj) :
    (Fmt.rows m d h (.pair A D)).obj := fun i => ((x.1 i).1, fun j => ((x.1 i).2 j, x.2 i j))

theorem map_zip (hu : 3 ≤ u) :
    Map F u L (.pair (Fmt.rows m d h A) (.vec m (.vec h D))) (Fmt.rows m d h (.pair A D))
      Fmt.zip (12 * (Fmt.rows m d h (.pair A D)).width) := by
  let X := Format.pair (Fmt.rows m d h A) (.vec m (.vec h D))
  let Y := Fmt.rows m d h (.pair A D)
  let pin : Y.pins → X.pins
    | (i, .inl j) => .inl (i, .inl j)
    | (i, .inr (j, .inl k)) => .inl (i, .inr (j, k))
    | (i, .inr (j, .inr k)) => .inr (i, j, k)
  have hp : Circuit F X Y Fmt.zip (X.width + 2 * Y.width) :=
    Circuit.project pin (by rintro x ⟨i, j|⟨j, k|k⟩⟩ <;> rfl)
  have hw : X.width = Y.width := by simp [X, Y, Fmt.rows, mul_add, add_assoc]
  exact (Map.circuit hu hp).mono (by change _ ≤ 12 * Y.width; omega)

variable (f : A.obj → D.obj) (g : A.obj → F)

def Fmt.update (x : (Fmt.rows m d h A).obj) : (Fmt.rows m d h D).obj :=
  fun i => ((x i).1, fun j => f ((x i).2 j))

def Fmt.weight (x : (Fmt.rows m d h A).obj) := ∏ i, ∏ j, g ((x i).2 j)

def updateCost (m d h : ℕ) (A D : Format) := 2 ^ m * (4 * (2 ^ d * m) + 2 ^ h * (1 + A.width + D.width))

def weightTable := lookup F A D (fun x y => if f x = y then g x else 0)

theorem update (hu : 3 ≤ u) (hw : A.width + D.width ≤ u) (hg : weightTable f g ∈ L) :
    Action F u L (Fmt.rows m d h A) (Fmt.rows m d h D) (Fmt.update f) (Fmt.weight g)
      (updateCost m d h A D) := by
  have hk : Action F u L A D f g (1 + A.width + D.width) := Kernel.lookup hw hg
  let P := Format.vec d (.addr m)
  have hP := Action.of_map (Map.circuit (L := L) hu (Circuit.id F P))
  have hb := Action.vec _ _ (fun _ : B h => hk)
  have hr := Action.vec _ _ (fun _ : B m => hP.par hb)
  have hp : P.width = 2 ^ d * m := by simp [P]
  simp only [one_mul, hp] at hr
  exact hr

theorem computes_update (hu : 3 ≤ u) (hw : A.width + D.width ≤ u) (hg : weightTable f g ∈ L)
    (x : I → (Fmt.rows m d h A).obj) :
    Computes F u L (Fmt.rows m d h A) (Fmt.rows m d h D) x
      (Fmt.update f ∘ x) (Fmt.weight g ∘ x) (updateCost m d h A D) :=
  Computes.of_action (update f g hu hw hg) (fun _ => rfl) (fun _ => rfl)

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Computing a layout from the selected profile tags

Each row presents an activity bit and a short selector. Inactive rows
contribute zero. The comparison is global, but the cost per row depends
only on the size of the profile dictionary.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Side

open Coloring Finset
open scoped Classical

abbrev Entry (a : ℕ) := Format.pair .bit (.addr a)
abbrev Input (n a : ℕ) := Format.vec n (Entry a)

variable {a n t : ℕ} (profile : B a → Fin 8 → ℕ)

def value (col : Bool) (q : (Entry a).obj) :=
  if q.1 then Packing.profileScore col (profile q.2) else 0

def pick (x : (Input n a).obj) : Bool :=
  decide ((∑ i, value profile true (x i)) < ∑ i, value profile false (x i))

/-- Any order and padding of the selected profiles give the same decision. -/
theorem pick_eq_side {I : Type} [Fintype I] (f : I → Fin 8 → ℕ)
    (x : (Input n a).obj) (row : I ↪ B n)
    (active : ∀ i, (x i).1 = true ↔ i ∈ Set.range row)
    (code : ∀ e, profile (x (row e)).2 = f e) :
    pick profile x = Packing.side f := by
  have score (c : Bool) : ∑ i, value profile c (x i) = ∑ e, Packing.profileScore c (f e) := by
    unfold value
    rw [← sum_filter]
    have rows : (univ.filter fun i => (x i).1 = true) = univ.image row := by
      ext i
      simp only [mem_filter_univ, active, mem_image, mem_univ, true_and, Set.mem_range]
    rw [rows, sum_image row.injective.injOn]
    simp only [code]
  simp only [pick, Packing.side, score]

private theorem value_bound (hc : ∀ p, ∑ j, profile p j < 2 ^ t)
    (c : Bool) (q : (Entry a).obj) : value profile c q < 2 ^ t := by
  have he := Packing.score_sum (profile q.2)
  have ht := hc q.2
  unfold value
  split_ifs
  · cases c <;> omega
  · exact Nat.two_pow_pos _

private theorem cheap_row (F : Type) [Field F] (ha : 2 ^ a ≤ t) (f : (Entry a).obj → B t) :
    Cheap F 0 t (Entry a) (.addr t) f 3 := by
  have h : Install.Depends ((Format.addr t).code ∘ f ∘ (Entry a).code.symm) (1 + a) := by
    intro i
    refine ⟨univ, ?_, fun x y he => ?_⟩
    · change (Entry a).width ≤ _
      simp [Entry]
    · rw [funext (fun j => he j (mem_univ _))]
  refine ⟨_, h.bnet F, ?_⟩
  change (Entry a).width + (Format.addr t).width +
    ((Entry a).width + Install.localCost (1 + a) * (Format.addr t).width) ≤ _
  have hat : a ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans ha
  have hp : Install.localCost (1 + a) ≤ 2 * (1 + t) + 32 * t := by
    unfold Install.localCost
    rw [show 1 + a + 1 = a + 1 + 1 by omega, pow_succ, pow_succ]
    omega
  have hs := Nat.mul_le_mul_right t hp
  simp only [Entry, Format.width_pair, Format.width_addr, pow_zero, one_mul]
  rw [Format.width_bit]
  ring_nf at hs ⊢
  omega

private theorem cheap_lt (F : Type) [Field F] (n t : ℕ) :
    Cheap F n t (.pair (.addr (t + n)) (.addr (t + n))) .bit (fun x => decide (x.1 < x.2)) 4 := by
  refine ⟨_, numeric_lt F _, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  have hn := Nat.lt_pow_self (n := n) (by decide : 1 < 2)
  have ht := Nat.le_mul_of_pos_left t (Nat.two_pow_pos n)
  rw [Format.width_bit]
  ring_nf at ht ⊢
  omega

theorem cheap_pick (F : Type) [Field F] (n t : ℕ) (ha : 2 ^ a ≤ t)
    (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Cheap F n t (Input n a) .bit (pick profile) 8 := by
  let score c q : B t := ⟨value profile c q, value_bound profile hc c q⟩
  have sum (c : Bool) : Cheap F n t (Input n a) (.addr (t + n))
      (fun x => total n t (fun i => score c (x i))) 6 :=
    (Cheap.map (A := Entry a) (D := .addr t) (h := n) (fun _ => score c)
      (fun _ => cheap_row F ha (score c))).comp (cheap_total F n t)
  exact ((sum true).pair (sum false)).comp (cheap_lt F n t)

theorem map_pick (F : Type) [Field F] {u : ℕ} (hu : 3 ≤ u) (L : Set (Table F))
    (n t : ℕ) (ha : 2 ^ a ≤ t) (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Map F u L (Input n a) .bit (pick profile) (4 * (2 ^ n * (100 + t) ^ 8)) := by
  obtain ⟨m, hm, hbound⟩ := cheap_pick profile F n t ha hc
  exact (Map.circuit hu hm).mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Side
end

/-!
# Computing the global layout from short local records

At each host, pair the mask with one selector per row. Inactive
positions can contain arbitrary data and are normalized to zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Side

open Coloring

abbrev Tagged (d h e k ℓ a : ℕ) := Format.pair (Match.Input d h e k ℓ) (.vec (h + e) (.addr a))

variable {m d h e k ℓ n a t : ℕ}

def clean (x : (Entry a).obj) : (Entry a).obj := (x.1, if x.1 then x.2 else 0)

def collect (x : (Tagged d h e k ℓ a).obj) : (Input (h + e) a).obj :=
  fun i => clean ((Match.rows x.1).control.1 i, x.2 i)

def extract (x : B m → (Tagged d h e k ℓ a).obj) : (Input (m + (h + e)) a).obj :=
  fun i => collect (x (Match.rowIndex m (h + e) i).1) (Match.rowIndex m (h + e) i).2

variable (F : Type) [Field F]

private theorem cheap_clean (ha : a ≤ t) : Cheap F 0 t (Entry a) (Entry a) clean 10 := by
  have hw : (Entry a).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]
    simp only [pow_zero, one_mul, pow_one]; omega
  have hv : (Format.addr a).width ≤ 2 ^ 0 * (100 + t) ^ 1 := by
    rw [Format.width_addr]; simp only [pow_zero, one_mul, pow_one]; omega
  have x := Cheap.id F hw
  have z := Cheap.const F hw hv (0 : B a)
  have y := ((x.snd.pair z).pair x.fst).comp ((cheap_select F a).widen ha)
  exact (x.fst.pair y).mono (by decide)

private theorem cheap_tag {A D V : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F n t A D f c) (hv : V.width ≤ 2 ^ n * (100 + t)) :
    Cheap F n t (.pair A V) (.pair D V) (fun x => (f x.1, x.2)) (c + 2) := by
  obtain ⟨p, hp, hb⟩ := hf.mono (d := c + 1) (by omega)
  have hh : V.width ≤ 2 ^ n * (100 + t) ^ (c + 1) := by
    apply hv.trans
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨_, hp.par (Circuit.id F V), ?_⟩
  rw [Format.width_pair, Format.width_pair]
  have ht : 4 * (2 ^ n * (100 + t) ^ (c + 1)) ≤ 2 ^ n * (100 + t) ^ (c + 2) := by
    rw [mul_comm 4, show c + 2 = (c + 1) + 1 by omega, pow_succ (100 + t) (c + 1), ← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem cheap_collect (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : a ≤ t) :
    Cheap F (h + e) t (Tagged d h e k ℓ a) (Input (h + e) a) collect 156 := by
  have mask := (Match.cheap_match F d h e k ℓ t ht hk hd).fst
  have hv : (Format.vec (h + e) (.addr a)).width ≤ 2 ^ (h + e) * (100 + t) := by
    rw [Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ (by omega)
  have tag := (cheap_tag F mask hv).zip
  exact (tag.comp (Cheap.map (A := Entry a) (D := Entry a) (h := h + e)
    (fun _ => clean) (fun _ => cheap_clean F ha))).mono (by decide)

private theorem batch {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F n t A D f c) :
    Cheap F (m + n) t (.vec m A) (.vec m D) (fun x i => f (x i)) c := by
  obtain ⟨p, hp, hb⟩ := hf
  refine ⟨_, Circuit.map _ (fun _ : B m => hp), ?_⟩
  simpa only [Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ m) hb

private theorem flatten (A : Format) (hw : A.width ≤ 100 + t) :
    Cheap F (m + n) t (.vec m (.vec n A)) (.vec (m + n) A)
      (fun x i => x (Match.rowIndex m n i).1 (Match.rowIndex m n i).2) 2 := by
  have hb : (Format.vec (m + n) A).width ≤ 2 ^ (m + n) * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]
    exact Nat.mul_le_mul_left _ hw
  have he : (Format.vec m (.vec n A)).width = (Format.vec (m + n) A).width := by
    simp only [Format.width_vec, pow_add, mul_assoc]
  exact Cheap.project F (he.le.trans hb) hb
    (fun i => ((Match.rowIndex m n i.1).1, (Match.rowIndex m n i.1).2, i.2)) (fun _ _ => rfl)

theorem cheap_extract (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : a ≤ t) :
    Cheap F (m + (h + e)) t (.vec m (Tagged d h e k ℓ a)) (Input (m + (h + e)) a) extract 157 := by
  have hw : (Entry a).width ≤ 100 + t := by
    rw [Format.width_pair, Format.width_bit, Format.width_addr]
    omega
  exact ((batch F (m := m) (cheap_collect F ht hk hd ha)).comp
    (flatten F (Entry a) (m := m) (n := h + e) hw)).mono (by decide)

theorem map_layout {u : ℕ} (hu : 3 ≤ u) (L : Set (Table F)) (profile : B a → Fin 8 → ℕ)
    (ht : Rows.overhead (h + e) (Match.Labels h ℓ d).width ≤ t)
    (hk : k ≤ t) (hd : 2 ^ d ≤ t) (ha : 2 ^ a ≤ t) (hc : ∀ p, ∑ j, profile p j < 2 ^ t) :
    Map F u L (.vec m (Tagged d h e k ℓ a)) .bit (pick profile ∘ extract)
      (4 * (2 ^ (m + (h + e)) * (100 + t) ^ 158)) := by
  have hat : a ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans ha
  obtain ⟨s, hs, hb⟩ := (cheap_extract F (m := m) ht hk hd hat).comp
    (cheap_pick profile F _ t ha hc)
  exact (Map.circuit hu hs).mono (Nat.mul_le_mul_left 4 ((Nat.le_add_left _ _).trans hb))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Side
end

section
/-! # Selecting one marked stub at each block -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring
variable {h e t : ℕ}

private abbrev orderMask (x : B e → Bool) := permutation (fun _ => (0 : B 0)) x

def pick (x : B e → Bool) := orderMask x 0

theorem pick_marked (x : B e → Bool) (h : ∃ i, x i = true) : x (pick x) = true := by
  obtain ⟨i, hi⟩ := h
  let σ := orderMask x
  have he := Tuple.monotone_sort (fun j => toLex (!x j, toLex ((0 : B 0), j)))
    (show 0 ≤ σ.symm i from bot_le)
  change toLex (!x (σ 0), toLex ((0 : B 0), σ 0)) ≤
    toLex (!x (σ (σ.symm i)), toLex ((0 : B 0), σ (σ.symm i))) at he
  rw [Equiv.apply_symm_apply, hi, Prod.Lex.toLex_le_toLex] at he
  change x (σ 0) = true
  cases h : x (σ 0) <;> simp [h] at he ⊢
  exact absurd he (by decide)

variable (F : Type) [Field F]

private theorem bit_width (h t : ℕ) : (Format.vec h .bit).width ≤ 2 ^ h * (100 + t) ^ 1 := by
  rw [Format.width_vec, Format.width_bit, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem cheap_orderMask (he : e ≤ t) :
    Cheap F e t (.vec e .bit) (Perm e) (fun x => ⇑(orderMask x)) 42 := by
  have hw := bit_width e t
  have hk := column_width e (Nat.zero_le t)
  have flags := (Cheap.const F hw hk (fun _ => 0)).pair (Cheap.id F hw)
  exact (flags.comp ((cheap_permutation F e 0).widen he)).mono (by decide)

private theorem cheap_pick (he : e ≤ t) (A : Format) (ha : A.width ≤ t) :
    Cheap F e t (.pair (.vec e .bit) (.vec e A)) A (fun x => x.2 (pick x.1)) 47 := by
  have hv : (Format.vec e A).width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_vec, pow_one]; exact Nat.mul_le_mul_left _ (by omega)
  have hw : (Format.pair (.vec e .bit) (.vec e A)).width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_pair, Format.width_vec, Format.width_bit, Format.width_vec, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₀ : A.width ≤ 2 ^ e * (100 + t) ^ 1 := by
    rw [Format.width_vec] at hv
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hv
  have head : Cheap F e t (.vec e A) A (fun x => x 0) 2 :=
    Cheap.project F hv h₀ (fun i => (0, i)) (fun _ _ => rfl)
  have x := Cheap.id F hw
  have gather := (x.snd.pair (x.fst.comp (cheap_orderMask F he))).comp (Cheap.lookup F e t A he ha)
  exact (gather.comp head).mono (by decide)

private theorem copies {A D : Format} {f : A.obj → D.obj} {n : ℕ}
    (hf : Cheap F e t A D f n) (h : ℕ) :
    Cheap F (h + e) t (.vec h A) (.vec h D) (fun x i => f (x i)) n := by
  obtain ⟨m, hm, hb⟩ := hf
  refine ⟨_, Circuit.map (fun _ => f) (fun _ => hm), ?_⟩
  simpa only [Format.width_vec, ← mul_add, pow_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ h) hb

noncomputable def sampleRow (x : B (h + e) → Bool) (i : B h) :=
  (rowIndex h e).symm (i, pick (fun j => x ((rowIndex h e).symm (i, j))))

theorem sampleRow_block (x : B (h + e) → Bool) (i : B h) : (rowIndex h e (sampleRow x i)).1 = i := by
  simp [sampleRow]

theorem sampleRow_marked (x : B (h + e) → Bool) {i : B (h + e)} (hi : x i = true) :
    x (sampleRow x (rowIndex h e i).1) = true := by
  unfold sampleRow
  apply pick_marked (fun j => x ((rowIndex h e).symm ((rowIndex h e i).1, j)))
  exact ⟨(rowIndex h e i).2, by simpa using hi⟩

theorem cheap_sample (he : e ≤ t) (A : Format) (ha : A.width ≤ t) :
    Cheap F (h + e) t (.pair (.vec (h + e) .bit) (.vec (h + e) A)) (.vec h A)
      (fun x i => x.2 (sampleRow x.1 i)) 48 := by
  let L := Format.pair (.vec (h + e) .bit) (.vec (h + e) A)
  let R := Format.vec h (.pair (.vec e .bit) (.vec e A))
  have hl : L.width ≤ 2 ^ (h + e) * (100 + t) ^ 1 := by
    unfold L
    rw [Format.width_pair, Format.width_vec, Format.width_vec, Format.width_bit, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr : R.width ≤ 2 ^ (h + e) * (100 + t) ^ 1 := by
    refine le_trans ?_ hl
    simp only [L, R, Format.width_vec, Format.width_pair, pow_add, mul_add, mul_assoc]
    exact le_rfl
  have prep : Cheap F (h + e) t L R (fun x i =>
      (fun j => x.1 ((rowIndex h e).symm (i, j)), fun j => x.2 ((rowIndex h e).symm (i, j)))) 2 := by
    apply Cheap.project F hl hr (fun p => Sum.elim
      (fun q => .inl ((rowIndex h e).symm (p.1, q.1), q.2))
      (fun q => .inr ((rowIndex h e).symm (p.1, q.1), q.2)) p.2)
    rintro x ⟨i, j|j⟩ <;> rfl
  exact (prep.comp (copies F (cheap_pick F he A ha) h)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

section
/-! # Concatenating the high and low parts of a row address -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match

open Coloring Control Transcript.Messages

private theorem append_value (a b : ℕ) (x : Val (word a)) (y : Val (word b)) :
    Lookup.value (a + b) (appendWord a b y x) = Lookup.value b y + 2 ^ b * Lookup.value a x := by
  induction b with
  | zero => simp [appendWord, Lookup.value]
  | succ b ih =>
    change y.1.toNat + 2 * Lookup.value (a + b) (appendWord a b y.2 x) =
      y.1.toNat + 2 * Lookup.value b y.2 + 2 ^ (b + 1) * Lookup.value a x
    rw [ih]
    ring

private theorem append_wire (a b : ℕ) :
    Rewire (.pair (word b) (word a)) (word (a + b)) (fun x => appendWord a b x.1 x.2) := by
  induction b with
  | zero => exact (Rewire.swap _ _).comp (.unit _)
  | succ b ih => exact (Rewire.assoc _ _ _).comp ((Rewire.id .bit).par ih)

theorem append_address (F : Type) [Field F] (a b : ℕ) :
    Circuit F (.pair (.addr a) (.addr b)) (.addr (a + b)) (rowIndex a b).symm (a + b) := by
  have h := (DNet.id F (word (a + b))).pre ((Rewire.swap _ _).comp (append_wire a b))
  rw [wd_word] at h
  refine Circuit.of_dnet (.refl _) (.refl _) h (fun x => ?_)
  simp only [Equiv.coe_refl, Function.comp_id]
  have he : (Format.pair (.addr a) (.addr b)).code.symm (bits (.pair (word a) (word b)) x) =
      (index a x.1, index b x.2) := Prod.ext (decode_addr a x.1) (decode_addr b x.2)
  rw [he, ← code_addr]
  congr 1
  exact Fin.ext (append_value a b x.1 x.2)

/-- Each bit of the concatenation is a fixed bit of one input address. -/
theorem append_pin (a b : ℕ) (i : slots (word (a + b))) :
    ∃ k : slots (word a) ⊕ slots (word b), ∀ x y,
      (Format.addr (a + b)).code ((rowIndex a b).symm (x, y)) i =
        Sum.elim ((Format.addr a).code x) ((Format.addr b).code y) k := by
  obtain ⟨e, he⟩ := ((Rewire.swap _ _).comp (append_wire a b)).reindex_exists
  refine ⟨e i, fun x y => ?_⟩
  obtain ⟨r, rfl⟩ := (index a).surjective x
  obtain ⟨s, rfl⟩ := (index b).surjective y
  have hp : index (a + b) (appendWord a b s r) = (rowIndex a b).symm (index a r, index b s) :=
    Fin.ext (append_value a b r s)
  rw [← hp, code_addr, code_addr, code_addr,
    show appendWord a b s r = reindex e (r, s) from congrFun he (r, s), bits_reindex]
  cases e i <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-!
# Simultaneous expansion of host neighborhoods

For one fixed walk use one batched indirect read per step. Add the
costs before estimating the degree, so the exponent of the overhead
is independent of the walk length.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring

variable (F : Type) [Field F] {m d q t : ℕ}

theorem width (hm : m ≤ t) (hd : 2 ^ d ≤ t) :
    (Rows m d).width ≤ 2 ^ m * (100 + t) ^ 2 := by
  simp only [Rows, Format.width_vec, Format.width_addr]
  apply Nat.mul_le_mul_left
  nlinarith only [Nat.mul_le_mul hd hm]

private theorem perm_width (hm : m ≤ t) :
    (Perm m).width ≤ 2 ^ m * (100 + t) ^ 2 := by
  simp only [Perm, Format.width_vec, Format.width_addr]
  apply Nat.mul_le_mul_left
  nlinarith

theorem column (hm : m ≤ t) (hd : 2 ^ d ≤ t) (i : B d) :
    Cheap F m t (Rows m d) (Perm m) (fun g x => g x i) 3 := by
  exact Cheap.project F (width hm hd) (perm_width hm) (fun z => (z.1, i, z.2)) fun _ _ => rfl

private theorem walk_cost (hm : m ≤ t) (hd : 2 ^ d ≤ t) (r : ℕ) (hr : r ≤ t) (w : Walk d r) :
    Cheap F m t (Rows m d) (Perm m) (fun g => run g r w) 10 := by
  let c := 2 ^ m * (100 + t) ^ 8
  have col (i : B d) : Cheap F m t (Rows m d) (Perm m) (fun g x => g x i) 8 :=
    (column F hm hd i).mono (by decide)
  obtain ⟨_, _, hc⟩ := col 0
  have hw : (Rows m d).width + (Perm m).width ≤ c := by unfold c; omega
  have bound {A D : Format} {f : A.obj → D.obj} (k : Cheap F m t A D f 8) :
      Circuit F A D f c := by
    obtain ⟨_, hk, hc⟩ := k
    exact hk.mono (by unfold c; omega)
  have get := bound (Cheap.lookup F m t (.addr m) hm (by simpa))
  have aux (a : ℕ) (l : Walk d a) :
      Circuit F (Rows m d) (Perm m) (fun g => run g a l) ((1 + 7 * a) * c) := by
    induction a with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, Nat.one_mul]
      exact bound ((Cheap.const F (width hm hd) (perm_width hm) id).mono (by decide))
    | succ a ih =>
      obtain ⟨_|i, l⟩ := l
      · exact (ih l).mono (by gcongr; omega)
      · refine (((ih l).pair (bound (col i))).comp get).mono ?_
        rw [show (1 + 7 * (a + 1)) * c = (1 + 7 * a) * c + 7 * c by ring]
        omega
  refine ⟨_, aux r w, ?_⟩
  calc
    _ ≤ c + (1 + 7 * r) * c := Nat.add_le_add_right hw _
    _ = c * (2 + 7 * r) := by ring
    _ ≤ c * (100 + t) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by unfold c; rw [mul_assoc, ← pow_add]

private theorem dedup_cheap (ht : q + m ≤ t) (hq : 2 ^ q ≤ t) (x : B m) :
    Cheap F 0 t (Column q m) (Column q m) (dedup x) 120 := by
  have hm : m ≤ t := by omega
  have hj : q ≤ t := by omega
  have a := column_width q hm
  have b := column_width q hj
  have first := (cheap_first F q m).widen ht
  have mask := (first.pair (Cheap.const F a b id)).zip.comp
    (Cheap.map _ (fun _ => cheap_eq F hj))
  have pair := ((Cheap.id F a).pair (Cheap.const F a a (fun _ => x))).zip
  have pick := (pair.pair mask).zip.comp (Cheap.map _ (fun _ => (cheap_select F m).widen hm))
  have h : Cheap F q t (Column q m) (Column q m) (dedup x) 119 := by
    convert pick.mono (d := 119) (by decide) using 1
    funext a i
    simp [dedup]
  obtain ⟨s, hs, hc⟩ := h
  refine ⟨s, hs, hc.trans ?_⟩
  rw [pow_zero, one_mul, show (100 + t) ^ 120 = (100 + t) * (100 + t) ^ 119 from pow_succ' _ _]
  exact Nat.mul_le_mul_right _ (by omega)

theorem cheap_walks (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Rows m ((d + 1) * r)) (walks r) 20 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have ht : q + m ≤ t := by have := Nat.lt_pow_self (n := q) (by decide : 1 < 2); omega
  have hr' : r ≤ t := (Nat.le_mul_of_pos_left r (by omega : 0 < d + 1)).trans (by omega)
  have all := Cheap.share _ (fun i => walk_cost F hm hd r hr' (path d r i)) hq
  have a : (Format.vec q (Perm m)).width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simpa only [Rows, Perm, Format.width_vec, mul_left_comm (2 ^ q)] using width hm hq
  have transpose : Cheap F m t (.vec q (Perm m)) (Rows m q) (fun g i j => g j i) 3 :=
    Cheap.project F a (width hm hq) (fun z => (z.2.1, z.1, z.2.2)) fun _ _ => rfl
  exact (all.comp transpose).mono (by decide)

theorem cheap (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Rows m ((d + 1) * r)) (expand r) 200 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have ht : q + m ≤ t := by have := Nat.lt_pow_self (n := q) (by decide : 1 < 2); omega
  exact ((cheap_walks F m d r hr).comp (Cheap.map _ (dedup_cheap F ht hq))).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

/-!
# Neighborhood expansion without replicating long names at each block
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

variable {F : Type} [Field F] {I : Type*} {A : Format} {u m d h v n : ℕ}
  {L : Set (Table F)} (r : ℕ)

local notation "q" => ((d + 1) * r)
local notation "Data" => (Format.vec h A)
local notation "Old" => (Fmt.rows m d h A)
local notation "New" => (Fmt.rows m d h (Format.vec q A))
local notation "Names" => (Neighborhood.Rows m d)
local notation "Bank" => (Fmt.bank m q Data)
local notation "Views" => (Format.vec m (Format.vec q Data))

def Fmt.expand (x : (Old).obj) : (New).obj :=
  fun i => ((x i).1, fun b j => (x (Neighborhood.expand r (fun k => (x k).1) i j)).2 b)

private def rebank (x : (Old).obj) : (Bank).obj :=
  fun i => (Neighborhood.expand r (fun k => (x k).1) i, (x i).2)

private theorem prepare (hr : 0 < r) :
    Circuit F Old (.pair Names Bank) (fun x => (fun i => (x i).1, rebank r x))
      (40 * ((Old).width + 2 ^ m * (100 + (m + 2 ^ q)) ^ 200)) := by
  let E := Neighborhood.Rows m q
  let D := Format.vec m Data
  have a : Circuit F Old Names (fun x i => (x i).1) ((Old).width + 2 * (Names).width) :=
    Circuit.project (fun x => (x.1, .inl x.2)) (fun _ _ => rfl)
  have b : Circuit F Old D (fun x i => (x i).2) ((Old).width + 2 * D.width) :=
    Circuit.project (fun x => (x.1, .inr x.2)) (fun _ _ => rfl)
  have zip : Circuit F (.pair E D) Bank (fun x i => (x.1 i, x.2 i))
      ((E.pair D).width + 2 * (Bank).width) :=
    Circuit.project (Equiv.prodSumDistrib _ _ _) (by rintro x ⟨i, j|j⟩ <;> rfl)
  obtain ⟨s, hs, h⟩ := Neighborhood.cheap F m d r hr
  have hX : (Old).width = (Names).width + D.width := by
    simp only [Fmt.rows, D, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  have hB : (Bank).width = E.width + D.width := by
    simp only [Fmt.bank, E, D, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
  change (Names).width + E.width + s ≤ _ at h
  refine (a.pair (((a.comp hs).pair b).comp zip)).mono ?_
  rw [Format.width_pair]
  omega

private def receive (x : (Format.pair Names Views).obj) : (New).obj :=
  fun i => (x.1 i, fun b j => x.2 i j b)

private theorem receive_circuit : Circuit F (.pair Names Views) New (receive r)
    ((Format.pair Names Views).width + 2 * (New).width) := by
  let e (i : (New).pins) : (Format.pair Names Views).pins :=
    i.2.elim (fun j => .inl (i.1, j)) (fun j => .inr (i.1, j.2.1, j.1, j.2.2))
  exact Circuit.project e (by rintro x ⟨i, j|j⟩ <;> rfl)

def expandCost (m d h r v n : ℕ) (A : Format) :=
  200 * ((Fmt.rows m d h A).width + (Fmt.rows m d h (.vec ((d + 1) * r) A)).width +
    2 ^ m * (100 + (m + 2 ^ ((d + 1) * r))) ^ 200) + gatherCost m ((d + 1) * r) v n

theorem computes_expand (hu : 3 ≤ u) (hr : 0 < r) (ht : Access F u L (m + q) v n)
    (hv : (Data).width ≤ v) (X : I → (Old).obj) (hx : ∀ i, Fmt.Reciprocal Data (X i)) :
    Computes F u L Old New X (fun i => Fmt.expand r (X i)) (fun _ => 1)
      (expandCost m d h r v n A) := by
  have pre := Computes.of_map (L := L) (x := X) (Map.circuit hu
    (prepare (F := F) (m := m) (d := d) (h := h) (A := A) r hr)) (fun _ => rfl)
  have hget := gather_neighbors (L := L) Data hu ht hv (fun i => rebank r (X i))
    (fun i => Neighborhood.reciprocal (hx i) r (fun j => (X i j).2))
  have keep := Computes.of_map (L := L) (x := fun i j => (X i j).1)
    (Map.circuit hu (Circuit.id F Names)) (fun _ => rfl)
  have xy := pre.comp (keep.par hget)
  have hpost := xy.comp (Computes.of_map (Map.circuit hu (receive_circuit r)) (fun _ => rfl))
  simp only [mul_one] at hpost
  refine hpost.mono ?_
  have hN : (New).width = (Names).width + (Views).width := by
    simp only [Fmt.rows, Neighborhood.Rows, Format.width_vec, Format.width_pair, mul_add]
    rw [mul_left_comm (2 ^ h)]
  unfold expandCost
  rw [Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Short adjacency masks

Each entry compares a neighbor of a listed host against a second
listed host. Batched reads pay for the long addresses only while
preparing the masks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring

abbrev Mask (m q d : ℕ) := Format.vec m (.vec q (.vec d (.vec q .bit)))

variable {m q d t : ℕ}

def maskRows (u : B m → B q → B m) (g : B m → B d → B m) (x : B m)
    (i : B q) (j : B d) (k : B q) := decide (g (u x i) j = u x k)

def mask (r : ℕ) (g : B m → B d → B m) := maskRows (expand r g) g

variable (F : Type) [Field F]

theorem cheap_maskRows (hm : m ≤ t) (hq : 2 ^ q ≤ t) (hd : 2 ^ d ≤ t) :
    Cheap F m t (.pair (Rows m q) (Rows m d)) (Mask m q d)
      (fun x => maskRows x.1 x.2) 24 := by
  let A := Format.pair (Rows m q) (Rows m d)
  have ha : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    have h := Nat.add_le_add (width hm hq) (width hm hd)
    rw [← Format.width_pair, ← mul_add] at h
    apply h.trans
    apply Nat.mul_le_mul_left
    ring_nf
    omega
  have base := Cheap.id F ha
  have col (i : B q) := base.fst.comp (column F hm hq i)
  have atHost (j : B d) := base.snd.comp (column F hm hd j)
  have get := Cheap.lookup F m t (.addr m) hm (by simpa)
  have bit (i : B q) (j : B d) (k : B q) :
      Cheap F m t A (.vec m .bit) (fun a x => maskRows a.1 a.2 x i j k) 14 := by
    have name := ((atHost j).pair (col i)).comp get
    exact ((name.pair (col k)).zip.comp (Cheap.map _ (fun _ => cheap_eq F hm))).mono (by decide)
  have all := Cheap.share _ (fun i => Cheap.share _ (fun j => Cheap.share _ (bit i j) hq) hd) hq
  let D := Format.vec q (.vec d (.vec q (.vec m .bit)))
  have hw : (Mask m q d).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Mask, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ t * (t * t) := Nat.mul_le_mul hq (Nat.mul_le_mul hd hq)
      _ ≤ _ := by ring_nf; omega
  have he : D.width = (Mask m q d).width := by
    simp only [D, Mask, Format.width_vec]
    ring
  have reorder : Cheap F m t D (Mask m q d) (fun a x i j k => a i j k x) 4 :=
    Cheap.project F (he.le.trans hw) hw (fun z => (z.2.1, z.2.2.1, z.2.2.2.1, z.1, z.2.2.2.2))
      fun _ _ => rfl
  exact (all.comp reorder).mono (by decide)

theorem cheap_mask (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (Rows m d) (Mask m ((d + 1) * r) d) (mask r) 220 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have args := (cheap F m d r hr).pair (Cheap.id F (width hm hd))
  exact (args.comp (cheap_maskRows F hm hq hd)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

/-!
# Weighted updates on two nested neighborhoods

Use one lookup table shared at every occurrence. Expanded views
are temporary; only the output records and original host graph
are carried across the stage boundary.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} [Field F] {I : Type*} {A C D : Format} {m d h u r t v n v' n' : ℕ}
  {L : Set (Table F)}

abbrev Fmt.view (d r : ℕ) (A : Format) := Format.vec ((d + 1) * r) A
abbrev Fmt.wave (d r t : ℕ) (A C : Format) := view d t (view d r (A.pair C))
abbrev Fmt.waveIn (m d h : ℕ) (A C : Format) := (rows m d h A).pair (.vec m (.vec h C))

def Fmt.around (r t : ℕ) (x : (waveIn m d h A C).obj) :
    (rows m d h (wave d r t A C)).obj := expand t (expand r (zip x))

def waveCost (m d h r t v n v' n' : ℕ) (A C D : Format) :=
  12 * (Fmt.rows m d h (A.pair C)).width + expandCost m d h r v n (A.pair C) +
    expandCost m d h t v' n' (Fmt.view d r (A.pair C)) + updateCost m d h (Fmt.wave d r t A C) D

theorem computes_wave (hu : 3 ≤ u) (hr : 0 < r) (ht : 0 < t)
    (h₁ : Access F u L (m + (d + 1) * r) v n) (h₂ : Access F u L (m + (d + 1) * t) v' n')
    (hv : (Format.vec h (A.pair C)).width ≤ v)
    (hv' : (Format.vec h (Fmt.view d r (A.pair C))).width ≤ v')
    (f : (Fmt.wave d r t A C).obj → D.obj) (g : (Fmt.wave d r t A C).obj → F)
    (hw : (Fmt.wave d r t A C).width + D.width ≤ u) (hg : weightTable f g ∈ L)
    (X : I → (Fmt.waveIn m d h A C).obj) (hx : ∀ i, Fmt.Reciprocal (.vec h A) (X i).1) :
    Computes F u L (Fmt.waveIn m d h A C) (Fmt.rows m d h D)
      X (fun i => Fmt.update f (Fmt.around r t (X i))) (fun i => Fmt.weight g (Fmt.around r t (X i)))
      (waveCost m d h r t v n v' n' A C D) := by
  have p := Computes.of_map (L := L) (x := X)
    (map_zip (m := m) (d := d) (h := h) (A := A) (D := C) hu) (fun _ => rfl)
  have q := computes_expand (L := L) r hu hr h₁ hv (fun i => Fmt.zip (X i)) hx
  have w := computes_expand (L := L) t hu ht h₂ hv' (fun i => Fmt.expand r (Fmt.zip (X i))) hx
  have a := computes_update f g hu hw hg (fun i => Fmt.around r t (X i))
  have out := ((p.comp q).comp w).comp a
  simp only [one_mul, Function.comp_def] at out
  exact out

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Assembly.Boundary -/

/-!
# Representing a diagram by short records

A local port bijection may change the order of the arguments of a
table. The table in the decoding menu reads the reordered arguments.
Only the normalized spans are required to align at both ends.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (S : Scheme F) (r : S.format.obj) (G : Diagram F x y)

structure Seating where
  vertex : G.V ↪ S.Vtx
  pin : ∀ v, G.Port v ≃ S.LocalPin r (vertex v)
  cover : ∀ p : S.Pin r, ∃ v, vertex v = p.1.1
  sample : ∀ v t, S.table r (vertex v) t = Transcript.sample (G.table v) (t ∘ pin v)
  vacant : ∀ v ∉ Set.range vertex, ∀ t, S.table r v t = 1

variable {S r G}

namespace Seating
variable (a : S.Seating r G)

def atPin (i : Σ v, G.Port v) := S.port r (a.vertex i.1) (a.pin i.1 i.2)

theorem atPin_bijective : Function.Bijective a.atPin := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have h' : v = w := a.vertex.injective (congrArg (fun p => p.1.1) h)
    subst w
    have hs : (a.pin v i).1 = (a.pin v j).1 := congrArg (fun p => p.1.2) h
    have hn : (a.pin v i).2.val = (a.pin v j).2.val := congrArg (fun p => p.2.val) h
    have ht : a.pin v i = a.pin v j :=
      Sigma.ext hs ((Fin.heq_ext_iff (congrArg (fun z => S.width r (a.vertex v, z)) hs)).mpr hn)
    rw [(a.pin v).injective ht]
  · rintro ⟨⟨v, j⟩, i⟩
    obtain ⟨u, hu⟩ := a.cover ⟨(v, j), i⟩
    change a.vertex u = v at hu
    subst v
    refine ⟨⟨u, (a.pin u).symm ⟨j, i⟩⟩, ?_⟩
    simp only [atPin, Equiv.apply_symm_apply]
    rfl

def ends : G.End ≃ S.Pin r := G.portEquiv.symm.trans (Equiv.ofBijective a.atPin a.atPin_bijective)

theorem ends_at (v : G.V) (p : G.Port v) :
    a.ends (G.portEquiv ⟨v, p⟩) = S.port r (a.vertex v) (a.pin v p) := by
  simp [ends, atPin]

end Seating

variable (S r G)

structure Presentation extends Seating S r G where
  proper : S.Proper r
  internal : ∀ e : G.E, S.Joins r (toSeating.ends (.inl (.inr e))) (toSeating.ends (.inr (.inr e)))
  input : ∀ i : slots x, S.peer r (toSeating.ends (.inl (.inl i))).1 = none
  output : ∀ i : slots y, S.peer r (toSeating.ends (.inr (.inl i))).1 = none

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Evaluating an ordered-span presentation

The extension of each internal assignment to all the pins is unique.
The proof includes loops and empty stations and does not divide by
the number of possible encodings.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {a b c : S.Pin r}

theorem Joins.symm (h : S.Joins r a b) (p : S.Proper r) : S.Joins r b a :=
  ⟨(p _ _ h.1).1, h.2.symm⟩

theorem Joins.unique (h : S.Joins r a b) (k : S.Joins r a c) : b = c := by
  have he := Option.some.inj (h.1.symm.trans k.1)
  exact Sigma.ext he ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr (h.2.symm.trans k.2))

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
  (u : Val x) (v : Val y)

def read (z : G.E → Bool) : S.Pin r → Bool :=
  Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) ∘ p.toSeating.ends.symm

theorem read_end (z : G.E → Bool) (t : G.End) :
    p.read u v z (p.toSeating.ends t) = Sum.elim (Sum.elim (bits x u) z) (Sum.elim (bits y v) z) t := by
  simp only [read, Function.comp_apply, Equiv.symm_apply_apply]

def exterior (q : S.exposed r) := p.read u v (fun _ => false) q.val

theorem read_agrees (z : G.E → Bool) : S.Agrees r (p.exterior u v) (p.read u v z) := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
    change p.read u v z (p.toSeating.ends t) = p.read u v _ (p.toSeating.ends t)
    rw [read_end, read_end]
    rcases t with (i|e)|(i|e)
    · rfl
    · rw [(p.internal e).1] at h
      contradiction
    · rfl
    · rw [((p.internal e).symm p.proper).1] at h
      contradiction
  · intro q t h
    obtain ⟨i, rfl⟩ := p.toSeating.ends.surjective q
    rcases i with (i|e)|(i|e)
    · exact (by simpa [p.input i] using h.1 : False).elim
    · rw [h.unique (p.internal e), read_end, read_end]
      rfl
    · exact (by simpa [p.output i] using h.1 : False).elim
    · rw [h.unique ((p.internal e).symm p.proper), read_end, read_end]
      rfl

theorem read_injective : Function.Injective (p.read u v) := by
  intro z w h
  funext e
  have he := congrFun h (p.toSeating.ends (.inl (.inr e)))
  simpa only [read_end, Sum.elim_inl, Sum.elim_inr] using he

theorem read_surjective (w : S.Pin r → Bool) (hw : S.Agrees r (p.exterior u v) w) :
    ∃ z, p.read u v z = w := by
  let z e := w (p.toSeating.ends (.inl (.inr e)))
  refine ⟨z, funext fun q => ?_⟩
  obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective q
  rcases t with (i|e)|(i|e)
  · exact ((p.read_agrees u v z).1 ⟨_, p.input i⟩).trans (hw.1 ⟨_, p.input i⟩).symm
  · rw [read_end]; rfl
  · exact ((p.read_agrees u v z).1 ⟨_, p.output i⟩).trans (hw.1 ⟨_, p.output i⟩).symm
  · rw [read_end]
    exact hw.2 _ _ (p.internal e)

theorem table_eq (z : G.E → Bool) (w : G.V) :
    S.table r (p.vertex w) (p.read u v z ∘ S.port r (p.vertex w)) = G.vertex u v z w := by
  rw [p.sample, ← Transcript.sample_wires]
  apply congrArg (Transcript.sample _)
  funext i
  simp only [Function.comp_apply, ← p.toSeating.ends_at, read_end]
  rcases i with i | i
  · change Sum.elim _ _ (G.src ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.src ⟨w, i⟩ <;> rfl
  · change Sum.elim _ _ (G.dst ⟨w, i⟩) = _
    simp only [Transcript.wires]
    cases G.dst ⟨w, i⟩ <;> rfl

theorem eval : S.eval r (p.exterior u v) = G.eval u v := by
  unfold Scheme.eval Diagram.eval
  symm
  refine Fintype.sum_of_injective (p.read u v) (p.read_injective u v) _ _ ?_ ?_
  · intro w hw
    exact if_neg fun h => hw (p.read_surjective u v w h)
  · intro z
    rw [if_pos (p.read_agrees u v z)]
    exact Fintype.prod_of_injective p.vertex p.vertex.injective _ _
      (fun i hi => p.vacant i hi _) (fun w => (p.table_eq u v z w).symm)

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Reordering a presented diagram

The original vertex names, internal edge names and exterior ends
are retained. Only the order of ports at each vertex changes.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Transcript

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
  {G : Diagram F x y} (p : S.Presentation r G)

def Directed : Prop :=
  ∀ t : G.End, S.direction r (p.toSeating.ends t).1 = t.isRight

theorem side (h : p.Directed) (v : G.V) (i : G.Port v) :
    S.direction r (p.vertex v, (p.pin v i).1) = i.isRight := by
  have he := h (G.portEquiv ⟨v, i⟩)
  rw [p.toSeating.ends_at] at he
  cases i <;> exact he

private theorem split {A B C D : Type} (e : A ⊕ B ≃ C ⊕ D)
    (h : ∀ i, (e i).isRight = i.isRight) :
    ∃ f : A ≃ C, ∃ g : B ≃ D, f.sumCongr g = e := by
  have l (a : A) : ∃ c, e (.inl a) = .inl c := by
    have hi := h (.inl a)
    cases he : e (.inl a) <;> simp_all
  have r (b : B) : ∃ d, e (.inr b) = .inr d := by
    have hi := h (.inr b)
    cases he : e (.inr b) <;> simp_all
  choose f hf using l
  choose g hg using r
  have he : Sum.map f g = e := by funext i; cases i <;> simp [hf, hg]
  have hk : Function.Bijective (Sum.map f g) := he.symm ▸ e.bijective
  obtain ⟨h₁, h₂⟩ := Sum.map_bijective.mp hk
  exact ⟨Equiv.ofBijective f h₁, Equiv.ofBijective g h₂, Equiv.ext (congrFun he)⟩

def stationTable (v : G.V) := (S.pattern r (p.vertex v)).orderedTable (p.vertex v).2.2

def stationPin (v : G.V) : Ports (p.stationTable v) ≃ S.LocalPin r (p.vertex v) :=
  (S.pattern r (p.vertex v)).orderedPin (p.vertex v).2.2

variable (h : p.Directed)

include h in
private theorem split_pin (v : G.V) :
    ∃ f : slots (p.stationTable v).1 ≃ slots (G.table v).1,
      ∃ g : slots (p.stationTable v).2.1 ≃ slots (G.table v).2.1,
        f.sumCongr g = (p.stationPin v).trans (p.pin v).symm := by
  apply split
  intro i
  rw [← p.side h, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (S.pattern r (p.vertex v)).pin_side _ i

private def left (v : G.V) := (p.split_pin h v).choose
private def right (v : G.V) := (p.split_pin h v).choose_spec.choose

def ordered : Diagram F x y where
  V := G.V
  E := G.E
  table := p.stationTable
  src := (Equiv.sigmaCongrRight (p.left h)).trans G.src
  dst := (Equiv.sigmaCongrRight (p.right h)).trans G.dst

private def seatOrdered : S.Seating r (p.ordered h) where
  vertex := p.vertex
  pin := p.stationPin
  cover := p.cover
  sample v t := ((S.pattern r (p.vertex v)).sample_ordered (p.vertex v).2.2 t).symm
  vacant := p.vacant

private theorem same_ends : (p.seatOrdered h).ends = p.toSeating.ends := by
  apply Equiv.ext
  intro t
  obtain ⟨⟨v, i⟩, rfl⟩ := (p.ordered h).portEquiv.surjective t
  rw [Seating.ends_at]
  let a := (p.left h v).sumCongr (p.right h v)
  have eq : (p.ordered h).portEquiv ⟨v, i⟩ = G.portEquiv ⟨v, a i⟩ := by cases i <;> rfl
  rw [eq]
  refine Eq.trans ?_ (p.toSeating.ends_at v (a i)).symm
  change S.port r (p.vertex v) (p.stationPin v i) = S.port r (p.vertex v) (p.pin v (a i))
  have ha : a = (p.stationPin v).trans (p.pin v).symm := (p.split_pin h v).choose_spec.choose_spec
  rw [ha]
  exact congrArg _ ((p.pin v).apply_symm_apply (p.stationPin v i)).symm

def toOrdered : S.Presentation r (p.ordered h) where
  toSeating := p.seatOrdered h
  proper := p.proper
  internal := by rw [same_ends]; exact p.internal
  input := by rw [same_ends]; exact p.input
  output := by rw [same_ends]; exact p.output

theorem ordered_ends : (p.toOrdered h).toSeating.ends = p.toSeating.ends := p.same_ends h

theorem ordered_eval (a : Val x) (b : Val y) : (p.ordered h).eval a b = G.eval a b := by
  rw [← (p.toOrdered h).eval, ← p.eval]
  unfold exterior read
  rw [ordered_ends]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Port order of a canonical presentation

On internal spans the two ends have the same offset. Consecutive
local offsets therefore advance the position on the remote side.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Transcript

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}

private def startFromOrdered (S : Scheme F) (r : S.format.obj) (s : S.Span) :=
  (S.pattern r s.1).start s.1.2.2 s.2

private def location (z : S.Pin r) : S.Vtx × ℕ :=
  (z.1.1, S.startFromOrdered r z.1 + z.2.val)

private def remote (z : S.Pin r) : Option (S.Vtx × ℕ) :=
  (S.peer r z.1).map fun t => (t.1, S.startFromOrdered r t + z.2.val)

omit [Field F] in
private theorem Joins.remote_eq {z w : S.Pin r} (h : S.Joins r z w) :
    remote z = some (location w) := by
  simp only [remote, location, h.1, h.2, Option.map_some]

namespace Presentation
variable {G : Diagram F x y} (p : S.Presentation r G)

private def pinAt (v : G.V) (i : G.Port v) := S.port r (p.vertex v) (p.pin v i)

private def offset (G : Diagram F x y) (v : G.V) : G.Port v → ℕ :=
  Sum.elim (fun i => (positions (G.table v).1 i).val)
    (fun i => (positions (G.table v).2.1 i).val)

private def Aligned : Prop :=
  ∀ v i, offset G v i = S.startFromOrdered r (p.pinAt v i).1 + (p.pinAt v i).2.val

private def relabel (t : G.V × ℕ) : S.Vtx × ℕ := (p.vertex t.1, t.2)

private theorem relabel_inj : Function.Injective p.relabel := by
  intro i j h
  exact Prod.ext (p.vertex.injective (congrArg Prod.fst h)) (congrArg (Prod.snd (α := S.Vtx)) h)

private theorem loc_src (ha : p.Aligned) (e : slots x ⊕ G.E) :
    location (p.toSeating.ends (.inl e)) =
      p.relabel ((G.src.symm e).1, (positions (G.table (G.src.symm e).1).1 (G.src.symm e).2).val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.src.surjective e
  rw [Equiv.symm_apply_apply]
  have he : p.toSeating.ends (.inl (G.src ⟨v, i⟩)) = p.pinAt v (.inl i) :=
    p.toSeating.ends_at v (.inl i)
  rw [he, location, ← ha]
  rfl

private theorem loc_dst (ha : p.Aligned) (e : slots y ⊕ G.E) :
    location (p.toSeating.ends (.inr e)) =
      p.relabel ((G.dst.symm e).1, (positions (G.table (G.dst.symm e).1).2.1 (G.dst.symm e).2).val) := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.dst.surjective e
  rw [Equiv.symm_apply_apply]
  have he : p.toSeating.ends (.inr (G.dst ⟨v, i⟩)) = p.pinAt v (.inr i) :=
    p.toSeating.ends_at v (.inr i)
  rw [he, location, ← ha]
  rfl

private theorem mapped_peer (ha : p.Aligned) (v : G.V) (i : G.Port v) :
    (G.portPeer v i).2.map p.relabel = remote (p.pinAt v i) := by
  rcases i with i | i
  · have he : p.pinAt v (.inl i) = p.toSeating.ends (.inl (G.src ⟨v, i⟩)) :=
      (p.toSeating.ends_at v (.inl i)).symm
    rw [he]
    unfold Diagram.portPeer
    dsimp only
    cases G.src ⟨v, i⟩ with
    | inl i => simp only [remote, p.input, Sum.elim_inl, Option.map_none]
    | inr e => rw [(p.internal e).remote_eq, p.loc_dst ha]; rfl
  · have he : p.pinAt v (.inr i) = p.toSeating.ends (.inr (G.dst ⟨v, i⟩)) :=
      (p.toSeating.ends_at v (.inr i)).symm
    rw [he]
    unfold Diagram.portPeer
    dsimp only
    cases G.dst ⟨v, i⟩ with
    | inl i => simp only [remote, p.output, Sum.elim_inl, Option.map_none]
    | inr e => rw [((p.internal e).symm p.proper).remote_eq, p.loc_src ha]; rfl

private theorem adjacent (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hb : i.isRight = j.isRight) (hs : (p.pinAt v i).1 = (p.pinAt v j).1)
    (hn : offset G v i + 1 = offset G v j) :
    G.portPeer v j = Diagram.advance (G.portPeer v i) := by
  have he : (p.pinAt v i).2.val + 1 = (p.pinAt v j).2.val := by
    rw [ha, ha] at hn
    have := congrArg (S.startFromOrdered r) hs
    omega
  apply Prod.ext
  · cases i <;> cases j <;> exact hb.symm
  · have inj : Function.Injective (Option.map p.relabel) := by
      rintro (_|a) (_|b) he <;> simp_all [p.relabel_inj.eq_iff]
    apply inj
    let a : S.Vtx × ℕ → S.Vtx × ℕ := fun t => (t.1, t.2 + 1)
    have eq : (Diagram.advance (G.portPeer v i)).2.map p.relabel =
        ((G.portPeer v i).2.map p.relabel).map a := by
      unfold Diagram.advance
      cases (G.portPeer v i).2 <;> rfl
    rw [eq, p.mapped_peer ha, p.mapped_peer ha]
    unfold remote
    rw [← he, ← hs]
    cases S.peer r (p.pinAt v i).1 <;> rfl

private def position (G : Diagram F x y) (v : G.V) : G.Port v ≃ Fin (G.arity v) :=
  positions (.pair (G.table v).1 (G.table v).2.1)

omit [Field F] in
private theorem position_val (v : G.V) (i : G.Port v) :
    (position G v i).val = (if i.isRight then wd (G.table v).1 else 0) + offset G v i := by
  cases i
  · exact (Nat.zero_add _).symm
  · rfl

private def block (v : G.V) (i : G.Port v) : Fin (2 ^ (S.e + 1)) :=
  ⟨(if i.isRight then 2 ^ S.e else 0) + (p.pin v i).1.val, by
    have := (p.pin v i).1.isLt
    rw [pow_succ]
    split <;> omega⟩

private theorem block_mono (h : p.Directed) (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hn : (position G v i).val ≤ (position G v j).val) : p.block v i ≤ p.block v j := by
  simp only [position_val] at hn
  by_cases hb : i.isRight = j.isRight
  · rw [hb, ha, ha] at hn
    suffices he : (p.pin v i).1 ≤ (p.pin v j).1 by
      simp only [block, Fin.mk_le_mk, hb]
      exact Nat.add_le_add_left he _
    by_contra! he
    have hd := (p.side h v j).trans (hb.symm.trans (p.side h v i).symm)
    have ht : S.startFromOrdered r (p.pinAt v j).1 + S.width r (p.pinAt v j).1 ≤ S.startFromOrdered r (p.pinAt v i).1 :=
      (S.pattern r (p.vertex v)).start_left (p.vertex v).2.2 hd he
    have := (p.pinAt v j).2.isLt
    omega
  · rcases i with i | i <;> rcases j with j | j
    · exact (hb rfl).elim
    · have := (p.pin v (.inl i)).1.isLt
      change 0 + _ ≤ 2 ^ S.e + _
      omega
    · have : offset G v (.inl j) < wd (G.table v).1 := Fin.isLt _
      change wd _ + _ ≤ 0 + _ at hn
      omega
    · exact (hb rfl).elim

private theorem block_next (ha : p.Aligned) (v : G.V) (i j : G.Port v)
    (hn : (position G v i).val + 1 = (position G v j).val) (he : p.block v i = p.block v j) :
    G.portPeer v j = Diagram.advance (G.portPeer v i) := by
  have he' := congrArg Fin.val he
  simp only [block] at he'
  have hb : i.isRight = j.isRight := by
    have hi := (p.pin v i).1.isLt
    have hj := (p.pin v j).1.isLt
    cases hi' : i.isRight <;> cases hj' : j.isRight <;>
      simp [hi', hj'] at he' ⊢ <;> omega
  have hs : (p.pin v i).1 = (p.pin v j).1 := by
    rw [hb] at he'
    exact Fin.ext (Nat.add_left_cancel he')
  simp only [position_val, hb] at hn
  exact p.adjacent ha v i j hb (congrArg (Prod.mk (p.vertex v)) hs) (by omega)

private theorem portOrder (h : p.Directed) (ha : p.Aligned) : G.PortOrder (2 ^ (S.e + 1)) := by
  intro v
  let e := position G v
  refine ⟨p.block v ∘ e.symm, ?_, ?_⟩
  · intro i j hn
    apply p.block_mono h ha
    simpa only [e, Equiv.apply_symm_apply] using (show i.val ≤ j.val from hn)
  · intro i j hn he
    apply p.block_next ha v (e.symm i) (e.symm j) _ he
    simpa only [e, Equiv.apply_symm_apply] using hn

private theorem ordered_aligned (h : p.Directed) : (p.toOrdered h).Aligned := by
  rintro v (i|i)
  · exact (S.pattern r (p.vertex v)).position_left (p.vertex v).2.2 i
  · exact (S.pattern r (p.vertex v)).position_right (p.vertex v).2.2 i

theorem ordered_order (h : p.Directed) : (p.ordered h).PortOrder (2 ^ (S.e + 1)) := by
  apply (p.toOrdered h).portOrder
  · unfold Directed
    rw [p.ordered_ends h]
    exact h
  · exact p.ordered_aligned h

/-- Read the peer and its offset using only this pattern, neighbor
patterns, and their local station names. -/
def route {d k e : ℕ} (A : Pattern F d k e) (j : Coloring.B k) (near : Coloring.B d → Pattern F d k e)
    (name : Coloring.B d → Coloring.B k → ℕ) : List (Bool × Option (ℕ × ℕ)) :=
  List.ofFn fun i : Fin (wd (A.wire j false) + wd (A.wire j true)) =>
    let arg := (positions (.pair (A.wire j false) (A.wire j true))).symm i
    let pin := A.orderedPin j arg
    (arg.isRight, (A.peer j pin.1).map (fun t =>
      (name t.1 t.2.1, (near t.1).start t.2.1 t.2.2 + pin.2.val)))

def peerRows (v : S.Vtx) (f : S.Vtx → ℕ) (r : S.format.obj) :=
  route (S.pattern r v) v.2.2 (fun j => S.pattern r ((r v.1).1 j, v.2.1, v.2.2))
    (fun j k => f ((r v.1).1 j, v.2.1, k))

/-- Every station sees exactly the table and peer sequence specified
by its pattern. No external bit names are involved. -/
def Canonical : Prop :=
  ∀ v, G.table v = p.stationTable v ∧ ∀ f : S.Vtx → ℕ,
    List.ofFn (fun i : Fin (G.arity v) =>
      ((G.peer v i).1, (G.peer v i).2.map (Prod.map (f ∘ p.vertex) id))) =
      peerRows (p.vertex v) f r

theorem canonical_ordered (h : p.Directed) : (p.toOrdered h).Canonical := by
  let q := p.toOrdered h
  have hq : q.Aligned := p.ordered_aligned h
  intro v
  refine ⟨rfl, fun f => ?_⟩
  let A := S.pattern r (p.vertex v)
  let j := (p.vertex v).2.2
  let G' := p.ordered h
  unfold peerRows route
  refine congrArg List.ofFn (funext fun i : Fin (G'.arity v) => ?_)
  let x := (position G' v).symm i
  have he := q.mapped_peer hq v x
  apply Prod.ext
  · change (G'.portPeer v x).1 = x.isRight
    cases x <;> rfl
  · have e : (G'.peer v i).2.map (Prod.map (f ∘ q.vertex) id) =
        (remote (q.pinAt v x)).map (Prod.map f id) := by
      rw [← he, Option.map_map]
      rfl
    change (G'.peer v i).2.map (Prod.map (f ∘ q.vertex) id) = _
    rw [e]
    let s := A.orderedPin j x
    change (((A.peer j s.1).map _).map _).map _ = (A.peer j s.1).map _
    cases A.peer j s.1 <;> rfl

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Presenting a core with ordered unit bundles

One core station fits at a live occurrence. Opposite spans use the
same ordering of bits in the unit. The longer host names are shared
by all blocks, while each span uses only local indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
    (S : Scheme F) (r : S.format.obj) (G : HostNet F L h u)

def side (i : G.E) (t : Bool) := cond t (G.dst i) (G.src i)

def endBit (i : G.E) (t : Bool) (j : Fin u) : G.diagram.End :=
  let q := G.units.bits.symm (i, j)
  cond t (.inr (.inr q)) (.inl (.inr q))

def spanAt (host : G.V ↪ B S.m) (block : Cell h ↪ B S.h) (stub : G.E → Bool → B S.e)
    (i : G.E) (t : Bool) : S.Span :=
  ((host (side G i t), block (G.ix i), 0), stub i t)

def outgoing (p : S.Span) : Prop :=
  0 < S.width r p ∧ S.direction r p = false ∧ (S.peer r p).isSome

structure Posting extends S.Presentation r G.diagram where
  host : G.V ↪ B S.m
  block : Cell h ↪ B S.h
  stub : G.E → Bool → B S.e
  index : G.V → G.V → B S.d
  vertex_eq : ∀ v, vertex v = (host (G.units.place v).1, block (G.units.place v).2, 0)
  ordered : ∀ i t j, let p := toSeating.ends (endBit G i t j)
    p.1 = S.spanAt G host block stub i t ∧ p.2.val = j.val
  length : ∀ i t, S.width r (S.spanAt G host block stub i t) = u
  dir : ∀ i t, S.direction r (S.spanAt G host block stub i t) = t
  link : ∀ i t, let p := S.spanAt G host block stub i t
    (S.pattern r p.1).peer p.1.2.2 p.2 =
      some (index (side G i t) (side G i (!t)), 0, stub i (!t))

namespace Posting

variable {S r G} (p : S.Posting r G) (hu : 0 < u)

abbrev span := S.spanAt G p.host p.block p.stub

include hu in
theorem target (i : G.E) :
    (r (p.host (G.src i))).1 (p.index (G.src i) (G.dst i)) = p.host (G.dst i) := by
  let t : Fin u := ⟨0, hu⟩
  have he := (p.internal (G.units.bits.symm (i, t))).1
  change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
    some (p.toSeating.ends (endBit G i true t)).1 at he
  rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1, peer, p.link] at he
  exact congrArg (fun q : S.Span => q.1.1) (Option.some.inj he)

include hu in
theorem distinct {i j : G.E} (h : p.span i false = p.span j false) : i = j := by
  let t : Fin u := ⟨0, hu⟩
  have hi := p.ordered i false t
  have hj := p.ordered j false t
  have ht : p.toSeating.ends (endBit G i false t) = p.toSeating.ends (endBit G j false t) := by
    have hf := hi.1.trans (h.trans hj.1.symm)
    exact Sigma.ext hf ((Fin.heq_ext_iff (congrArg (S.width r) hf)).mpr (hi.2.trans hj.2.symm))
  have he := Sum.inr.inj (Sum.inl.inj (p.toSeating.ends.injective ht))
  exact (Prod.mk.inj (G.units.bits.symm.injective he)).1

include hu in
theorem enumerates (w : S.Span) : S.outgoing r w ↔ ∃ i, p.span i false = w := by
  constructor
  · rintro ⟨hl, hd, hp⟩
    obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨w, ⟨0, hl⟩⟩
    have he : (p.toSeating.ends q).1 = w := congrArg Sigma.fst hq
    rcases q with (i|e)|(i|e)
    · rw [← he, p.input] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      exact ⟨i, (p.ordered i false j).1.symm.trans he⟩
    · rw [← he, p.output] at hp
      cases hp
    · obtain ⟨⟨i, j⟩, rfl⟩ := G.units.bits.symm.surjective e
      have : p.span i true = w := (p.ordered i true j).1.symm.trans he
      rw [← this, p.dir] at hd
      cases hd
  · rintro ⟨i, rfl⟩
    unfold outgoing span
    rw [p.length, p.dir, peer, p.link]
    exact ⟨hu, rfl, rfl⟩

end Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Withdrawing zero-arity tables between contractions

Replace every such table by the scalar one. The original scalars
are multiplied into the transition weight, including when one is
zero. All wire, station and host indices remain unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

abbrev Diagram.sweep (G : Diagram F x y) : Diagram F x y :=
  {G with table := fun v => ⟨(G.table v).1, (G.table v).2.1,
    fun a b => if G.arity v = 0 then 1 else (G.table v).2.2 a b⟩}

theorem Diagram.sweep_neutral (G : Diagram F x y) (v : G.V)
    (h : G.arity v = 0) (t : Transcript.Ports (G.table v) → Bool) :
    Transcript.sample (G.sweep.table v) t = 1 :=
  if_pos h

namespace Packing

abbrev HostNet.sweep {T : Type} {L : Fringe x y T} {h u : ℕ}
    (G : HostNet F L h u) : HostNet F L h u :=
  {G with diagram := G.diagram.sweep, units :=
    ⟨G.units.place, G.units.bits, G.units.left, G.units.right⟩}

end Packing

namespace Assembly
open Coloring Packing

namespace Pattern
variable {d e k : ℕ} (P : Pattern F d k e)

def empty (j : B k) := ∀ s, P.width j s = 0

def charge (j : B k) := if P.empty j then P.value j (fun _ _ => false) else 1

abbrev sweep := {P with value := fun j t => if P.empty j then 1 else P.value j t}

theorem after_sweep (j : B k) (t : (s : B e) → Fin (P.width j s) → Bool) :
    P.value j t = P.charge j * P.sweep.value j t := by
  by_cases h : P.empty j
  · simp only [charge, if_pos h, mul_one]
    apply congrArg (P.value j)
    funext s i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq (h s))).elim
  · simp only [charge, if_neg h, one_mul]

end Pattern

namespace Scheme
variable (S : Scheme F) (r : S.format.obj)

abbrev sweep := {S with decode := fun i => (S.decode i).sweep}

def scalar (i : B S.ℓ) := ∏ j, (S.decode i).charge j

theorem sweep_eval (u : S.exposed r → Bool) :
    S.eval r u = Fmt.weight S.scalar r * S.sweep.eval r u := by
  have hc : Fmt.weight S.scalar r = ∏ v : S.Vtx, (S.pattern r v).charge v.2.2 := by
    simp only [Vtx, Fintype.prod_prod_type, pattern, Fmt.weight, scalar]
  unfold eval
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : S.Agrees r u y
  · rw [if_pos h, if_pos (show S.sweep.Agrees r u y from h), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (S.pattern r j).after_sweep j.2.2 _
  · rw [if_neg h, if_neg (show ¬ S.sweep.Agrees r u y from h), mul_zero]

variable {S r} {G : Diagram F x y} (p : S.Presentation r G)

theorem Presentation.empty_iff (v : G.V) :
    (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 ↔ G.arity v = 0 := by
  have hc := Fintype.card_congr (p.pin v)
  simp only [Diagram.Port, LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots,
    Fintype.card_fin] at hc
  change G.arity v = ∑ s, S.width r (p.vertex v, s) at hc
  rw [hc, Finset.sum_eq_zero_iff]
  simp [Pattern.empty, width]

def Presentation.sweepSeats : S.sweep.Seating r G.sweep where
  vertex := p.vertex
  pin := p.pin
  cover := p.cover
  sample v t := by
    change (if (S.pattern r (p.vertex v)).empty (p.vertex v).2.2 then 1 else S.table r _ t) =
      if G.arity v = 0 then 1 else Transcript.sample _ _
    simp only [p.empty_iff]
    exact congrArg (fun z => if G.arity v = 0 then 1 else z) (p.sample v t)
  vacant v hv t := by
    change (if (S.pattern r v).empty v.2.2 then 1 else S.table r v t) = 1
    exact ite_eq_left_iff.mpr (fun _ => p.vacant v hv t)

theorem Presentation.sweep_end (t : G.End) : p.sweepSeats.ends t = p.toSeating.ends t := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective t
  change p.sweepSeats.ends (G.sweep.portEquiv ⟨v, i⟩) = _
  rw [Seating.ends_at, Seating.ends_at]
  rfl

def Presentation.sweep : S.sweep.Presentation r G.sweep where
  toSeating := p.sweepSeats
  proper := p.proper
  internal e := by erw [p.sweep_end, p.sweep_end]; exact p.internal e
  input i := by erw [p.sweep_end]; exact p.input i
  output i := by erw [p.sweep_end]; exact p.output i

def Posting.sweep {T : Type} {L : Fringe x y T} {h u : ℕ} {G : HostNet F L h u}
    (p : S.Posting r G) : S.sweep.Posting r G.sweep :=
  ⟨p.toPresentation.sweep, p.host, p.block, p.stub, p.index, p.vertex_eq, p.ordered, p.length, p.dir, p.link⟩

include p in
theorem Presentation.sweep_eval (a : Val x) (b : Val y) :
    G.eval a b = Fmt.weight S.scalar r * G.sweep.eval a b := by
  rw [← p.eval, ← p.sweep.eval]
  exact Scheme.sweep_eval S r _

end Scheme
end Assembly
end OAI.LinearAlgebra.MatrixExponent
end

/-!
# Taking the displayed spans as the core bundles

An arbitrary bijection grouping parallel edges can scramble the two
ends of a packet. Instead use the source span and its local bit
ordinal as the new bundle name and bit index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G)

def wirePin (e : G.E) (t : Bool) : S.Pin r :=
  p.toSeating.ends (cond t (.inr (.inr e)) (.inl (.inr e)))

theorem wirePin_at (e : G.E) (t : Bool) :
    (p.wirePin e t).1.1 = p.vertex (cond t (G.target e) (G.source e)) := by
  have h (a : G.End) : (p.toSeating.ends a).1.1 = p.vertex (G.station a) := by
    obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective a
    rw [Seating.ends_at, G.station_port]
    rfl
  cases t <;> exact h _

theorem wirePin_peer (e : G.E) (t : Bool) :
    S.peer r (p.wirePin e t).1 = some (p.wirePin e (!t)).1 := by
  cases t
  · exact (p.internal e).1
  · exact (p.proper _ _ (p.internal e).1).1

theorem wirePin_dir (h : p.Directed) (e : G.E) (t : Bool) :
    S.direction r (p.wirePin e t).1 = t := by cases t <;> exact h _

def Uniform (u : ℕ) : Prop := ∀ e, S.width r (p.wirePin e false).1 = u

theorem wirePin_width {u : ℕ} (h : p.Uniform u) (e : G.E) (t : Bool) :
    S.width r (p.wirePin e t).1 = u := by
  cases t
  · exact h e
  · exact (p.proper _ _ (p.internal e).1).2.1.symm.trans (h e)

abbrev Bundle := ↥(Set.range (fun e => (p.wirePin e false).1))

def root (i : p.Bundle) : G.E := i.property.choose

theorem origin (i : p.Bundle) : (p.wirePin (p.root i) false).1 = i.val := i.property.choose_spec

variable {u : ℕ} (hd : p.Directed) (hu : p.Uniform u)

def locate (e : G.E) : p.Bundle × Fin u :=
  (⟨(p.wirePin e false).1, ⟨e, rfl⟩⟩, (p.wirePin e false).2.cast (hu e))

theorem located (e : G.E) (t : Bool) :
    (p.wirePin e t).1 = (p.wirePin (p.root (p.locate hu e).1) t).1 ∧
    (p.wirePin e t).2.val = (p.locate hu e).2.val := by
  have h := (p.origin (p.locate hu e).1).symm
  cases t
  · exact ⟨h, rfl⟩
  · refine ⟨Option.some.inj ?_, (p.internal e).2.symm⟩
    exact (p.wirePin_peer e false).symm.trans ((congrArg (S.peer r) h).trans (p.wirePin_peer _ false))

include hd in
theorem locate_bijective : Function.Bijective (p.locate hu) := by
  constructor
  · intro i j h
    have he : (p.wirePin i false).1 = (p.wirePin j false).1 := congrArg (fun z => z.1.val) h
    have ht : (p.wirePin i false).2.val = (p.wirePin j false).2.val := congrArg (fun z => z.2.val) h
    have hp : p.wirePin i false = p.wirePin j false :=
      Sigma.ext he ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr ht)
    exact Sum.inr.inj (Sum.inl.inj (p.toSeating.ends.injective hp))
  · rintro ⟨⟨_, e, rfl⟩, j⟩
    let a : S.Pin r := ⟨(p.wirePin e false).1, j.cast (hu e).symm⟩
    obtain ⟨t, ht⟩ := p.toSeating.ends.surjective a
    have hdir : t.isRight = false := (hd t).symm.trans
      ((congrArg (fun x => S.direction r x.1) ht).trans (p.wirePin_dir hd e false))
    rcases t with (i|k)|i
    · have hh := p.input i
      rw [ht] at hh
      exact (Option.some_ne_none _ ((p.wirePin_peer e false).symm.trans hh)).elim
    · have hspan := congrArg Sigma.fst ht
      have hbit := congrArg (fun x => x.2.val) ht
      exact ⟨k, Prod.ext (Subtype.ext hspan) (Fin.ext hbit)⟩
    · contradiction

def packets : Packing.Packets G u where
  E := p.Bundle
  src i := G.source (p.root i)
  dst i := G.target (p.root i)
  bits := Equiv.ofBijective (p.locate hu) (p.locate_bijective hd hu)
  left e := p.vertex.injective ((p.wirePin_at _ false).symm.trans
    ((congrArg Prod.fst (p.located hu e false).1.symm).trans (p.wirePin_at e false)))
  right e := p.vertex.injective ((p.wirePin_at _ true).symm.trans
    ((congrArg Prod.fst (p.located hu e true).1.symm).trans (p.wirePin_at e true)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# The named exterior boundary of a presented diagram
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj}
  {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)

def outer : slots x ⊕ slots y → S.exposed r
  | .inl i => ⟨_, p.input i⟩
  | .inr i => ⟨_, p.output i⟩

theorem outer_bijective : Function.Bijective p.outer := by
  constructor
  · intro i j h
    have e := congrArg (fun z => p.toSeating.ends.symm z.val) h
    cases i <;> cases j <;> simp [outer] at e <;> simp [e]
  · rintro ⟨a, ha⟩
    obtain ⟨t, rfl⟩ := p.toSeating.ends.surjective a
    rcases t with (i|e)|(i|e)
    · exact ⟨.inl i, rfl⟩
    · rw [(p.internal e).1] at ha
      contradiction
    · exact ⟨.inr i, rfl⟩
    · rw [((p.internal e).symm p.proper).1] at ha
      contradiction

def boundary := Equiv.ofBijective p.outer p.outer_bijective

@[simp] theorem exterior_boundary (a : Val x) (b : Val y) (i : slots x ⊕ slots y) :
    p.exterior a b (p.boundary i) = Sum.elim (bits x a) (bits y b) i := by
  cases i <;> simp [boundary, outer, exterior, read_end]

include p in
theorem exposed_card : Fintype.card (S.exposed r) = wd x + wd y := by
  rw [← Fintype.card_congr p.boundary, Fintype.card_sum, card_slots, card_slots]

include p in
theorem fits {V k : ℕ} (h : 2 ^ S.m + wd x + wd y ≤ V) (hl : ∀ i, S.load r i ≤ 2 ^ k) :
    S.Fits r V k := by
  refine ⟨le_trans ?_ h, hl⟩
  have he : ∑ i, S.load r i = wd x + wd y := by
    rw [← p.exposed_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (S.owner r))]
    exact Fintype.card_sigma.symm
  calc
    _ ≤ ∑ i, (1 + S.load r i) := Finset.sum_le_sum fun i _ => by omega
    _ = _ := by simp [Finset.sum_add_distrib, he, add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end


