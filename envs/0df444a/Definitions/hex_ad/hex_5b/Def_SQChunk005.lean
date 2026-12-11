-- Prove2me | Definitions.hex_ad.hex_5b.Def_SQChunk005
-- name    : SQChunk005
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:04:23.471265+00:00
-- url     : https://prove2.me/theorems/ad5b5e87-2f6f-5e0e-873a-d567e04fc050
-- title:
--   Square exponentiation chunk 05
-- statement:
--   Chunk 05 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk004.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_05.metadata.json.

import Definitions.hex_fc.hex_07.Def_SQChunk000
import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Bilinearize -/
/-!
# Bilinearization in the rational function field

Track the matrix of mixed left/right partials of each available wire. A gate
enlarges a common spanning family by at most two outer products. Work at the
generic point, so division never requires choosing a regular point in the
ground field. This also avoids polarization in characteristic two.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {I J K : ℕ}

private abbrev Factors (F : Type*) [Field F] (I J K : ℕ) :=
  (Pos I K → Rat F I J K) × (Pos K J → Rat F I J K)

private def outer (v : Factors F I J K) (i : Pos I K) (j : Pos K J) : Rat F I J K := v.1 i * v.2 j

private def cross (x y : Rat F I J K) : Factors F I J K :=
  (fun i => partialD (.inl i) x, fun j => partialD (.inr j) y)

private def mixed (x : Rat F I J K) (i : Pos I K) (j : Pos K J) : Rat F I J K :=
  partialD (.inl i) (partialD (.inr j) x)

private theorem mixed_mul (x y : Rat F I J K) :
    mixed (x * y) = y • mixed x + (x • mixed y + (outer (cross x y) + outer (cross y x))) := by
  funext i j
  simp only [mixed, Derivation.leibniz, smul_eq_mul, map_add, Pi.add_apply,
    Pi.smul_apply, outer, cross]
  ring

private theorem mixed_output (i : Pos I K) (j : Pos K J) (p : Pos I J) :
    mixed (output F p) i j =
      if i.1 = p.1 ∧ i.2 = j.1 ∧ j.2 = p.2 then 1 else 0 := by
  have hy : partialD (.inr j) (output F p) =
      if j.2 = p.2 then input F (.inl (p.1, j.1)) else 0 := by
    by_cases h : j.2 = p.2 <;>
      simp [output, map_sum, Derivation.leibniz, smul_eq_mul, input, partialD_X,
        Prod.ext_iff, h, mul_ite]
  rw [mixed, hy]
  by_cases h : j.2 = p.2 <;> simp [h, input, partialD_X, Prod.ext_iff]

private def Covered (T : Set (Rat F I J K)) (d : ℕ) : Prop :=
  ∃ v : Fin d → Factors F I J K, ∀ x ∈ T,
    mixed x ∈ Submodule.span (Rat F I J K) (Set.range fun i => outer (v i))

private theorem Covered.step {T : Set (Rat F I J K)} {d : ℕ} (h : Covered T d)
    {z : Rat F I J K} (a b : Rat F I J K)
    (hz : ∀ U : Submodule (Rat F I J K) (Pos I K → Pos K J → Rat F I J K),
      (∀ x ∈ T, mixed x ∈ U) → outer (cross a b) ∈ U → outer (cross b a) ∈ U → mixed z ∈ U) :
    Covered (insert z T) (d + 2) := by
  obtain ⟨v, hv⟩ := h
  let w : Fin (d + 2) → Factors F I J K := Fin.cons (cross a b) (Fin.cons (cross b a) v)
  let U := Submodule.span (Rat F I J K) (Set.range fun i => outer (w i))
  have hw (i) : outer (w i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
  have hold : Submodule.span (Rat F I J K) (Set.range fun i => outer (v i)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa [w] using hw i.succ.succ
  refine ⟨w, ?_⟩
  rintro x (rfl | hx)
  · exact hz U (fun x hx => hold (hv x hx)) (hw 0) (hw (Fin.succ 0))
  · exact hold (hv x hx)

private theorem covered_build {m : ℕ} {T : Set (Rat F I J K)}
    (h : Build (initial F I J K) m T) : Covered T (2 * m) := by
  induction h with
  | nil =>
    refine ⟨Fin.elim0, fun x hx => ?_⟩
    have hz : mixed x = 0 := by
      funext i j
      rcases hx with ⟨c, rfl⟩ | ⟨k, rfl⟩
      · simp [mixed]
      · simp only [mixed, input, partialD_X]
        split_ifs <;> simp
    rw [hz]
    exact Submodule.zero_mem _
  | @add m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu _ _
    have he : mixed (x + y) = mixed x + mixed y := by funext i j; simp [mixed]
    rw [he]
    exact U.add_mem (hu x hx) (hu y hy)
  | @sub m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu _ _
    have he : mixed (x - y) = mixed x - mixed y := by funext i j; simp [mixed]
    rw [he]
    exact U.sub_mem (hu x hx) (hu y hy)
  | @mul m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu ha hb
    rw [mixed_mul]
    exact U.add_mem (U.smul_mem y (hu x hx)) (U.add_mem (U.smul_mem x (hu y hy)) (U.add_mem ha hb))
  | @div m T x y _ hx hy hne ih =>
    apply ih.step (x / y) y
    intro U hu ha hb
    have hm : mixed ((x / y) * y) ∈ U := by rw [div_mul_cancel₀ _ hne]; exact hu x hx
    rw [mixed_mul] at hm
    have hr := U.sub_mem hm (U.add_mem (U.smul_mem (x / y) (hu y hy)) (U.add_mem ha hb))
    rw [add_sub_cancel_right] at hr
    simpa [smul_smul, hne] using U.smul_mem y⁻¹ hr

/-- The multiplication tensor has rank at most twice the arithmetic cost over
the rational function field of the inputs. -/
theorem bilinearize {m : ℕ} (h : Computes F I J K m) : RankLE (Rat F I J K) I J K (2 * m) := by
  obtain ⟨T, hT, hout⟩ := h
  obtain ⟨v, hv⟩ := covered_build hT
  have hc (p : Pos I J) := (Submodule.mem_span_range_iff_exists_fun _).mp (hv _ (hout p))
  choose c he using hc
  refine ⟨fun l => (v l).1, fun l => (v l).2, fun l p => c p l, ?_⟩
  intro i j p
  rw [← mixed_output i j p, ← he p]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem bilinearize {F : Type*} [Field F] {n m : ℕ} (h : Computes F n m) :
    RankLE (Rat F n) n (2 * m) :=
  Rectangle.bilinearize h

end OAI.LinearAlgebra.MatrixExponent

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Integral.Model -/
/-! Division-free circuits computing formal polynomial identities over a ring. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral

abbrev Pos := Rectangle.Pos
abbrev Var := Rectangle.Var
abbrev Poly (F : Type*) [CommRing F] (i j k : ℕ) := MvPolynomial (Var i j k) F
abbrev side := Rectangle.side

abbrev input (F : Type*) [CommRing F] {i j k : ℕ} (x : Var i j k) : Poly F i j k :=
  MvPolynomial.X x

inductive Build {K : Type*} [CommRing K] (S : Set K) : ℕ → Set K → Prop
  | nil : Build S 0 S
  | add {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x + y) T)
  | sub {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x - y) T)
  | mul {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x * y) T)

def initial (F : Type*) [CommRing F] (i j k : ℕ) : Set (Poly F i j k) :=
  Set.range (algebraMap F (Poly F i j k)) ∪ Set.range (input F)

def output (F : Type*) [CommRing F] {i j k : ℕ} (p : Pos i j) : Poly F i j k :=
  ∑ l : Fin k, input F (.inl (p.1, l)) * input F (.inr (l, p.2))

def Computes (F : Type*) [CommRing F] (i j k m : ℕ) : Prop :=
  ∃ T, Build (initial F i j k) m T ∧ ∀ p : Pos i j, output F p ∈ T

def Admissible (F : Type*) [CommRing F] (a b c s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F (side n a) (side n b) (side n c) m ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)

def exponent (F : Type*) [CommRing F] (a b c : ℝ) : ℝ := sInf {s | Admissible F a b c s}

def Rank (F : Type*) [CommRing F] (i j k r : ℕ) : Prop :=
  ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

end OAI.LinearAlgebra.MatrixExponent.Integral

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.BlockProducts -/
/-!
# Applying a scalar rank decomposition to blocks

The coefficients belong to the base ring. The input entries may live in an
algebra, in particular the polynomial ring of a smaller padded input.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] {i j k r d e f : ℕ}

def joinPos (z : Pos i j) (p : Pos d e) : Pos (i * d) (j * e) :=
  (finProdFinEquiv (z.1, p.1), finProdFinEquiv (z.2, p.2))

def mm (X : Pos i k → K) (Y : Pos k j → K) (p : Pos i j) : K :=
  ∑ l, X (p.1, l) * Y (l, p.2)

def linBlock (a : Pos i j → F) (X : Pos (i * d) (j * e) → K) (p : Pos d e) : K :=
  ∑ z, algebraMap F K (a z) * X (joinPos z p)

private theorem eval_formula (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F)
    (c : Fin r → Pos i j → F) (h : ∀ x y z, ∑ l, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0)
    (v : Pos i k → K) (w : Pos k j → K) (z : Pos i j) :
    ∑ l, algebraMap F K (c l z) *
      ((∑ x, algebraMap F K (a l x) * v x) * (∑ y, algebraMap F K (b l y) * w y)) =
      mm v w z := by
  classical
  calc
    _ = ∑ l, ∑ x, ∑ y, algebraMap F K (a l x * b l y * c l z) * v x * w y := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum, map_mul, mul_comm, mul_left_comm]
    _ = ∑ x, ∑ y, algebraMap F K (∑ l, a l x * b l y * c l z) * v x * w y := by
      simp only [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = mm v w z := by
      simp [h, apply_ite, ite_mul, ite_and, Fintype.sum_prod_type, Finset.sum_ite_irrel, mm]

theorem block_formula (h : Integral.Rank F i j k r) :
    ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
      ∀ (X : Pos (i * d) (k * f) → K) (Y : Pos (k * f) (j * e) → K)
        (z : Pos i j) (p : Pos d e),
      mm X Y (joinPos z p) =
        ∑ l, algebraMap F K (c l z) * mm (linBlock (a l) X) (linBlock (b l) Y) p := by
  obtain ⟨a, b, c, habc⟩ := h
  refine ⟨a, b, c, ?_⟩
  intro X Y z p
  simp only [mm, Finset.mul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact (eval_formula a b c habc (fun x => X (joinPos x (p.1, l)))
    (fun y => Y (joinPos y (l, p.2))) z).symm

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n r d : ℕ}

abbrev joinPos (z : Pos n) (p : Pos d) : Pos (n * d) := Rectangle.joinPos z p

abbrev mm (X Y : Pos n → K) (p : Pos n) : K := Rectangle.mm X Y p

abbrev linBlock (a : Pos n → F) (X : Pos (n * d) → K) (p : Pos d) : K :=
  Rectangle.linBlock a X p

theorem block_formula (h : RankLE F n r) :
    ∃ a b c : Fin r → Pos n → F, ∀ (X Y : Pos (n * d) → K) (z : Pos n) (p : Pos d),
      mm X Y (joinPos z p) =
        ∑ i, algebraMap F K (c i z) * mm (linBlock (a i) X) (linBlock (b i) Y) p :=
  Rectangle.block_formula h

end OAI.LinearAlgebra.MatrixExponent

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Integral.Nodes -/
/-!
# Integral nodes for arbitrarily long interpolation

Adjoin a root of X ∏ (X^j − 1) − 1. Its first powers are
units with pairwise unit differences.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral
open Finset Polynomial

abbrev O := ↥(integralClosure ℤ (AlgebraicClosure ℚ))

private theorem root (p : Polynomial ℤ) (hp : p.Monic) (hd : 0 < p.degree) :
    ∃ x : O, aeval x p = 1 := by
  let K := AlgebraicClosure ℚ
  have hdeg : (1 : Polynomial ℤ).degree < p.degree := by simpa using hd
  have hmon := hp.sub_of_left hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero K (p - 1)
    (by rw [degree_sub_eq_left_of_degree_lt hdeg]; exact hd.ne')
  let x : O := ⟨z, p - 1, hmon, hz⟩
  refine ⟨x, ?_⟩
  apply (FaithfulSMul.algebraMap_injective O K)
  rw [← aeval_algebraMap_apply, map_one]
  change aeval z p = 1
  simpa only [map_sub, map_one, sub_eq_zero] using hz

private theorem exceptional (n : ℕ) :
    ∃ x : O, IsUnit x ∧ ∀ j : ℕ, 0 < j → j ≤ n → IsUnit (x ^ j - 1) := by
  let P : Polynomial ℤ := X * ∏ j ∈ Icc 1 n, (X ^ j - 1)
  have hP : P.Monic := monic_X.mul (monic_prod_of_monic _ _ (by
    intro j hj
    exact (monic_X.pow j).sub_of_left (by
      rw [degree_one, degree_X_pow]
      exact_mod_cast (mem_Icc.mp hj).1)))
  have hdeg : 0 < P.degree := degree_pos_of_root hP.ne_zero (show P.IsRoot 0 by simp [P, IsRoot])
  obtain ⟨a, ha⟩ := root P hP hdeg
  simp only [P, map_mul, map_prod, map_sub, map_one, map_pow, aeval_X] at ha
  refine ⟨a, isUnit_of_dvd_one ⟨_, ha.symm⟩, fun j hj hj' => ?_⟩
  apply isUnit_of_dvd_one
  apply dvd_trans (dvd_prod_of_mem (fun i => a ^ i - 1) (mem_Icc.mpr ⟨hj, hj'⟩))
  exact ⟨a, by rw [mul_comm]; exact ha.symm⟩

theorem nodes (n : ℕ) : ∃ x : O, IsUnit x ∧
    IsUnit (Matrix.vandermonde (fun i : Fin n => x ^ i.val)).det := by
  obtain ⟨x, hx, he⟩ := exceptional n
  refine ⟨x, hx, ?_⟩
  rw [Matrix.det_vandermonde]
  apply IsUnit.prod_iff.mpr
  intro i _
  apply IsUnit.prod_iff.mpr
  intro j hj
  have hij : i < j := mem_Ioi.mp hj
  rw [show x ^ j.val - x ^ i.val = x ^ i.val * (x ^ (j.val - i.val) - 1) by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hij.le]]
  exact (hx.pow _).mul (he _ (by omega) (by omega))

end OAI.LinearAlgebra.MatrixExponent.Integral
end

section
/-! # Interpreting a ring circuit along a homomorphism into a field -/

namespace OAI.LinearAlgebra.MatrixExponent.Integral

variable {A F : Type*} [CommRing A] [Field F] {i j k m : ℕ} {a b c s : ℝ}

theorem Build.map {R : Type*} [CommRing R] {S T : Set A} {U : Set R} (h : Build S m T) (f : A →+* R)
    (hu : ∀ x ∈ S, f x ∈ U) : ∃ V, Build U m V ∧ ∀ x ∈ T, f x ∈ V := by
  induction h with
  | nil => exact ⟨U, .nil, hu⟩
  | add _ hx hy ih =>
    obtain ⟨V, h, hV⟩ := ih
    exact ⟨_, h.add (hV _ hx) (hV _ hy), by simpa only [Set.forall_mem_insert, map_add] using
      ⟨Set.mem_insert _ _, fun x hx => Set.mem_insert_of_mem _ (hV x hx)⟩⟩
  | sub _ hx hy ih =>
    obtain ⟨V, h, hV⟩ := ih
    exact ⟨_, h.sub (hV _ hx) (hV _ hy), by simpa only [Set.forall_mem_insert, map_sub] using
      ⟨Set.mem_insert _ _, fun x hx => Set.mem_insert_of_mem _ (hV x hx)⟩⟩
  | mul _ hx hy ih =>
    obtain ⟨V, h, hV⟩ := ih
    exact ⟨_, h.mul (hV _ hx) (hV _ hy), by simpa only [Set.forall_mem_insert, map_mul] using
      ⟨Set.mem_insert _ _, fun x hx => Set.mem_insert_of_mem _ (hV x hx)⟩⟩

theorem Build.embed {S T : Set F} (h : Build S m T) : MatrixExponent.Build S m T := by
  induction h with
  | nil => exact .nil
  | add _ hx hy ih => exact ih.add hx hy
  | sub _ hx hy ih => exact ih.sub hx hy
  | mul _ hx hy ih => exact ih.mul hx hy

theorem Computes.field (h : Computes A i j k m) (f : A →+* F) : Rectangle.Computes F i j k m := by
  let g := MvPolynomial.eval₂Hom ((algebraMap F (Rectangle.Rat F i j k)).comp f) (Rectangle.input F)
  have he (u : Var i j k) : g (input A u) = Rectangle.input F u := by simp [g, input]
  obtain ⟨T, hT, ho⟩ := h
  obtain ⟨V, hV, hf⟩ := hT.map (U := Rectangle.initial F i j k) g (by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · left
      exact ⟨f x, by simp [g]⟩
    · right
      exact ⟨x, (he _).symm⟩)
  refine ⟨V, hV.embed, fun p => ?_⟩
  simpa only [output, Rectangle.output, map_sum, map_mul, he] using hf _ (ho p)

theorem Admissible.field (h : Admissible A a b c s) (f : A →+* F) : Rectangle.Admissible F a b c s := by
  intro ε hε
  obtain ⟨C, hC, hf⟩ := h ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨m, hm, hcost⟩ := hf n hn
  exact ⟨m, hm.field f, hcost⟩

end OAI.LinearAlgebra.MatrixExponent.Integral
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.CircuitCost -/
/-!
# Composition and costs of straight-line circuits
-/

namespace OAI.LinearAlgebra.MatrixExponent

variable {K : Type*} [CommRing K] {S S' T T' U : Set K} {m n : ℕ}

private theorem Integral.Build.retains (h : Integral.Build S m T) : S ⊆ T := by
  induction h with
  | nil => exact Set.Subset.rfl
  | add _ _ _ ih | sub _ _ _ ih | mul _ _ _ ih =>
    exact ih.trans (Set.subset_insert _ _)

/-- Replay a circuit after any computation making its inputs available. -/
private theorem Integral.Build.append (h : Integral.Build S m T) (g : Integral.Build T' n U) (ht : T' ⊆ T) :
    ∃ V, Integral.Build S (m + n) V ∧ U ⊆ V := by
  induction g with
  | nil => exact ⟨T, h, ht⟩
  | add _ hx hy ih =>
    obtain ⟨V, hV, hv⟩ := ih
    exact ⟨_, hV.add (hv hx) (hv hy), Set.insert_subset_insert hv⟩
  | sub _ hx hy ih =>
    obtain ⟨V, hV, hv⟩ := ih
    exact ⟨_, hV.sub (hv hx) (hv hy), Set.insert_subset_insert hv⟩
  | mul _ hx hy ih =>
    obtain ⟨V, hV, hv⟩ := ih
    exact ⟨_, hV.mul (hv hx) (hv hy), Set.insert_subset_insert hv⟩

/-- A cost bound on producing a set of values. The registers may contain
additional intermediate values. -/
def CanMake (S : Set K) (m : ℕ) (T : Set K) : Prop :=
  ∃ c ≤ m, ∃ U, Integral.Build S c U ∧ T ⊆ U

namespace CanMake

theorem of_subset (h : T ⊆ S) : CanMake S 0 T :=
  ⟨0, le_rfl, S, .nil, h⟩

theorem mono_cost (h : CanMake S m T) (hc : m ≤ n) : CanMake S n T := by
  obtain ⟨c, hc', V, hv, ht⟩ := h
  exact ⟨c, hc'.trans hc, V, hv, ht⟩

theorem mono_output (h : CanMake S m T) (ht : T' ⊆ T) : CanMake S m T' := by
  obtain ⟨c, hc, V, hv, ht'⟩ := h
  exact ⟨c, hc, V, hv, ht.trans ht'⟩

theorem trans (h : CanMake S m T) (g : CanMake T n U) : CanMake S (m + n) U := by
  obtain ⟨a, ha, A, hA, hT⟩ := h
  obtain ⟨b, hb, B, hB, hU⟩ := g
  obtain ⟨V, hV, hv⟩ := hA.append hB hT
  exact ⟨a + b, Nat.add_le_add ha hb, V, hV, hU.trans hv⟩

theorem mono_input (h : CanMake S m T) (hs : S ⊆ S') : CanMake S' m T := by
  simpa using (of_subset hs).trans h

theorem keep (h : CanMake S m T) : CanMake S m (S ∪ T) := by
  obtain ⟨c, hc, V, hv, ht⟩ := h
  exact ⟨c, hc, V, hv, Set.union_subset hv.retains ht⟩

theorem union (h : CanMake S m T) (g : CanMake S n U) : CanMake S (m + n) (T ∪ U) := by
  have g' : CanMake (S ∪ T) n U := g.mono_input Set.subset_union_left
  exact (h.keep.trans g'.keep).mono_output (Set.union_subset_union_left U Set.subset_union_right)

theorem iUnion {ι : Type*} [Fintype ι] {T : ι → Set K}
    (h : ∀ i, CanMake S m (T i)) : CanMake S (Fintype.card ι * m) (⋃ i, T i) := by
  classical
  have aux (s : Finset ι) : CanMake S (s.card * m) (⋃ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty => simpa using of_subset (Set.empty_subset S)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, add_comm]
      simpa using (h i).union ih
  simpa using aux Finset.univ

theorem range {ι : Type*} [Fintype ι] {f : ι → K}
    (h : ∀ i, CanMake S m {f i}) : CanMake S (Fintype.card ι * m) (Set.range f) := by
  refine (iUnion h).mono_output ?_
  rintro _ ⟨i, rfl⟩
  exact Set.mem_iUnion_of_mem i rfl

theorem mul {x y : K} (hx : x ∈ S) (hy : y ∈ S) : CanMake S 1 {x * y} :=
  ⟨1, le_rfl, _, Integral.Build.nil.mul hx hy, Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

theorem add {x y : K} (hx : x ∈ S) (hy : y ∈ S) : CanMake S 1 {x + y} :=
  ⟨1, le_rfl, _, Integral.Build.nil.add hx hy, Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

/-- Two operations per term suffice, including the first addition to zero. -/
theorem linear {ι : Type*} [Fintype ι] {a x : ι → K}
    (h0 : 0 ∈ S) (ha : ∀ i, a i ∈ S) (hx : ∀ i, x i ∈ S) :
    CanMake S (Fintype.card ι * 2) {∑ i, a i * x i} := by
  classical
  have aux (s : Finset ι) : CanMake S (s.card * 2) {∑ i ∈ s, a i * x i} := by
    induction s using Finset.induction_on with
    | empty => simpa using of_subset (Set.singleton_subset_iff.mpr h0)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Finset.sum_insert hi]
      exact (ih.union (mul (ha i) (hx i))).trans (add (Or.inr rfl) (Or.inl rfl))
  exact aux Finset.univ

end CanMake
end OAI.LinearAlgebra.MatrixExponent

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.BlockRecursion -/
/-!
# Recursion on blocks and zero padding

A recursive call may have inputs that are already computed values. Work over
an arbitrary algebra `K` with only the constants of `F` supplied for free,
then instantiate `K` with the polynomial ring of the padded problem.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

private def Multiplies (F K : Type*) [CommRing F] [CommRing K] [Algebra F K]
    (i j k cost : ℕ) : Prop :=
  ∀ (S : Set K) (X : Pos i k → K) (Y : Pos k j → K), (∀ x, algebraMap F K x ∈ S) →
    (∀ p, X p ∈ S) → (∀ p, Y p ∈ S) → CanMake S cost (Set.range (mm X Y))

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]

private lemma multiplies_one : Multiplies F K 1 1 1 1 := by
  intro S X Y _ hX hY
  refine (CanMake.mul (hX (0, 0)) (hY (0, 0))).mono_output ?_
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim p (0, 0)]
  simp [mm]

private lemma joinPos_surj {i j d e : ℕ} (u : Pos (i * d) (j * e)) :
    ∃ z p, joinPos z p = u := by
  obtain ⟨⟨x, x'⟩, hx⟩ := finProdFinEquiv.surjective u.1
  obtain ⟨⟨y, y'⟩, hy⟩ := finProdFinEquiv.surjective u.2
  exact ⟨(x, y), (x', y'), Prod.ext hx hy⟩

/-- First form two families of linear combinations, then compute and
recombine the `r` smaller matrix products. -/
private lemma multiplies_step {i j k r d e f cost : ℕ} (h : Integral.Rank F i j k r)
    (ih : Multiplies F K d e f cost) :
    Multiplies F K (i * d) (j * e) (k * f)
      (r * cost + 2 * r * (i * j * (d * e) + i * k * (d * f) + j * k * (e * f))) := by
  intro S X Y hS hX hY
  obtain ⟨a, b, c, hc⟩ := block_formula (K := K) (d := d) (e := e) (f := f) h
  have h0 : (0 : K) ∈ S := by simpa using hS 0
  let A l := linBlock (a l) X
  let B l := linBlock (b l) Y
  have prep {n m u v : ℕ} (g : Fin r → Pos n m → F) (Z : Pos (n * u) (m * v) → K)
      (hZ : ∀ p, Z p ∈ S) :
      CanMake S (r * (u * v * (n * m * 2))) (⋃ l, Set.range (linBlock (g l) Z)) := by
    have entry (l : Fin r) (p : Pos u v) :
        CanMake S (Fintype.card (Pos n m) * 2) {linBlock (g l) Z p} :=
      CanMake.linear h0 (fun z => hS (g l z)) (fun z => hZ (joinPos z p))
    simpa only [Pos, Fintype.card_prod, Fintype.card_fin] using
      CanMake.iUnion (fun l => CanMake.range (entry l))
  let T := S ∪ ((⋃ l, Set.range (A l)) ∪ (⋃ l, Set.range (B l)))
  have prod (l : Fin r) : CanMake T cost (Set.range (mm (A l) (B l))) :=
    ih T (A l) (B l) (fun x => Or.inl (hS x))
      (fun p => Or.inr (Or.inl (Set.mem_iUnion_of_mem l ⟨p, rfl⟩)))
      (fun p => Or.inr (Or.inr (Set.mem_iUnion_of_mem l ⟨p, rfl⟩)))
  let U := T ∪ (⋃ l, Set.range (mm (A l) (B l)))
  have finish (u : Pos (i * d) (j * e)) : CanMake U (Fintype.card (Fin r) * 2) {mm X Y u} := by
    obtain ⟨z, p, rfl⟩ := joinPos_surj u
    rw [hc]
    exact CanMake.linear (Or.inl (Or.inl h0)) (fun l => Or.inl (Or.inl (hS (c l z))))
      (fun l => Or.inr (Set.mem_iUnion_of_mem l ⟨p, rfl⟩))
  have start := ((prep a X hX).union (prep b Y hY)).keep
  have whole := (start.trans (CanMake.iUnion prod).keep).trans (CanMake.range finish)
  refine whole.mono_cost ?_
  simp only [Pos, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

private def pad {i j : ℕ} (d e : ℕ) (X : Pos i j → K) (p : Pos (i + d) (j + e)) : K :=
  if h : p.1.val < i ∧ p.2.val < j then X (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩) else 0

private lemma multiplies_smaller {i j k u v w cost : ℕ} (hi : i ≤ u) (hj : j ≤ v) (hk : k ≤ w)
    (h : Multiplies F K u v w cost) : Multiplies F K i j k cost := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hk
  intro S X Y hS hX hY
  have hpad {m n a b : ℕ} (Z : Pos m n → K) (hZ : ∀ p, Z p ∈ S) (p : Pos (m + a) (n + b)) :
      pad a b Z p ∈ S := by
    unfold pad
    split
    · exact hZ _
    · simpa using hS 0
  refine (h S (pad d f X) (pad f e Y) hS (hpad X hX) (hpad Y hY)).mono_output ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  refine ⟨(Fin.castAdd d x, Fin.castAdd e y), ?_⟩
  simp [mm, Fin.sum_univ_add, pad]

private def powerCost (i j k r : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => r * powerCost i j k r t + 2 * r * (i * j * (i * j) ^ t + i * k * (i * k) ^ t + j * k * (j * k) ^ t)

private lemma multiplies_power {i j k r : ℕ} (h : Integral.Rank F i j k r) (t : ℕ) :
    Multiplies F K (i ^ t) (j ^ t) (k ^ t) (powerCost i j k r t) := by
  induction t with
  | zero => simpa only [pow_zero, powerCost] using (multiplies_one (F := F) (K := K))
  | succ t ih => simpa only [powerCost, pow_succ', mul_pow] using multiplies_step h ih

/-- A rank witness gives a cost recurrence valid up to each power of the
block dimensions. The overhead grows with the largest of the three areas. -/
theorem integral_power_cost {i j k r : ℕ} (h : Integral.Rank F i j k r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ t, a (t + 1) ≤ r * a t + D * (max (i * j) (max (i * k) (j * k))) ^ t) ∧
      ∀ t I J K : ℕ, I ≤ i ^ t → J ≤ j ^ t → K ≤ k ^ t → ∃ m, Integral.Computes F I J K m ∧ m ≤ a t := by
  refine ⟨2 * r * (i * j + i * k + j * k), powerCost i j k r, ?_, ?_⟩
  · intro t
    rw [powerCost, mul_assoc (2 * r), add_mul, add_mul]
    gcongr <;> omega
  · intro t I J K hI hJ hK
    have hmul := multiplies_smaller hI hJ hK (multiplies_power (K := Integral.Poly F I J K) h t)
    obtain ⟨m, hm, T, hT, hout⟩ :=
      hmul (Integral.initial F I J K) (fun p => Integral.input F (.inl p)) (fun p => Integral.input F (.inr p))
        (fun x => Or.inl ⟨x, rfl⟩) (fun p => Or.inr ⟨.inl p, rfl⟩)
        (fun p => Or.inr ⟨.inr p, rfl⟩)
    exact ⟨m, ⟨T, hT, fun p => hout ⟨p, rfl⟩⟩, hm⟩

theorem power_cost {F : Type*} [Field F] {i j k r : ℕ} (h : RankLE F i j k r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ t, a (t + 1) ≤ r * a t + D * (max (i * j) (max (i * k) (j * k))) ^ t) ∧
      ∀ t I J K : ℕ, I ≤ i ^ t → J ≤ j ^ t → K ≤ k ^ t → ∃ m, Computes F I J K m ∧ m ≤ a t := by
  obtain ⟨D, a, hstep, hpad⟩ := integral_power_cost h
  refine ⟨D, a, hstep, fun t I J K hI hJ hK => ?_⟩
  obtain ⟨m, hm, hcost⟩ := hpad t I J K hI hJ hK
  exact ⟨m, hm.field (RingHom.id F), hcost⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem power_cost {F : Type*} [Field F] {n r : ℕ} (h : RankLE F n r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ j, a (j + 1) ≤ r * a j + D * (n ^ j) ^ 2) ∧
      ∀ j m : ℕ, m ≤ n ^ j → ∃ t, Computes F m t ∧ t ≤ a j := by
  obtain ⟨D, a, hstep, hpad⟩ := Rectangle.power_cost h
  refine ⟨D, a, ?_, fun j m hm => hpad j m m m hm hm hm⟩
  simpa only [max_self, mul_pow, pow_two] using hstep

end OAI.LinearAlgebra.MatrixExponent


