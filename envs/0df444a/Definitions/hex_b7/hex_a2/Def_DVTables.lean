-- Prove2me | Definitions.hex_b7.hex_a2.Def_DVTables
-- name    : DVTables
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:40:24.415536+00:00
-- url     : https://prove2.me/theorems/b7a28a35-07bd-542b-abad-72bb63791ffa
-- title:
--   Exact Choi tables and positive matrix certificates
-- statement:
--   Finite arrays encode the real and imaginary parts of a Choi matrix by signed fractions. The table operations implement reindexing, tensor products, sums and complements. Gram matrices certify positivity, and an isometry extends to a unitary on the padded space.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.ChoiCoding, Delayed.Proof.ControlBlocks, Delayed.Proof.FlatRegister, Delayed.Proof.LabelChoi.

import Definitions.hex_5d.hex_4c.Def_DVChannels
import Definitions.hex_43.hex_6d.Def_DVGrid
import Definitions.hex_1e.hex_83.Def_DVQuantum
import Definitions.hex_ec.hex_0f.Def_DVRational
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Basic

section

/- Delayed.Proof.ChoiCoding -/
/-!
# Meaning of the Choi output algorithm

The matrix-unit test applies to rectangular maps. On the square channels of
Theorem 1 we also check the range of the codes and uniqueness of the decoded maps.
Different Kraus representations are permitted.
-/

set_option autoImplicit false
open Nonadditivity.Channels

namespace Delayed.Proof

theorem map_eq_of_matrix_units {ι ο κ κ' : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ] [Fintype κ']
    (T : KrausChannel ι ο κ) (S : KrausChannel ι ο κ')
    (h : ∀ i j, T.map (Matrix.single i j 1) = S.map (Matrix.single i j 1)) :
    T.map = S.map := by
  funext X
  induction X using Matrix.induction_on' with
  | h_zero => rw [T.map_zero, S.map_zero]
  | h_add X Y hx hy => rw [T.map_add, S.map_add, hx, hy]
  | h_std_basis i j z =>
    have he : Matrix.single i j z = z • (Matrix.single i j 1 : Matrix ι ι ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, T.map_smul, S.map_smul, h]

variable {d f f' : ℕ}

theorem choi_code_determines_map (T : KrausChannel (Fin d) (Fin d) (Fin f))
    (S : KrausChannel (Fin d) (Fin d) (Fin f'))
    {c : ℕ × ℕ × ℕ × ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (ht : encodesChoi T c) (hs : encodesChoi S c) : T.map = S.map := by
  apply map_eq_of_matrix_units
  intro i j
  ext a b
  apply Complex.ext
  · exact (ht i j a b).1.trans (hs i j a b).1.symm
  · exact (ht i j a b).2.trans (hs i j a b).2.symm

private theorem rational_code (q : ℚ) :
    ∃ c : ℕ × ℕ × ℕ, ((c.1 : ℚ) - c.2.1) / ((c.2.2 : ℚ) + 1) = q := by
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have hnum : ((q.num.toNat : ℤ) - (-q.num).toNat) = q.num := by omega
  have hden : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  have h₁ : ((q.num.toNat : ℚ) - (-q.num).toNat) = q.num := by exact_mod_cast hnum
  have h₂ : ((↑(q.den - 1) : ℚ) + 1) = q.den := by exact_mod_cast hden
  dsimp only
  rw [h₁, h₂, Rat.num_div_den]

/-- Pointwise existence of a table amounts to rationality. Uniform
computability of that table is a separate obligation in Theorem 1. -/
theorem has_choi_code_iff (T : KrausChannel (Fin d) (Fin d) (Fin f)) :
    (∃ c, encodesChoi T c) ↔ ∀ i j a b : Fin d, ∃ r s : ℚ,
      (T.map (Matrix.single i j 1) a b).re = (r : ℝ) ∧
      (T.map (Matrix.single i j 1) a b).im = (s : ℝ) := by
  constructor
  · rintro ⟨c, hc⟩ i j a b
    exact ⟨_, _, hc i j a b⟩
  · intro h
    choose r s hrs using h
    choose code hcode using rational_code
    refine ⟨fun p => if h : p.1 < d ∧ p.2.1 < d ∧ p.2.2.1 < d ∧ p.2.2.2 < d then
      (code (r ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ ⟨_, h.2.2.2⟩),
       code (s ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ ⟨_, h.2.2.2⟩))
      else ((0, 0, 0), (0, 0, 0)), ?_⟩
    intro i j a b
    simp only [i.isLt, j.isLt, a.isLt, b.isLt, and_self, ↓reduceDIte, Fin.eta, hcode]
    exact hrs i j a b

end Delayed.Proof

end

section

/- Delayed.Proof.ControlBlocks -/
/-!
# Diagonal blocks of an amplified channel

The formulas apply to all matrices. In particular the depolarizing
identity on a classical register can be tensored with the identity
on data entangled with that register.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped Kronecker Matrix

namespace Delayed.Proof

variable {ζ ι κ : Type} [Fintype ζ] [DecidableEq ζ] [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem selector_tensor (z : ζ) (A : Matrix ζ ζ ℂ) (X : Matrix ι ι ℂ) :
    selector z * (A ⊗ₖ X) * (selector z)ᴴ = A z z • X := by
  ext i j : 1
  simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply]

theorem selector_amplify (T : KrausChannel ι ι κ) (z : ζ) (X : Matrix (ζ × ι) (ζ × ι) ℂ) :
    selector z * (T.amplify ζ).map X * (selector z)ᴴ =
      T.map (selector z * X * (selector z)ᴴ) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy =>
    simp only [KrausChannel.map_add, Matrix.mul_add, Matrix.add_mul, hx, hy]
  | h_std_basis i j c =>
    obtain ⟨a, i⟩ := i
    obtain ⟨b, j⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single, amplify, tensor_map, identity_map,
      selector_tensor, selector_tensor, KrausChannel.map_smul]

theorem reset_first_map [Nonempty ζ] (S : KrausChannel ζ ζ κ)
    (h : ∀ A, S.map A = A.trace • (maximallyMixed ζ).matrix)
    (X : Matrix (ζ × ι) (ζ × ι) ℂ) :
    (S.tensor identity).map X =
      (maximallyMixed ζ).matrix ⊗ₖ (∑ z : ζ, selector z * X * (selector z)ᴴ) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy =>
    simp only [KrausChannel.map_add, Matrix.mul_add, Matrix.add_mul, hx, hy,
      Finset.sum_add_distrib, Matrix.kronecker_add]
  | h_std_basis i j c =>
    obtain ⟨a, i⟩ := i
    obtain ⟨b, j⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single, tensor_map, identity_map, h]
    simp only [selector_tensor, ← Finset.sum_smul, Matrix.smul_kronecker, Matrix.kronecker_smul]
    rfl

end Delayed.Proof

end

section

/- Delayed.Proof.FlatRegister -/
/-!
# Appending an independent uniform register

The register is the first output factor. Its basis index is also the first
Kraus index, so tracing out the environment gives a uniform classical label.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix Kronecker

namespace Delayed.Proof

/-- Two independent uniform registers form the uniform state of the joint space. -/
theorem maximallyMixed_tensor_eq (L ο : Type) [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] :
    (maximallyMixed L).tensor (maximallyMixed ο) = maximallyMixed (L × ο) := by
  apply DensityMatrix.ext
  simp [DensityMatrix.tensor, maximallyMixed, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, Fintype.card_prod, div_eq_inv_mul, mul_comm]

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]

/-- Each Kraus operator embeds the data into one of the mutually orthogonal label spaces. -/
private noncomputable def flatRegister (ο : Type) [Fintype ο] [DecidableEq ο] :
    KrausChannel ο (L × ο) L where
  kraus := fun l => (Real.sqrt (1 / (Fintype.card L : ℝ)) : ℂ) • (selector l)ᴴ
  complete := by
    have hp : 0 ≤ 1 / (Fintype.card L : ℝ) := by positivity
    have hs : ∑ _ : L, 1 / (Fintype.card L : ℝ) = 1 := by simp [Fintype.card_ne_zero]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hp, selector_mul_adjoint, if_true]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]

private theorem flatRegister_map (X : Matrix ο ο ℂ) :
    (flatRegister L ο).map X = (maximallyMixed L).matrix ⊗ₖ X := by
  have hp : 0 ≤ 1 / (Fintype.card L : ℝ) := by positivity
  have hblock (l : L) :
      (selector l)ᴴ * X = ((1 : Matrix L L ℂ) ⊗ₖ X) * (selector l)ᴴ := by
    ext ⟨z, i⟩ j : 1
    by_cases h : z = l <;>
      simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, h]
  simp only [KrausChannel.map, flatRegister, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp,
    hblock, Matrix.mul_assoc, ← Finset.smul_sum, ← Matrix.mul_sum, selector_complete,
    Matrix.mul_one, maximallyMixed, Matrix.smul_kronecker]

/-- Prepend a fresh maximally mixed register to the output of an arbitrary channel. -/
noncomputable def prependFlat (T : KrausChannel ι ο κ) : KrausChannel ι (L × ο) (L × κ) :=
  ((flatRegister L ο).comp T).reindexKraus (Equiv.prodComm κ L)

theorem prependFlat_map (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ) :
    (prependFlat L T).map X = (maximallyMixed L).matrix ⊗ₖ T.map X := by
  rw [prependFlat, KrausChannel.reindexKraus_map, KrausChannel.comp_map, flatRegister_map]

theorem prependFlat_output (T : KrausChannel ι ο κ) (ρ : DensityMatrix ι) :
    (prependFlat L T).output ρ = (maximallyMixed L).tensor (T.output ρ) :=
  DensityMatrix.ext (prependFlat_map L T ρ.matrix)

end Delayed.Proof

end

section

/- Delayed.Proof.LabelChoi -/
/-!
# Choi entries for the label and the independent register

The map on a matrix unit needs one data block when the label agrees,
and is zero otherwise. These identities use no amplitudes from the
Kraus implementation of the measurement or the reset.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {ζ ι ο κ : Type} [Fintype ζ] [DecidableEq ζ]
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

omit [DecidableEq ο] in
theorem controlled_single (T : ζ → KrausChannel ι ο κ) (a b : ζ) (i j : ι) :
    (controlled T).map (Matrix.single (a, i) (b, j) 1) =
      if a = b then (T a).map (Matrix.single i j 1) else 0 := by
  have e := Matrix.single_kronecker_single a b i j (1 : ℂ) 1
  rw [one_mul] at e
  rw [← e, controlled_map]
  simp only [selector_tensor, KrausChannel.map_smul]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ (by simp [Ne.symm h]), zero_smul, if_neg h]
  · intro z _ hz
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (by simp [Ne.symm hz]), zero_smul]
  · simp

theorem label_choi_mem (A : Subalgebra ℚ ℂ) (T : KrausChannel ι ο κ)
    (hT : ∀ i j u v, T.map (Matrix.single i j 1) u v ∈ A)
    (U : ζ → unitary (Matrix ο ο ℂ)) (hU : ∀ z u v, ∃ n : ℤ, (U z : Matrix ο ο ℂ) u v = n)
    (i j : ζ × ι) (a b : ο) :
    (T.covariantExtension U).map (Matrix.single i j 1) a b ∈ A := by
  obtain ⟨z, i⟩ := i
  obtain ⟨w, j⟩ := j
  rw [covariantExtension, controlled_single]
  split
  · rw [outputUnitary_map, Matrix.mul_apply]
    apply A.sum_mem
    intro l _
    apply A.mul_mem
    · rw [Matrix.mul_apply]
      apply A.sum_mem
      intro k _
      obtain ⟨m, hm⟩ := hU z a k
      rw [hm]
      exact A.mul_mem (A.intCast_mem m) (hT _ _ _ _)
    · obtain ⟨m, hm⟩ := hU z b l
      rw [Matrix.conjTranspose_apply, hm, star_intCast]
      exact A.intCast_mem _
  · exact A.zero_mem

theorem prependFlat_choi_mem (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]
    (A : Subalgebra ℚ ℂ) (T : KrausChannel ι ο κ)
    (hT : ∀ i j u v, T.map (Matrix.single i j 1) u v ∈ A) (i j : ι) (a b : L × ο) :
    (prependFlat L T).map (Matrix.single i j 1) a b ∈ A := by
  rw [prependFlat_map, Matrix.kroneckerMap_apply]
  refine A.mul_mem ?_ (hT _ _ _ _)
  have h : ((1 / (Fintype.card L : ℝ) : ℝ) : ℂ) ∈ A := by
    simpa using A.algebraMap_mem (1 / (Fintype.card L : ℚ))
  simp only [maximallyMixed, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · rwa [mul_one]
  · rw [mul_zero]
    exact A.zero_mem

end Delayed.Proof

end

section

/- Delayed.Proof.RationalEntries -/
/-!
# Exact real and imaginary parts of Choi entries

The Gaussian rationals form a rational subalgebra of the complex numbers.
Membership is the pair of rationality tests appearing in the Choi codes.
-/

set_option autoImplicit false
open Nonadditivity.Channels

namespace Delayed.Proof

/-- Use the two coordinates of a complex number in the fixed computational basis. -/
def rationalEntries : Subalgebra ℚ ℂ where
  carrier := {z | ∃ r s : ℚ, z.re = (r : ℝ) ∧ z.im = (s : ℝ)}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro z w ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a + c, b + d, by simp [ha, hb, hc, hd]⟩
  mul_mem' := by
    rintro z w ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a * c - b * d, a * d + b * c, by simp [Complex.mul_re, Complex.mul_im, ha, hb, hc, hd]⟩
  algebraMap_mem' := fun q => ⟨q, 0, by simp⟩

theorem has_choi_code_iff_mem {d f : ℕ} (T : KrausChannel (Fin d) (Fin d) (Fin f)) :
    (∃ c, encodesChoi T c) ↔ ∀ i j a b, T.map (Matrix.single i j 1) a b ∈ rationalEntries :=
  has_choi_code_iff T

theorem flat_label_rational {ζ F D κ : Type} [Fintype ζ] [DecidableEq ζ] [Nonempty ζ]
    [Fintype F] [DecidableEq F] [Nonempty F] [Fintype D] [DecidableEq D] [Fintype κ]
    (T : KrausChannel (F × D) D κ)
    (hT : ∀ i j u v, T.map (Matrix.single i j 1) u v ∈ rationalEntries)
    (U : ζ → unitary (Matrix D D ℂ)) (hU : ∀ z u v, ∃ n : ℤ, (U z : Matrix D D ℂ) u v = n)
    (i j a b : ζ × F × D) :
    (prependFlat ζ (prependFlat F (T.covariantExtension U))).map (Matrix.single i j 1) a b ∈
      rationalEntries :=
  prependFlat_choi_mem ζ _ _ (prependFlat_choi_mem F _ _ (label_choi_mem _ T hT U hU)) i j a b

end Delayed.Proof

end

section

/- Delayed.Proof.AveragedEntries -/
/-!
# Choi entries of the averaged data channel

The input block retains the original Choi entries. Each diagonal unit
in the complement gives the same state, and all other units give zero.
-/

open Nonadditivity.Channels Nonadditivity.Entropy

namespace Delayed.Proof

variable {B ι C D ξ κ : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype ξ] [Fintype κ]
  (A : KrausChannel B D ξ) (E : KrausChannel ι D κ) (e : ι ⊕ C ≃ B) (γ : DensityMatrix D)
  (hA : ∀ X, A.map X = E.map (X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) +
    (X.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).trace • γ.matrix)

include hA

theorem averaged_single (x y : ι ⊕ C) :
    A.map (Matrix.single (e x) (e y) 1) =
      match x, y with
      | .inl i, .inl j => E.map (Matrix.single i j 1)
      | .inr u, .inr v => if u = v then γ.matrix else 0
      | _, _ => 0 := by
  have hl : (Matrix.single (e x) (e y) (1 : ℂ)).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) =
      match x, y with
      | .inl i, .inl j => Matrix.single i j 1
      | _, _ => 0 := by
    cases x <;> cases y <;> ext i j : 1 <;> simp [Matrix.single_apply]
  have hr : (Matrix.single (e x) (e y) (1 : ℂ)).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) =
      match x, y with
      | .inr u, .inr v => Matrix.single u v 1
      | _, _ => 0 := by
    cases x <;> cases y <;> ext i j : 1 <;> simp [Matrix.single_apply]
  rw [hA, hl, hr]
  rcases x with i | u <;> rcases y with j | v
  · simp
  · simp
  · simp
  · by_cases h : u = v
    · subst v
      simp
    · simp [h]

theorem averaged_rational
    (hE : ∀ i j a b, E.map (Matrix.single i j 1) a b ∈ rationalEntries)
    (hγ : ∀ a b, γ.matrix a b ∈ rationalEntries) (i j : B) (a b : D) :
    A.map (Matrix.single i j 1) a b ∈ rationalEntries := by
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [averaged_single A E e γ hA]
  rcases x with i | u <;> rcases y with j | v
  · exact hE i j a b
  · exact rationalEntries.zero_mem
  · exact rationalEntries.zero_mem
  · change (if u = v then γ.matrix else (0 : Matrix D D ℂ)) a b ∈ rationalEntries
    split
    · exact hγ a b
    · exact rationalEntries.zero_mem

end Delayed.Proof

end

section

/- Delayed.Proof.ChoiTable -/
/-!
# Finite tables for rational channel maps

The four indices are the row and column of an input matrix unit followed
by the row and column of its image. Reading past a table boundary returns
zero, so lookup is total even on malformed tables.
-/

open Noncomputability Nonadditivity.Channels

namespace Delayed.Proof

abbrev QEntry := Fraction × Fraction

noncomputable def entryVal (z : QEntry) : ℂ := ⟨z.1.val, z.2.val⟩

abbrev QTable := List (List (List (List QEntry)))

def tableGet (T : QTable) (i j a b : ℕ) : QEntry :=
  (((T.getD i []).getD j []).getD a []).getD b ((0, 0, 0), (0, 0, 0))

def tablePack (d e : ℕ) (f : ℕ → ℕ → ℕ → ℕ → QEntry) : QTable :=
  (List.range d).map fun i => (List.range d).map fun j =>
    (List.range e).map fun a => (List.range e).map fun b => f i j a b

section
open Primrec

variable {α : Type} [Primcodable α]

theorem tableGet_rec {T : α → QTable} {i j a b : α → ℕ}
    (hT : Primrec T) (hi : Primrec i) (hj : Primrec j) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => tableGet (T x) (i x) (j x) (a x) (b x) :=
  (list_getD ((0, 0, 0), (0, 0, 0))).comp
    ((list_getD []).comp ((list_getD []).comp ((list_getD []).comp hT hi) hj) ha) hb

theorem tablePack_rec {d e : α → ℕ} {f : α → ℕ → ℕ → ℕ → ℕ → QEntry}
    (hd : Primrec d) (he : Primrec e)
    (hf : Primrec fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      f x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) :
    Primrec fun x => tablePack (d x) (e x) (f x) :=
  list_map (list_range.comp hd) (to₂
    (list_map (list_range.comp (hd.comp fst)) (to₂
      (list_map (list_range.comp (he.comp (fst.comp fst))) (to₂
        (list_map (list_range.comp (he.comp (fst.comp (fst.comp fst)))) hf.to₂))))))

end

variable {d e : ℕ} {κ : Type} [Fintype κ]

theorem tableGet_pack (f : ℕ → ℕ → ℕ → ℕ → QEntry)
    (i j : Fin d) (a b : Fin e) :
    tableGet (tablePack d e f) i.val j.val a.val b.val = f i.val j.val a.val b.val := by
  simp [tableGet, tablePack, List.getD_eq_getElem?_getD, i.isLt, j.isLt, a.isLt, b.isLt]

def TableFor (T : KrausChannel (Fin d) (Fin e) κ) (c : QTable) : Prop :=
  ∀ i j a b, T.map (Matrix.single i j 1) a b = entryVal (tableGet c i.val j.val a.val b.val)

theorem entryVal_mem (z : QEntry) : entryVal z ∈ rationalEntries :=
  ⟨z.1.rat, z.2.rat, rfl, rfl⟩

theorem exists_table_iff (T : KrausChannel (Fin d) (Fin e) κ) :
    (∃ c, TableFor T c) ↔ ∀ i j a b, T.map (Matrix.single i j 1) a b ∈ rationalEntries := by
  constructor
  · rintro ⟨c, hc⟩ i j a b
    rw [hc i j a b]
    exact entryVal_mem _
  · intro h
    have codes (i j : Fin d) (a b : Fin e) :
        ∃ z : QEntry, T.map (Matrix.single i j 1) a b = entryVal z := by
      obtain ⟨r, s, hr, hs⟩ := h i j a b
      obtain ⟨u, rfl⟩ := Fraction.rat_surjective r
      obtain ⟨v, rfl⟩ := Fraction.rat_surjective s
      exact ⟨(u, v), Complex.ext hr hs⟩
    choose f hf using codes
    refine ⟨List.ofFn fun i => List.ofFn fun j => List.ofFn fun a => List.ofFn (f i j a), ?_⟩
    intro i j a b
    simpa [tableGet, List.getD_eq_getElem?_getD, i.isLt, j.isLt, a.isLt, b.isLt] using hf i j a b

theorem tableFor_choi {f : ℕ} (T : KrausChannel (Fin d) (Fin d) (Fin f))
    (c : QTable) (h : TableFor T c) :
    encodesChoi T (fun p => tableGet c p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  intro i j a b
  exact ⟨congrArg Complex.re (h i j a b), congrArg Complex.im (h i j a b)⟩

theorem table_map (T : KrausChannel (Fin d) (Fin e) κ) (c : QTable) (h : TableFor T c)
    (X : Matrix (Fin d) (Fin d) ℂ) (a b : Fin e) :
    T.map X a b = ∑ i, ∑ j, X i j * entryVal (tableGet c i.val j.val a.val b.val) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp [T.map_zero]
  | h_add X Y hX hY =>
    simp only [T.map_add, Matrix.add_apply, hX, hY, add_mul, Finset.sum_add_distrib]
  | h_std_basis i j z =>
    have he : Matrix.single i j z = z • (Matrix.single i j 1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, T.map_smul, Matrix.smul_apply, smul_eq_mul, h i j a b, ← he]
    simp [Matrix.single_apply, ite_and, ite_mul]

end Delayed.Proof

end

section

/- Delayed.Proof.ComplementEntries -/
/-!
# Rationality of the complementary output

The complementary state can be evaluated directly from the Choi entries.
Only a sum over input basis vectors and a positive integer divisor occur.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy

namespace Delayed.Proof

variable {ι D κ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Fintype κ]

theorem complement_entry (T : KrausChannel ι D κ) (γ : DensityMatrix D)
    {m f : ℕ} (hm : 0 < m)
    (hγ : (m : ℂ) • γ.matrix = (f : ℂ) • (1 : Matrix D D ℂ) - T.map 1) (a b : D) :
    γ.matrix a b = (m : ℂ)⁻¹ *
      ((if a = b then (f : ℂ) else 0) - ∑ i : ι, T.map (Matrix.single i i 1) a b) := by
  have hu : (1 : Matrix ι ι ℂ) = ∑ i, Matrix.single i i 1 := by
    ext i j : 1
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [Matrix.single, Matrix.one_apply]
    · intro k _ hk
      exact Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hk h.1)
    · simp
  have hs : T.map 1 = ∑ i : ι, T.map (Matrix.single i i 1) := by
    change T.linearMap 1 = ∑ i : ι, T.linearMap (Matrix.single i i 1)
    rw [hu, map_sum]
  have he := congrArg (fun M : Matrix D D ℂ => M a b) hγ
  have h : (m : ℂ) * γ.matrix a b =
      (if a = b then (f : ℂ) else 0) - ∑ i : ι, T.map (Matrix.single i i 1) a b := by
    simpa [hs, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, mul_ite] using he
  rw [← h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem complement_rational (T : KrausChannel ι D κ) (γ : DensityMatrix D)
    (hT : ∀ i j a b, T.map (Matrix.single i j 1) a b ∈ rationalEntries)
    {m f : ℕ} (hm : 0 < m)
    (hγ : (m : ℂ) • γ.matrix = (f : ℂ) • (1 : Matrix D D ℂ) - T.map 1) (a b : D) :
    γ.matrix a b ∈ rationalEntries := by
  rw [complement_entry T γ hm hγ]
  apply rationalEntries.mul_mem
  · simpa using rationalEntries.algebraMap_mem (m : ℚ)⁻¹
  apply rationalEntries.sub_mem
  · split
    · exact rationalEntries.natCast_mem _
    · exact rationalEntries.zero_mem
  · exact rationalEntries.sum_mem (fun i _ => hT i i a b)

end Delayed.Proof

end

section

/- Delayed.Proof.EntryCalc -/
/-! # Exact arithmetic for complex rational entries -/

set_option autoImplicit false
open Primrec Noncomputability
namespace Delayed.Proof

def entryOne : QEntry := ((1, 0, 0), (0, 0, 0))

def entryTimes (u v : QEntry) : QEntry :=
  ((u.1.times v.1).plus (u.2.times v.2).flip,
   (u.1.times v.2).plus (u.2.times v.1))

theorem entryTimes_rec : Primrec₂ entryTimes :=
  (Fraction.plus_rec.comp (Fraction.times_rec.comp (fst.comp fst) (fst.comp snd))
    (Fraction.flip_rec.comp (Fraction.times_rec.comp (snd.comp fst) (snd.comp snd)))).pair
    (Fraction.plus_rec.comp (Fraction.times_rec.comp (fst.comp fst) (snd.comp snd))
      (Fraction.times_rec.comp (snd.comp fst) (fst.comp snd)))

theorem entryVal_one : entryVal entryOne = 1 := by
  apply Complex.ext <;> simp [entryVal, entryOne, Fraction.val_eq]

theorem entryVal_times (u v : QEntry) : entryVal (entryTimes u v) = entryVal u * entryVal v := by
  have mul (a b : Fraction) : (a.times b).val = a.val * b.val := by
    simp only [Fraction.val, Fraction.rat_times, Rat.cast_mul]
  apply Complex.ext <;> simp only [entryVal, entryTimes, Fraction.val_plus, Fraction.val_flip,
    mul, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

end Delayed.Proof

end

section

/- Delayed.Proof.EntrySum -/
/-! # Sums and equality tests for complex rational entries -/

set_option autoImplicit false
open Primrec Noncomputability
namespace Delayed.Proof

def entryZero : QEntry := ((0,0,0), (0,0,0))

def entryRat (u : Fraction) : QEntry := (u, (0,0,0))

def entryStar (u : QEntry) : QEntry := (u.1, u.2.flip)

def entrySum (n : ℕ) (f : ℕ → QEntry) : QEntry :=
  (Fraction.sum n fun i => (f i).1, Fraction.sum n fun i => (f i).2)

theorem entryVal_zero : entryVal entryZero = 0 := by
  apply Complex.ext <;> simp [entryZero, entryVal, Fraction.val_eq]

theorem entryVal_rat (u : Fraction) : entryVal (entryRat u) = (u.rat : ℂ) := by
  apply Complex.ext
  · rfl
  · change Fraction.val (0,0,0) = 0
    simp [Fraction.val_eq]

theorem entryVal_star (u : QEntry) : entryVal (entryStar u) = star (entryVal u) := by
  apply Complex.ext <;> simp [entryVal, entryStar, Fraction.val_flip]

theorem entryVal_sum (n : ℕ) (f : ℕ → QEntry) :
    entryVal (entrySum n f) = ∑ i : Fin n, entryVal (f i.val) := by
  apply Complex.ext <;> simp only [entryVal, entrySum, Fraction.val, Fraction.rat_sum,
    Rat.cast_sum, Complex.re_sum, Complex.im_sum]

theorem entryVal_surj (z : ℂ) (hz : z ∈ rationalEntries) : ∃ u, entryVal u = z := by
  obtain ⟨r, s, hr, hs⟩ := hz
  obtain ⟨u, rfl⟩ := Fraction.rat_surjective r
  obtain ⟨v, rfl⟩ := Fraction.rat_surjective s
  exact ⟨(u, v), Complex.ext hr.symm hs.symm⟩

variable {α : Type} [Primcodable α]

theorem entrySum_rec {n : α → ℕ} {f : α → ℕ → QEntry} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun z => entrySum (n z) (f z) :=
  (Fraction.sum_rec hn (fst.comp (hf.comp fst snd)).to₂).pair
    (Fraction.sum_rec hn (snd.comp (hf.comp fst snd)).to₂)

theorem entryStar_rec : Primrec entryStar := fst.pair (Fraction.flip_rec.comp snd)

theorem entryRat_rec : Primrec entryRat := Primrec.id.pair (const (0,0,0))

theorem entryEq_rec {u v : α → QEntry} (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred fun z => entryVal (u z) = entryVal (v z) := by
  refine ((GramCode.rat_eq_rec (fst.comp hu) (fst.comp hv)).and
    (GramCode.rat_eq_rec (snd.comp hu) (snd.comp hv))).of_eq fun z => ?_
  simp only [Complex.ext_iff, entryVal, Fraction.val, Rat.cast_inj]

end Delayed.Proof

end

section

/- Delayed.Proof.TensorTable -/
/-!
# Tensor products of rational channel tables

Number a pair of basis vectors with the second index changing fastest.
Division and remainder then recover the two indices in each matrix unit.
The numbering is kept separate from the channel, so the same construction
works for nested tensor products.
-/

open Nonadditivity.Channels

namespace Delayed.Proof

def tensorTable (d e d' e' : ℕ) (c c' : QTable) : QTable :=
  tablePack (d * d') (e * e') fun i j a b =>
    entryTimes (tableGet c (i / d') (j / d') (a / e') (b / e'))
      (tableGet c' (i % d') (j % d') (a % e') (b % e'))

open Primrec in
theorem tensorTable_rec {α : Type} [Primcodable α] {d e d' e' : α → ℕ} {c c' : α → QTable}
    (hd : Primrec d) (he : Primrec e) (hd' : Primrec d') (he' : Primrec e')
    (hc : Primrec c) (hc' : Primrec c') :
    Primrec fun z => tensorTable (d z) (e z) (d' z) (e' z) (c z) (c' z) := by
  unfold tensorTable
  refine tablePack_rec (nat_mul.comp hd hd') (nat_mul.comp he he') ?_
  let X := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have hz : Primrec (fun x : X => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun x : X => x.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have hj : Primrec (fun x : X => x.1.1.2) := snd.comp (fst.comp fst)
  have ha : Primrec (fun x : X => x.1.2) := snd.comp fst
  have hdX := hd'.comp hz
  have heX := he'.comp hz
  exact entryTimes_rec.comp
    (tableGet_rec (hc.comp hz) (nat_div.comp hi hdX) (nat_div.comp hj hdX)
      (nat_div.comp ha heX) (nat_div.comp snd heX))
    (tableGet_rec (hc'.comp hz) (nat_mod.comp hi hdX) (nat_mod.comp hj hdX)
      (nat_mod.comp ha heX) (nat_mod.comp snd heX))

variable {d e d' e' : ℕ}

theorem tableGet_tensorTable (c c' : QTable) (i j : Fin d × Fin d') (a b : Fin e × Fin e') :
    tableGet (tensorTable d e d' e' c c') (finProdFinEquiv i).val (finProdFinEquiv j).val
      (finProdFinEquiv a).val (finProdFinEquiv b).val =
    entryTimes (tableGet c i.1.val j.1.val a.1.val b.1.val)
      (tableGet c' i.2.val j.2.val a.2.val b.2.val) := by
  have div {m n : ℕ} (x : Fin m × Fin n) : (finProdFinEquiv x).val / n = x.1.val :=
    congrArg (fun z : Fin m × Fin n => z.1.val) (finProdFinEquiv.symm_apply_apply x)
  have mod {m n : ℕ} (x : Fin m × Fin n) : (finProdFinEquiv x).val % n = x.2.val :=
    congrArg (fun z : Fin m × Fin n => z.2.val) (finProdFinEquiv.symm_apply_apply x)
  rw [tensorTable, tableGet_pack]
  simp only [div, mod]

variable {ι ο κ μ ν η : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

def BasisTable (T : KrausChannel ι ο κ) (I : ι ≃ Fin d) (O : ο ≃ Fin e) (c : QTable) : Prop :=
  ∀ i j a b, T.map (Matrix.single i j 1) a b =
    entryVal (tableGet c (I i).val (I j).val (O a).val (O b).val)

theorem BasisTable.reindex {T : KrausChannel ι ο κ} {I : ι ≃ Fin d} {O : ο ≃ Fin e} {c : QTable}
    (h : BasisTable T I O c) : TableFor (T.reindex I O) c := by
  intro i j a b
  have hu : Matrix.reindex I I (Matrix.single (I.symm i) (I.symm j) (1 : ℂ)) =
      Matrix.single i j 1 := by simp [Matrix.reindex_apply]
  rw [← hu, T.reindex_map]
  simpa only [Equiv.apply_symm_apply] using! h (I.symm i) (I.symm j) (O.symm a) (O.symm b)

def prodNumber (I : ι ≃ Fin d) (J : μ ≃ Fin d') : ι × μ ≃ Fin (d * d') :=
  (I.prodCongr J).trans finProdFinEquiv

theorem BasisTable.tensor {T : KrausChannel ι ο κ} {I : ι ≃ Fin d} {O : ο ≃ Fin e} {c : QTable}
    {S : KrausChannel μ ν η} {J : μ ≃ Fin d'} {U : ν ≃ Fin e'} {c' : QTable}
    (h : BasisTable T I O c) (h' : BasisTable S J U c') :
    BasisTable (T.tensor S) (prodNumber I J) (prodNumber O U) (tensorTable d e d' e' c c') := by
  rintro ⟨i,i'⟩ ⟨j,j'⟩ ⟨a,a'⟩ ⟨b,b'⟩
  have hu := T.tensor_map S (Matrix.single i j 1) (Matrix.single i' j' 1)
  rw [Matrix.single_kronecker_single, one_mul] at hu
  rw [hu, Matrix.kroneckerMap_apply, h, h']
  simp only [prodNumber, Equiv.trans_apply, Equiv.prodCongr_apply, tableGet_tensorTable,
    entryVal_times, Prod.map]

theorem TableFor.basis {T : KrausChannel (Fin d) (Fin e) κ} {c : QTable} (h : TableFor T c) :
    BasisTable T (Equiv.refl _) (Equiv.refl _) c := h

theorem TableFor.tensor {T : KrausChannel (Fin d) (Fin e) κ} {c : QTable}
    {S : KrausChannel (Fin d') (Fin e') η} {c' : QTable} (h : TableFor T c) (h' : TableFor S c') :
    TableFor ((T.tensor S).reindex finProdFinEquiv finProdFinEquiv)
      (tensorTable d e d' e' c c') :=
  (h.basis.tensor h'.basis).reindex

end Delayed.Proof

end

section

/- Delayed.Proof.ComplementCode -/
/-! # Computing entries in the complementary state -/

set_option autoImplicit false
open Noncomputability Primrec Nonadditivity.Channels Nonadditivity.Entropy
namespace Delayed.Proof

def entrySub (u v : QEntry) : QEntry := (u.1.plus v.1.flip, u.2.plus v.2.flip)

def entryRecip (m : ℕ) : QEntry := entryRat (1,0,m-1)

def complementCode (n m f : ℕ) (c : QTable) (a b : ℕ) : QEntry :=
  entryTimes (entryRecip m) (entrySub
    (if a = b then entryRat (f,0,0) else entryZero)
    (entrySum n fun i => tableGet c i i a b))

theorem entryVal_sub (u v : QEntry) : entryVal (entrySub u v) = entryVal u - entryVal v := by
  apply Complex.ext <;> simp only [entrySub, entryVal, Fraction.val_plus, Fraction.val_flip,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, sub_eq_add_neg]

theorem entryVal_recip {m : ℕ} (hm : 0 < m) : entryVal (entryRecip m) = (m : ℂ)⁻¹ := by
  rw [entryRecip, entryVal_rat]
  have h : Fraction.rat (1,0,m-1) = (m : ℚ)⁻¹ := by
    simp only [Fraction.rat, Nat.cast_one, Nat.cast_zero, sub_zero, one_div]
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel hm]
  rw [h, Rat.cast_inv, Rat.cast_natCast]

theorem complementCode_val {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {n m f d : ℕ} (E : KrausChannel ι (Fin d) κ) (I : ι ≃ Fin n) (c : QTable)
    (hE : BasisTable E I (Equiv.refl _) c) (γ : DensityMatrix (Fin d)) (hm : 0 < m)
    (hγ : (m : ℂ) • γ.matrix = (f : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - E.map 1)
    (a b : Fin d) :
    γ.matrix a b = entryVal (complementCode n m f c a.val b.val) := by
  have val : entryVal (entryRat (f,0,0)) = (f : ℂ) := by
    rw [entryVal_rat]
    simp [Fraction.rat]
  have hs : (∑ i, E.map (Matrix.single i i 1) a b) =
      ∑ i : Fin n, entryVal (tableGet c i.val i.val a.val b.val) :=
    Fintype.sum_equiv I _ _ fun i => hE i i a b
  rw [complement_entry E γ hm hγ, complementCode, entryVal_times, entryVal_recip hm,
    entryVal_sub, apply_ite entryVal, val, entryVal_zero, entryVal_sum, hs]
  simp only [Fin.val_inj]

theorem entrySub_rec : Primrec₂ entrySub :=
  (Fraction.plus_rec.comp (fst.comp fst) (Fraction.flip_rec.comp (fst.comp snd))).pair
    (Fraction.plus_rec.comp (snd.comp fst) (Fraction.flip_rec.comp (snd.comp snd)))

theorem entryRecip_rec : Primrec entryRecip :=
  entryRat_rec.comp ((const 1).pair ((const 0).pair (nat_sub.comp .id (const 1))))

theorem complementCode_rec {α : Type} [Primcodable α] {n m f a b : α → ℕ} {c : α → QTable}
    (hn : Primrec n) (hm : Primrec m) (hf : Primrec f) (hc : Primrec c)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun z => complementCode (n z) (m z) (f z) (c z) (a z) (b z) :=
  entryTimes_rec.comp (entryRecip_rec.comp hm)
    (entrySub_rec.comp (Primrec.ite (Primrec.eq.comp ha hb)
      (entryRat_rec.comp (hf.pair (const (0,0)))) (const entryZero))
      (entrySum_rec hn (tableGet_rec (hc.comp fst) snd snd (ha.comp fst) (hb.comp fst)).to₂))

end Delayed.Proof

end

section

/- Delayed.Proof.AveragedCode -/
/-!
# Table of the averaged data channel

The first n input basis vectors carry the original channel. On the remaining
block only diagonal matrix units survive, each with the same output state.
The product numbering places the data register last.
-/

open Nonadditivity.Channels Nonadditivity.Entropy

namespace Delayed.Proof

def averagedCode (n d f : ℕ) (c : QTable) : QTable :=
  tablePack (f * d) d fun i j a b =>
    if i < n then
      if j < n then tableGet c i j a b else entryZero
    else
      if j < n then entryZero else
        if i = j then complementCode n (d * f - n) f c a b else entryZero

open Primrec in
theorem averagedCode_rec {α : Type} [Primcodable α] {n d f : α → ℕ} {c : α → QTable}
    (hn : Primrec n) (hd : Primrec d) (hf : Primrec f) (hc : Primrec c) :
    Primrec fun z => averagedCode (n z) (d z) (f z) (c z) := by
  unfold averagedCode
  refine tablePack_rec (nat_mul.comp hf hd) hd ?_
  let X := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have hz : Primrec (fun x : X => x.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun x : X => x.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have hj : Primrec (fun x : X => x.1.1.2) := snd.comp (fst.comp fst)
  have ha : Primrec (fun x : X => x.1.2) := snd.comp fst
  have h := hn.comp hz
  have hm := (nat_sub.comp (nat_mul.comp hd hf) hn).comp hz
  exact Primrec.ite (nat_lt.comp hi h)
    (Primrec.ite (nat_lt.comp hj h) (tableGet_rec (hc.comp hz) hi hj ha snd) (const entryZero))
    (Primrec.ite (nat_lt.comp hj h) (const entryZero)
      (Primrec.ite (Primrec.eq.comp hi hj)
        (complementCode_rec h hm (hf.comp hz) (hc.comp hz) ha snd) (const entryZero)))

def averagedIndex {ι : Type} {n : ℕ} (I : ι ≃ Fin n) (d f : ℕ) (hle : n ≤ d * f) :
    ι ⊕ Fin (d * f - n) ≃ Fin f × Fin d :=
  ((I.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    ((finCongr ((Nat.add_sub_of_le hle).trans (Nat.mul_comm d f))).trans finProdFinEquiv.symm)

theorem averagedCode_basis {ι κ ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ξ]
    {n d f : ℕ} (E : KrausChannel ι (Fin d) κ) (I : ι ≃ Fin n) (c : QTable)
    (hE : BasisTable E I (Equiv.refl _) c) (γ : DensityMatrix (Fin d)) (hlt : n < d * f)
    (hγ : ((d * f - n : ℕ) : ℂ) • γ.matrix = (f : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - E.map 1)
    (A : KrausChannel (Fin f × Fin d) (Fin d) ξ)
    (hA : ∀ X, A.map X = E.map (X.submatrix
      (averagedIndex I d f hlt.le ∘ Sum.inl) (averagedIndex I d f hlt.le ∘ Sum.inl)) +
      (X.submatrix (averagedIndex I d f hlt.le ∘ Sum.inr)
        (averagedIndex I d f hlt.le ∘ Sum.inr)).trace • γ.matrix) :
    BasisTable A finProdFinEquiv (Equiv.refl _) (averagedCode n d f c) := by
  let e := averagedIndex I d f hlt.le
  have left (i : ι) : (finProdFinEquiv (e (.inl i))).val = (I i).val := by
    simp only [e, averagedIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have right (u : Fin (d * f - n)) : (finProdFinEquiv (e (.inr u))).val = n + u.val := by
    simp only [e, averagedIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  intro i j a b
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [averaged_single A E e γ hA, averagedCode, tableGet_pack]
  rcases x with i | u <;> rcases y with j | v
  · simpa [left] using hE i j a b
  · simp [left, right, entryVal_zero]
  · simp [left, right, entryVal_zero]
  · by_cases h : u = v
    · subst v
      simpa [right] using complementCode_val E I c hE γ (Nat.sub_pos_of_lt hlt) hγ a b
    · simp [right, h, Fin.val_inj, entryVal_zero]

end Delayed.Proof

end

section

/- Delayed.Proof.ChainTable -/
/-!
# Tables for blocks of arbitrary length

A block of length zero acts on a single basis vector. Starting the recursion
with its table covers pure and mixed branch strings by the same formula.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy

namespace Delayed.Proof

def tablePower (d e : ℕ) (c : QTable) (n : ℕ) : QTable :=
  Nat.rec (motive := fun _ => QTable) (tablePack 1 1 (fun _ _ _ _ => entryOne))
    (fun k t => tensorTable (d ^ k) (e ^ k) d e t c) n

theorem tableDimPow_rec : Primrec₂ (fun d n : ℕ => d ^ n) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

open Primrec in
theorem tablePower_rec {α : Type} [Primcodable α] {d e n : α → ℕ} {c : α → QTable}
    (hd : Primrec d) (he : Primrec e) (hc : Primrec c) (hn : Primrec n) :
    Primrec fun z => tablePower (d z) (e z) (c z) (n z) :=
  nat_rec' (β := QTable)
    (h := fun z t => tensorTable (d z ^ t.1) (e z ^ t.1) (d z) (e z) t.2 (c z))
    hn (const (tablePack 1 1 (fun _ _ _ _ => entryOne)))
    (tensorTable_rec (tableDimPow_rec.comp (hd.comp fst) (fst.comp snd))
      (tableDimPow_rec.comp (he.comp fst) (fst.comp snd))
      (hd.comp fst) (he.comp fst) (snd.comp snd) (hc.comp fst)).to₂

def chainNumber (d : ℕ) : (n : ℕ) → TensorChainIndex (Fin d) n ≃ Fin (d ^ n)
  | 0 => finOneEquiv.symm
  | n + 1 => prodNumber (chainNumber d n) (Equiv.refl (Fin d))

private theorem empty_basis_table :
    BasisTable (emptyTensorChannel : KrausChannel Unit Unit Unit)
      finOneEquiv.symm finOneEquiv.symm (tablePack 1 1 (fun _ _ _ _ => entryOne)) := by
  rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩
  rw [tableGet_pack, entryVal_one]
  simp [KrausChannel.map, emptyTensorChannel, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

theorem TableFor.power {d e : ℕ} {κ : Type} [Fintype κ]
    {T : KrausChannel (Fin d) (Fin e) κ} {c : QTable} (h : TableFor T c) (n : ℕ) :
    BasisTable (tensorChain (fun _ => T) n) (chainNumber d n) (chainNumber e n)
      (tablePower d e c n) := by
  induction n with
  | zero => exact empty_basis_table
  | succ n ih => exact ih.tensor h.basis

end Delayed.Proof

end

section

/- Delayed.Proof.RationalPSD -/
/-!
# Rational certificates for positive semidefinite matrices

For each nonzero diagonal pivot, keep the corresponding column and put the
reciprocal pivot in its weight. The remainder is a congruence of the original
matrix. Its pivot column vanishes, and all previous zero columns stay zero.
-/

open scoped Matrix ComplexOrder

namespace Delayed.Proof

variable {d : Type}

private theorem rational_pivot (X : Matrix d d ℂ) (hX : X.PosSemidef) (p : d)
    (hp : X p p ≠ 0) (hrat : X p p ∈ rationalEntries) :
    ∃ q : ℚ, 0 ≤ q ∧ (q : ℂ) * X p p = 1 := by
  obtain ⟨r, _, hr, _⟩ := hrat
  obtain ⟨hr0, hi⟩ := Complex.nonneg_iff.mp (hX.diag_nonneg (i := p))
  rw [hr] at hr0
  have he : X p p = (r : ℂ) := Complex.ext hr hi.symm
  refine ⟨r⁻¹, inv_nonneg.mpr (by exact_mod_cast hr0), ?_⟩
  rw [Rat.cast_inv, ← he, inv_mul_cancel₀ hp]

variable [Fintype d] [DecidableEq d]

private theorem pivot_remainder (X : Matrix d d ℂ) (hX : X.PosSemidef) (p : d)
    (q : ℚ) (hq : (q : ℂ) * X p p = 1) :
    ∃ Y : Matrix d d ℂ, Y.PosSemidef ∧ (∀ i, Y i p = 0) ∧
      ∀ i j, Y i j = X i j - (q : ℂ) * X i p * X p j := by
  let P : Matrix d d ℂ := Matrix.of fun i k => if k = p then (q : ℂ) * X i p else 0
  let Y := (1 - P) * X
  have entry (i j : d) : Y i j = X i j - (q : ℂ) * X i p * X p j := by
    simp [Y, Matrix.sub_mul, Matrix.mul_apply, P, ite_mul]
  have pivot (i : d) : Y i p = 0 := by
    rw [entry, mul_right_comm, hq, one_mul, sub_self]
  have hz : Y * Pᴴ = 0 := by
    ext i j : 1
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : k = p
    · rw [h, pivot, zero_mul]
    · simp [P, h]
  refine ⟨Y, ?_, pivot, entry⟩
  have hs := hX.mul_mul_conjTranspose_same (1 - P)
  change (Y * (1 - P)ᴴ).PosSemidef at hs
  rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub,
    Matrix.mul_one, hz, sub_zero] at hs

/-- A Gaussian-rational positive semidefinite matrix is a nonnegative rational
weighted sum of outer products of Gaussian-rational columns. -/
theorem rational_psd (X : Matrix d d ℂ) (hX : X.PosSemidef)
    (hRat : ∀ i j, X i j ∈ rationalEntries) :
    ∃ (n : ℕ) (w : Fin n → ℚ) (A : Matrix d (Fin n) ℂ),
      (∀ k, 0 ≤ w k) ∧ (∀ i k, A i k ∈ rationalEntries) ∧
      ∀ i j, X i j = ∑ k, (w k : ℂ) * A i k * star (A j k) := by
  have cols : ∀ j ∉ (Finset.univ : Finset d), ∀ i, X i j = 0 := by simp
  generalize (Finset.univ : Finset d) = S at cols
  induction S using Finset.strongInductionOn generalizing X
  rename_i S ih
  by_cases h : ∃ p, X p p ≠ 0
  · obtain ⟨p, hp⟩ := h
    have mem : p ∈ S := by
      by_contra h
      exact hp (cols p h p)
    obtain ⟨q, hq, inv⟩ := rational_pivot X hX p hp (hRat p p)
    obtain ⟨Y, hY, pivot, entry⟩ := pivot_remainder X hX p q inv
    have rat : ∀ i j, Y i j ∈ rationalEntries := by
      intro i j
      rw [entry]
      exact rationalEntries.sub_mem (hRat i j) (rationalEntries.mul_mem
        (rationalEntries.mul_mem (rationalEntries.algebraMap_mem q) (hRat i p)) (hRat p j))
    have rest : ∀ j ∉ S.erase p, ∀ i, Y i j = 0 := by
      intro j hj i
      by_cases he : j = p
      · rw [he, pivot]
      have hz := cols j (fun h => hj (Finset.mem_erase.mpr ⟨he, h⟩))
      rw [entry, hz, hz, mul_zero, sub_zero]
    obtain ⟨n, w, A, hw, hA, eq⟩ := ih _ (Finset.erase_ssubset mem) Y hY rat rest
    let B : Matrix d (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (X i p) (A i)
    refine ⟨n + 1, Fin.cons q w, B, ?_, ?_, ?_⟩
    · intro k
      cases k using Fin.cases
      · exact hq
      · exact hw _
    · intro i k
      cases k using Fin.cases
      · exact hRat i p
      · exact hA i _
    · intro i j
      simp only [Fin.sum_univ_succ, B, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
        ← eq, entry, hX.isHermitian.apply p j]
      abel
  · push Not at h
    have hz : X = 0 := hX.trace_eq_zero_iff.mp (by simp [Matrix.trace, h])
    refine ⟨0, fun _ => 0, 0, ?_, ?_, ?_⟩ <;> simp [hz]

end Delayed.Proof

end

section

/- Delayed.Proof.ChoiGram -/
/-!
# Certificates for Gaussian-rational channel tables

The input index precedes the output index, as in the Choi convention of
`Noncomputability.RationalDilation`. The Gram columns here may be complex.
Consequently the output partial trace gives the transpose of the Kraus
completeness matrix. The identity is invariant under this transpose.
-/

open Nonadditivity.Channels
open scoped Matrix ComplexOrder

namespace Delayed.Proof

noncomputable def tableMatrix (d e : ℕ) (c : QTable) :
    Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  Matrix.of fun i j => entryVal (tableGet c i.1.val j.1.val i.2.val j.2.val)

variable {d e v : ℕ}

private theorem kraus_entry (T : KrausChannel (Fin d) (Fin e) (Fin v))
    (i j : Fin d) (a b : Fin e) :
    T.map (Matrix.single i j 1) a b = ∑ k, T.kraus k a i * star (T.kraus k b j) := by
  rw [KrausChannel.map, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro l _ hlj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hlj, zero_mul]

private theorem trace_kraus (c : QTable) (K : Fin v → Matrix (Fin e) (Fin d) ℂ)
    (hK : ∀ i j a b, tableMatrix d e c (i, a) (j, b) = ∑ k, K k a i * star (K k b j))
    (i j : Fin d) :
    ∑ a, tableMatrix d e c (i, a) (j, a) = (∑ k, (K k)ᴴ * K k) j i := by
  simp only [hK, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Table validity requires only rational weights, Gaussian-rational columns
and the output partial trace. Square roots enter only in the realization. -/
theorem table_iff_gram (d e : ℕ) (c : QTable) :
    (∃ v, ∃ T : KrausChannel (Fin d) (Fin e) (Fin v), TableFor T c) ↔
      (∃ (n : ℕ) (w : Fin n → ℚ) (A : Matrix (Fin d × Fin e) (Fin n) ℂ),
        (∀ k, 0 ≤ w k) ∧ (∀ i k, A i k ∈ rationalEntries) ∧
        ∀ i j, tableMatrix d e c i j = ∑ k, (w k : ℂ) * A i k * star (A j k)) ∧
      (∀ i j, ∑ a, tableMatrix d e c (i, a) (j, a) = if i = j then 1 else 0) := by
  constructor
  · rintro ⟨v, T, hT⟩
    have hK (i j : Fin d) (a b : Fin e) :
        tableMatrix d e c (i, a) (j, b) = ∑ k, T.kraus k a i * star (T.kraus k b j) :=
      (hT i j a b).symm.trans (kraus_entry T i j a b)
    constructor
    · refine rational_psd _ ?_ (fun _ _ => entryVal_mem _)
      let B : Matrix (Fin d × Fin e) (Fin v) ℂ := Matrix.of fun x k => T.kraus k x.2 x.1
      have he : tableMatrix d e c = B * Bᴴ := by
        ext ⟨i, a⟩ ⟨j, b⟩ : 1
        rw [Matrix.mul_apply]
        exact hK i j a b
      rw [he]
      exact Matrix.posSemidef_self_mul_conjTranspose B
    · intro i j
      rw [trace_kraus c T.kraus hK, T.complete, Matrix.one_apply]
      simp only [eq_comm]
  · rintro ⟨⟨n, w, A, hw, _, he⟩, ht⟩
    let K : Fin n → Matrix (Fin e) (Fin d) ℂ :=
      fun k => Matrix.of fun a i => (Real.sqrt (w k : ℝ) : ℂ) * A (i, a) k
    have hK (i j : Fin d) (a b : Fin e) :
        tableMatrix d e c (i, a) (j, b) = ∑ k, K k a i * star (K k b j) := by
      rw [he]
      refine Finset.sum_congr rfl fun k _ => ?_
      let r : ℂ := Real.sqrt (w k : ℝ)
      have sq : r * star r = (w k : ℂ) := by
        have h : 0 ≤ (w k : ℝ) := by exact_mod_cast hw k
        simp [r, ← Complex.ofReal_mul, Real.mul_self_sqrt h]
      change _ = (r * A (i, a) k) * star (r * A (j, b) k)
      rw [star_mul, ← sq]
      ring
    have hc : ∑ k, (K k)ᴴ * K k = 1 := by
      ext i j : 1
      rw [← trace_kraus c K hK, ht, Matrix.one_apply]
      simp only [eq_comm]
    refine ⟨n, ⟨K, hc⟩, ?_⟩
    intro i j a b
    rw [kraus_entry]
    exact (hK i j a b).symm

end Delayed.Proof

end

section

/- Delayed.Proof.ControlUnitary -/
/-!
# Coherent control by a finite register

The direct sum of a family of unitaries preserves the label register and
applies the selected unitary to the data. The selector identity also holds
on superpositions of different labels.
-/

set_option autoImplicit false
open Nonadditivity.Channels
open scoped Matrix

namespace Delayed.Proof

variable {ζ ι : Type} [Fintype ζ] [DecidableEq ζ] [Fintype ι] [DecidableEq ι]

private noncomputable def controlMatrix (U : ζ → unitary (Matrix ι ι ℂ)) :
    Matrix (ζ × ι) (ζ × ι) ℂ :=
  ∑ z, (selector z)ᴴ * (U z : Matrix ι ι ℂ) * selector z

private theorem selector_controlMatrix (U : ζ → unitary (Matrix ι ι ℂ)) (z : ζ) :
    selector z * controlMatrix U = (U z : Matrix ι ι ℂ) * selector z := by
  rw [controlMatrix, Matrix.mul_sum, Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, selector_mul_adjoint, if_pos rfl, Matrix.one_mul]
  · intro w _ hw
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, selector_mul_adjoint, if_neg hw.symm,
      Matrix.zero_mul, Matrix.zero_mul]

/-- The direct sum of the data unitaries in the standard label basis. -/
noncomputable def controlUnitary (U : ζ → unitary (Matrix ι ι ℂ)) :
    unitary (Matrix (ζ × ι) (ζ × ι) ℂ) := by
  refine ⟨controlMatrix U, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose]
  calc
    _ = ∑ z, ((selector z)ᴴ * (U z : Matrix ι ι ℂ) * selector z)ᴴ * controlMatrix U := by
      rw [← Matrix.sum_mul, ← Matrix.conjTranspose_sum]
      rfl
    _ = ∑ z : ζ, (selector (ι := ι) z)ᴴ * selector z := by
      apply Finset.sum_congr rfl
      intro z _
      have hu : (U z : Matrix ι ι ℂ)ᴴ * (U z : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self _
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, selector_controlMatrix]
      rw [← Matrix.mul_assoc (U z : Matrix ι ι ℂ)ᴴ, hu, Matrix.one_mul]
    _ = 1 := selector_complete

/-- Selecting a label after coherent control applies exactly its data unitary. -/
theorem selector_controlUnitary (U : ζ → unitary (Matrix ι ι ℂ)) (z : ζ) :
    selector z * (controlUnitary U : Matrix (ζ × ι) (ζ × ι) ℂ) =
      (U z : Matrix ι ι ℂ) * selector z :=
  selector_controlMatrix U z

end Delayed.Proof

end

section

/- Delayed.Proof.FlatTable -/
/-!
# A table for an independent uniform register

The diagonal entries are coded directly as 1/m. Thus the table never
needs to encode the square roots used by the Kraus representation.
-/

open Primrec Noncomputability Nonadditivity.Channels Nonadditivity.Entropy

namespace Delayed.Proof

variable {α : Type} [Primcodable α]

def mixedEntry (m i j : ℕ) : QEntry :=
  if i = j then entryRat (1, 0, m - 1) else entryZero

theorem mixedEntry_rec {m i j : α → ℕ} (hm : Primrec m) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun z => mixedEntry (m z) (i z) (j z) :=
  Primrec.ite (Primrec.eq.comp hi hj)
    (entryRat_rec.comp ((const 1).pair ((const 0).pair (nat_sub.comp hm (const 1)))))
    (const entryZero)

theorem mixedEntry_val {F : Type} [Fintype F] [DecidableEq F] [Nonempty F]
    {m : ℕ} (e : F ≃ Fin m) (i j : F) :
    entryVal (mixedEntry m (e i).val (e j).val) = (maximallyMixed F).matrix i j := by
  have hm : Fintype.card F = m := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hpos : 0 < m := hm ▸ Fintype.card_pos (α := F)
  have hden : ((m-1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast Nat.sub_add_cancel hpos
  have he : (e i).val = (e j).val ↔ i = j :=
    (Fin.ext_iff.symm.trans e.apply_eq_iff_eq)
  simp only [mixedEntry, he, maximallyMixed, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hm]
  split
  · simp [entryVal_rat, Fraction.rat, hden]
  · simp [entryVal_zero]

def flatTable (d e m : ℕ) (c : QTable) : QTable :=
  tablePack d (m * e) fun i j a b =>
    entryTimes (mixedEntry m (a / e) (b / e)) (tableGet c i j (a % e) (b % e))

theorem flatTable_rec {d e m : α → ℕ} {c : α → QTable}
    (hd : Primrec d) (he : Primrec e) (hm : Primrec m) (hc : Primrec c) :
    Primrec fun z => flatTable (d z) (e z) (m z) (c z) := by
  unfold flatTable
  refine tablePack_rec hd (nat_mul.comp hm he) ?_
  have hz : Primrec (fun x : (((α × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) :=
    fst.comp (fst.comp (fst.comp fst))
  have hE := he.comp hz
  exact entryTimes_rec.comp
    (mixedEntry_rec (hm.comp hz) (nat_div.comp (snd.comp fst) hE) (nat_div.comp snd hE))
    (tableGet_rec (hc.comp hz) (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
      (nat_mod.comp (snd.comp fst) hE) (nat_mod.comp snd hE))

variable {d e m : ℕ} {ι ο κ F : Type}

theorem prodNumber_div (I : ι ≃ Fin d) (O : ο ≃ Fin e) (x : ι × ο) :
    (prodNumber I O x).val / e = (I x.1).val :=
  congrArg (fun z : Fin d × Fin e => z.1.val)
    (finProdFinEquiv.symm_apply_apply (I x.1, O x.2))

theorem prodNumber_mod (I : ι ≃ Fin d) (O : ο ≃ Fin e) (x : ι × ο) :
    (prodNumber I O x).val % e = (O x.2).val :=
  congrArg (fun z : Fin d × Fin e => z.2.val)
    (finProdFinEquiv.symm_apply_apply (I x.1, O x.2))

theorem BasisTable.prependFlat [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype κ] [Fintype F] [DecidableEq F] [Nonempty F]
    {T : KrausChannel ι ο κ} {I : ι ≃ Fin d} {O : ο ≃ Fin e} {c : QTable}
    (h : BasisTable T I O c) (E : F ≃ Fin m) :
    BasisTable (Delayed.Proof.prependFlat F T) I (prodNumber E O) (flatTable d e m c) := by
  intro i j a b
  rw [prependFlat_map, Matrix.kroneckerMap_apply, h, flatTable, tableGet_pack]
  simp only [prodNumber_div, prodNumber_mod, entryVal_times, mixedEntry_val]

end Delayed.Proof

end

section

/- Delayed.Proof.RectCode -/
/-!
# Rational rectangular factors

Both a weighted Gram decomposition and a rank factorization use arrays
of columns indexed by a product basis. The right rank factor is stored
by rows, so its decoding uses the transpose.
-/

set_option autoImplicit false
open Primrec Noncomputability
namespace Delayed.Proof

abbrev RectCode := List (List (List QEntry))

def rectGet (A : RectCode) (i a k : ℕ) : QEntry :=
  ((A.getD i []).getD a []).getD k entryZero

noncomputable def rectMatrix (d e n : ℕ) (A : RectCode) :
    Matrix (Fin d × Fin e) (Fin n) ℂ :=
  Matrix.of fun i k => entryVal (rectGet A i.1.val i.2.val k.val)

theorem rectGet_rec {α : Type} [Primcodable α] {A : α → RectCode} {i a k : α → ℕ}
    (hA : Primrec A) (hi : Primrec i) (ha : Primrec a) (hk : Primrec k) :
    Primrec fun z => rectGet (A z) (i z) (a z) (k z) :=
  (list_getD entryZero).comp ((list_getD []).comp ((list_getD []).comp hA hi) ha) hk

theorem rectMatrix_mem (d e n : ℕ) (A : RectCode) (i k) :
    rectMatrix d e n A i k ∈ rationalEntries := entryVal_mem _

theorem rectMatrix_surj {d e n : ℕ} (A : Matrix (Fin d × Fin e) (Fin n) ℂ)
    (h : ∀ i k, A i k ∈ rationalEntries) : ∃ c, rectMatrix d e n c = A := by
  choose f hf using fun i k => entryVal_surj _ (h i k)
  refine ⟨List.ofFn fun i => List.ofFn fun a => List.ofFn (f (i,a)), ?_⟩
  ext i k : 1
  simpa [rectMatrix, rectGet, List.getD_eq_getElem?_getD, i.1.isLt, i.2.isLt, k.isLt]
    using hf i k

def rectProduct (d e n : ℕ) (A B : RectCode) : QTable :=
  tablePack d e fun i j a b =>
    entrySum n fun k => entryTimes (rectGet A i a k) (rectGet B j b k)

theorem rectProduct_rec {α : Type} [Primcodable α] {d e n : α → ℕ} {A B : α → RectCode}
    (hd : Primrec d) (he : Primrec e) (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun z => rectProduct (d z) (e z) (n z) (A z) (B z) := by
  unfold rectProduct
  refine tablePack_rec hd he ?_
  refine entrySum_rec (hn.comp (fst.comp (fst.comp (fst.comp fst)))) (Primrec₂.mk ?_)
  have z : Primrec fun p : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp (fst.comp fst)))
  exact entryTimes_rec.comp
    (rectGet_rec (hA.comp z) (snd.comp (fst.comp (fst.comp (fst.comp fst))))
      (snd.comp (fst.comp fst)) snd)
    (rectGet_rec (hB.comp z) (snd.comp (fst.comp (fst.comp fst))) (snd.comp fst) snd)

end Delayed.Proof

end

section

/- Delayed.Proof.GramTable -/
/-! # A finite code for a weighted rational Gram decomposition -/

set_option autoImplicit false
open Primrec Noncomputability
namespace Delayed.Proof

abbrev GramWitness := ℕ × List Fraction × RectCode

def gramWeight (W : GramWitness) (k : ℕ) : Fraction := W.2.1.getD k (0,0,0)

def gramTable (d e : ℕ) (W : GramWitness) : QTable :=
  tablePack d e fun i j a b => entrySum W.1 fun k =>
    entryTimes (entryTimes (entryRat (gramWeight W k)) (rectGet W.2.2 i a k))
      (entryStar (rectGet W.2.2 j b k))

def NonnegativeWeights (W : GramWitness) : Prop :=
  ∀ k < W.1, 0 ≤ (gramWeight W k).rat

theorem gramWeight_rec : Primrec₂ gramWeight :=
  (list_getD (0,0,0)).comp (fst.comp (snd.comp fst)) snd

theorem nonnegativeWeights_rec : PrimrecPred NonnegativeWeights := by
  refine GramCode.bounded fst ?_
  refine (Fraction.lt_rec.comp (gramWeight_rec.comp fst snd) (const (0,0,0))).not.of_eq ?_
  intro z
  simp only [not_lt, Fraction.val, Rat.cast_le]
  rw [show Fraction.rat (0,0,0) = 0 from by simp [Fraction.rat]]

theorem gramTable_rec {α : Type} [Primcodable α] {d e : α → ℕ} {W : α → GramWitness}
    (hd : Primrec d) (he : Primrec e) (hw : Primrec W) :
    Primrec fun z => gramTable (d z) (e z) (W z) := by
  unfold gramTable
  refine tablePack_rec hd he ?_
  have h : Primrec fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ => W p.1.1.1.1 :=
    hw.comp (fst.comp (fst.comp (fst.comp fst)))
  refine entrySum_rec (fst.comp h) (Primrec₂.mk ?_)
  have A := snd.comp (snd.comp (h.comp (fst (β := ℕ))))
  exact entryTimes_rec.comp
    (entryTimes_rec.comp (entryRat_rec.comp (gramWeight_rec.comp (h.comp fst) snd))
      (rectGet_rec A (snd.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp (fst.comp fst)) snd))
    (entryStar_rec.comp
      (rectGet_rec A (snd.comp (fst.comp (fst.comp fst))) (snd.comp fst) snd))

end Delayed.Proof

end

section

/- Delayed.Proof.MatrixTable -/
/-! # Equality and trace tests on rational matrices with two index registers -/

set_option autoImplicit false
open Primrec Noncomputability
open scoped Matrix
namespace Delayed.Proof

theorem tableMatrix_surj {d e : ℕ} (X : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ)
    (h : ∀ i j, X i j ∈ rationalEntries) : ∃ c, tableMatrix d e c = X := by
  choose f hf using fun i j => entryVal_surj _ (h i j)
  refine ⟨List.ofFn fun i => List.ofFn fun j =>
    List.ofFn fun a => List.ofFn fun b => f (i,a) (j,b), ?_⟩
  ext i j : 1
  simpa [tableMatrix, tableGet, List.getD_eq_getElem?_getD, i.1.isLt, j.1.isLt,
    i.2.isLt, j.2.isLt] using hf i j

theorem tableMatrix_rect (d e n : ℕ) (A B : RectCode) :
    tableMatrix d e (rectProduct d e n A B) =
      rectMatrix d e n A * (rectMatrix d e n B)ᵀ := by
  ext i j : 1
  simp only [tableMatrix, Matrix.of_apply, rectProduct, tableGet_pack, entryVal_sum,
    entryVal_times, Matrix.mul_apply, Matrix.transpose_apply, rectMatrix]

def partialSum (e : ℕ) (c : QTable) (i j : ℕ) : QEntry :=
  entrySum e fun a => tableGet c i j a a

theorem partialSum_val (d e : ℕ) (c : QTable) (i j : Fin d) :
    entryVal (partialSum e c i.val j.val) = ∑ a, tableMatrix d e c (i,a) (j,a) :=
  entryVal_sum _ _

variable {α : Type} [Primcodable α] {d e : α → ℕ} {c c' : α → QTable}

theorem tableEq_rec (hd : Primrec d) (he : Primrec e) (hc : Primrec c) (hc' : Primrec c') :
    PrimrecPred fun z => tableMatrix (d z) (e z) (c z) = tableMatrix (d z) (e z) (c' z) := by
  let R (z : α) := ∀ i < d z, ∀ j < d z, ∀ a < e z, ∀ b < e z,
    entryVal (tableGet (c z) i j a b) = entryVal (tableGet (c' z) i j a b)
  have h : PrimrecPred R := by
    refine GramCode.bounded hd ?_
    refine GramCode.bounded (hd.comp fst) ?_
    refine GramCode.bounded (he.comp (fst.comp fst)) ?_
    refine GramCode.bounded (he.comp (fst.comp (fst.comp fst))) ?_
    have get (C : α → QTable) (hC : Primrec C) :
        Primrec fun p : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
          tableGet (C p.1.1.1.1) p.1.1.1.2 p.1.1.2 p.1.2 p.2 :=
      tableGet_rec (hC.comp (fst.comp (fst.comp (fst.comp fst))))
        (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd
    exact entryEq_rec (get c hc) (get c' hc')
  refine h.of_eq fun z => ⟨fun f => ?_, fun f i hi j hj a ha b hb => ?_⟩
  · ext i j : 1
    exact f _ i.1.isLt _ j.1.isLt _ i.2.isLt _ j.2.isLt
  · exact congrArg (fun M : Matrix (Fin (d z) × Fin (e z)) (Fin (d z) × Fin (e z)) ℂ =>
      M (⟨i,hi⟩,⟨a,ha⟩) (⟨j,hj⟩,⟨b,hb⟩)) f

theorem partialSum_rec {i j : α → ℕ} (he : Primrec e) (hc : Primrec c)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec fun z => partialSum (e z) (c z) (i z) (j z) :=
  entrySum_rec he (tableGet_rec (hc.comp fst) (hi.comp fst) (hj.comp fst) snd snd).to₂

theorem unitTrace_rec (hd : Primrec d) (he : Primrec e) (hc : Primrec c) :
    PrimrecPred fun z => (tableMatrix (d z) (e z) (c z)).trace = 1 := by
  have h := entrySum_rec hd (partialSum_rec (he.comp fst) (hc.comp fst) snd snd).to₂
  refine (entryEq_rec h (const entryOne)).of_eq fun z => ?_
  simp only [entryVal_sum, entryVal_one, partialSum, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, tableMatrix, Matrix.of_apply]

theorem preservesTrace_rec (hd : Primrec d) (he : Primrec e) (hc : Primrec c) :
    PrimrecPred fun z => ∀ i j, ∑ a, tableMatrix (d z) (e z) (c z) (i,a) (j,a) =
      if i = j then 1 else 0 := by
  let R (z : α) := ∀ i < d z, ∀ j < d z,
    entryVal (partialSum (e z) (c z) i j) = entryVal (if i = j then entryOne else entryZero)
  have h : PrimrecPred R := by
    refine GramCode.bounded hd (GramCode.bounded (hd.comp fst) ?_)
    exact entryEq_rec
      (partialSum_rec (he.comp (fst.comp fst)) (hc.comp (fst.comp fst)) (snd.comp fst) snd)
      (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const entryOne) (const entryZero))
  refine h.of_eq fun z => ?_
  simp only [R, Fin.forall_iff, ← partialSum_val, Fin.mk.injEq, apply_ite entryVal,
    entryVal_one, entryVal_zero]

end Delayed.Proof

end

section

/- Delayed.Proof.TablePSD -/
/-!
# Positive semidefiniteness and rational witnesses

A weighted Gram certificate yields a positive semidefinite matrix by
congruence with the diagonal weight matrix. This same test applies to
arbitrary Gaussian-rational matrices and to the Choi matrix of a table.
-/

open Nonadditivity.Channels
open scoped Matrix ComplexOrder

namespace Delayed.Proof

theorem rational_psd_iff {d : Type} [Fintype d] [DecidableEq d]
    (X : Matrix d d ℂ) (hRat : ∀ i j, X i j ∈ rationalEntries) :
    X.PosSemidef ↔ ∃ (n : ℕ) (w : Fin n → ℚ) (A : Matrix d (Fin n) ℂ),
      (∀ k, 0 ≤ w k) ∧ (∀ i k, A i k ∈ rationalEntries) ∧
      ∀ i j, X i j = ∑ k, (w k : ℂ) * A i k * star (A j k) := by
  refine ⟨fun hX => rational_psd X hX hRat, ?_⟩
  rintro ⟨n, w, A, hw, _, he⟩
  have hd : (Matrix.diagonal (fun k => (w k : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro k
    change 0 ≤ (w k : ℂ)
    exact Complex.nonneg_iff.mpr ⟨(show 0 ≤ (w k : ℝ) by exact_mod_cast hw k), rfl⟩
  have eq : X = A * Matrix.diagonal (fun k => (w k : ℂ)) * Aᴴ := by
    ext i j : 1
    rw [he, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_comm (w k : ℂ)]
  rw [eq]
  exact hd.mul_mul_conjTranspose_same A

theorem table_psd_iff (d e : ℕ) (c : QTable) :
    (tableMatrix d e c).PosSemidef ↔
      ∃ (n : ℕ) (w : Fin n → ℚ) (A : Matrix (Fin d × Fin e) (Fin n) ℂ),
        (∀ k, 0 ≤ w k) ∧ (∀ i k, A i k ∈ rationalEntries) ∧
        ∀ i j, tableMatrix d e c i j = ∑ k, (w k : ℂ) * A i k * star (A j k) :=
  rational_psd_iff _ (fun _ _ => entryVal_mem _)

theorem table_iff_psd (d e : ℕ) (c : QTable) :
    (∃ v, ∃ T : KrausChannel (Fin d) (Fin e) (Fin v), TableFor T c) ↔
      (tableMatrix d e c).PosSemidef ∧
      (∀ i j, ∑ a, tableMatrix d e c (i, a) (j, a) = if i = j then 1 else 0) := by
  rw [table_psd_iff, table_iff_gram]

end Delayed.Proof

end

section

/- Delayed.Proof.GramCheck -/
/-!
# Checking positivity and channel validity

A single certificate format applies both to the input density matrix
and to the two Choi matrices. The trace test distinguishes the two uses.
-/

set_option autoImplicit false
open Primrec Noncomputability Nonadditivity.Channels
open scoped ComplexOrder
namespace Delayed.Proof

def GramCheck (d e : ℕ) (c : QTable) (W : GramWitness) : Prop :=
  NonnegativeWeights W ∧ tableMatrix d e c = tableMatrix d e (gramTable d e W)

def ChannelCheck (d e : ℕ) (c : QTable) (W : GramWitness) : Prop :=
  GramCheck d e c W ∧
    ∀ i j, ∑ a, tableMatrix d e c (i,a) (j,a) = if i = j then 1 else 0

theorem tableMatrix_gram (d e : ℕ) (W : GramWitness) (i j) :
    tableMatrix d e (gramTable d e W) i j = ∑ k : Fin W.1,
      ((gramWeight W k.val).rat : ℂ) * rectMatrix d e W.1 W.2.2 i k *
        star (rectMatrix d e W.1 W.2.2 j k) := by
  simp only [tableMatrix, Matrix.of_apply, gramTable, tableGet_pack, entryVal_sum,
    entryVal_times, entryVal_rat, entryVal_star, rectMatrix]

theorem gramCheck_iff (d e : ℕ) (c : QTable) :
    (∃ W, GramCheck d e c W) ↔ (tableMatrix d e c).PosSemidef := by
  rw [table_psd_iff]
  constructor
  · rintro ⟨W, hw, h⟩
    refine ⟨W.1, fun k => (gramWeight W k.val).rat, rectMatrix d e W.1 W.2.2,
      fun k => hw k.val k.isLt, rectMatrix_mem _ _ _ _, ?_⟩
    intro i j
    rw [h, tableMatrix_gram]
  · rintro ⟨n,w,A,hw,hA,h⟩
    choose f hf using fun k => Fraction.rat_surjective (w k)
    obtain ⟨B,rfl⟩ := rectMatrix_surj A hA
    let W : GramWitness := (n, List.ofFn f, B)
    have val (k : Fin n) : (gramWeight W k.val).rat = w k := by
      simpa [gramWeight, W, List.getD_eq_getElem?_getD, k.isLt] using hf k
    refine ⟨W, fun k hk => ?_, ?_⟩
    · exact (val ⟨k,hk⟩).symm ▸ hw ⟨k,hk⟩
    · ext i j : 1
      rw [tableMatrix_gram, h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [val]

theorem channelCheck_iff (d e : ℕ) (c : QTable) :
    (∃ W, ChannelCheck d e c W) ↔
      ∃ v, ∃ T : KrausChannel (Fin d) (Fin e) (Fin v), TableFor T c := by
  rw [table_iff_psd, ← gramCheck_iff]
  exact exists_and_right

variable {α : Type} [Primcodable α] {d e : α → ℕ} {c : α → QTable} {W : α → GramWitness}

theorem gramCheck_rec (hd : Primrec d) (he : Primrec e) (hc : Primrec c) (hw : Primrec W) :
    PrimrecPred fun z => GramCheck (d z) (e z) (c z) (W z) :=
  (nonnegativeWeights_rec.comp hw).and (tableEq_rec hd he hc (gramTable_rec hd he hw))

theorem channelCheck_rec (hd : Primrec d) (he : Primrec e) (hc : Primrec c) (hw : Primrec W) :
    PrimrecPred fun z => ChannelCheck (d z) (e z) (c z) (W z) :=
  (gramCheck_rec hd he hc hw).and (preservesTrace_rec hd he hc)

end Delayed.Proof

end

section

/- Delayed.Proof.KrausBound -/
/-!
# A dimension bound for the Kraus family

A spectral decomposition of the Choi matrix gives at most one Kraus
operator per input-output pair, allowing zero operators.
-/

open Nonadditivity.Channels QIT.MatrixMap

namespace Delayed.Proof

/-- A channel admits an equivalent Kraus realization indexed by the input
and output basis labels. The maps agree on all matrices. -/
theorem exists_bounded_kraus {ι ο κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ο] [Fintype κ] (T : KrausChannel ι ο κ) :
    ∃ S : KrausChannel ι ο (ι × ο), S.map = T.map := by
  classical
  obtain ⟨K, hK⟩ := exists_kraus_of_choi_psd (ofKraus T.kraus)
    (ofKraus_completelyPositive T.kraus)
  have htrace : IsTracePreserving (ofKraus K) := by
    rw [← hK]
    exact T.trace_map
  have hcomplete : ∑ k, (K k).conjTranspose * K k = 1 := by
    simpa only [krausAdjoint, Matrix.mul_one] using
      krausAdjoint_one_of_tracePreserving K htrace
  refine ⟨⟨K, hcomplete⟩, ?_⟩
  funext X
  exact LinearMap.congr_fun hK.symm X

end Delayed.Proof

end

section

/- Delayed.Proof.UnitaryCompletion -/
/-!
# Completing specified columns of an isometry

The injection specifies the input coordinates on which the unitary
must agree with the given isometry. The other columns are unrestricted.
-/

set_option autoImplicit false
open scoped Matrix InnerProductSpace

namespace Delayed.Proof

variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

omit [Fintype ι] in
theorem complete_columns (A : Matrix ο ι ℂ) (hA : Aᴴ * A = 1) (e : ι ↪ ο) :
    ∃ U : unitary (Matrix ο ο ℂ), ∀ i a, (U : Matrix ο ο ℂ) a (e i) = A a i := by
  let w : ι → EuclideanSpace ℂ ο := fun i => WithLp.toLp 2 (fun a => A a i)
  let v := Function.extend e w (fun _ => 0)
  have hv (i : ι) : v (e i) = w i := e.injective.extend_apply w (fun _ => 0) i
  have h : Orthonormal ℂ ((Set.range e).restrict v) := by
    rw [show (Set.range e).restrict v = fun u => v u.val from rfl, orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hA
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hij
    simp only [hv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, w]
    by_cases he : i = j
    · subst j
      simpa [mul_comm] using! hij
    · have hn : (⟨e i, Set.mem_range_self i⟩ : Set.range e) ≠ ⟨e j, Set.mem_range_self j⟩ :=
        fun H => he (e.injective (congrArg Subtype.val H))
      rw [if_neg hn]
      simpa [mul_comm, he] using! hij
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let M : Matrix ο ο ℂ := Matrix.of fun a i => b i a
  have hM : M ∈ unitary (Matrix ο ο ℂ) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j : 1
    have hij := (orthonormal_iff_ite.mp b.orthonormal) i j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.one_apply,
      mul_comm] using hij
  refine ⟨⟨M, hM⟩, fun i a => ?_⟩
  change b (e i) a = A a i
  rw [hb (e i) ⟨i, rfl⟩, hv]

end Delayed.Proof

end


