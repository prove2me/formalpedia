-- Prove2me | Definitions.hex_70.hex_7d.Def_DVCollision
-- name    : DVCollision
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:41:37.461573+00:00
-- url     : https://prove2.me/theorems/707dccc5-90f3-5875-99fe-601c4d778d85
-- title:
--   Collision scores under unitary translations
-- statement:
--   The trace overlaps of a positive operator with its unitary translates give a common law on the displacement labels. Window tests and score increments compare masks through this law.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.Collision, CapacityGap.MaskAffinity, CapacityGap.WindowTests, CapacityGap.MaskWindow.

import Definitions.hex_b8.hex_e7.Def_DVLaw
import Definitions.hex_0a.hex_36.Def_DVWidths
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

section

/- CapacityGap.Collision -/
noncomputable section
namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

def translate {G : Type*} (U : G → unitary (Matrix d d ℂ)) (y : G) (X : Matrix d d ℂ) :=
  (U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ

private theorem translate_trace {G : Type*} (U : G → unitary (Matrix d d ℂ))
    (y : G) (X : Matrix d d ℂ) : (translate U y X).trace = X.trace := by
  unfold translate
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem translate_mul {G : Type*} (U : G → unitary (Matrix d d ℂ))
    (y : G) (X Y : Matrix d d ℂ) : translate U y (X*Y) = translate U y X * translate U y Y := by
  let M : Matrix d d ℂ := U y
  have h : Mᴴ * M = 1 := Unitary.coe_star_mul_self (U y)
  change M * (X*Y) * Mᴴ = (M * X * Mᴴ) * (M * Y * Mᴴ)
  calc
    _ = M * X * (Mᴴ * M) * Y * Mᴴ := by rw [h, Matrix.mul_one, Matrix.mul_assoc M X Y]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Scalar phases cancel in conjugation by a projective representation. -/
theorem translate_add {G : Type*} [Add G] (U : G → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (y z : G) (X : Matrix d d ℂ) : translate U y (translate U z X) = translate U (y+z) X := by
  obtain ⟨c,hc,hm⟩ := hmul y z
  have eq : translate U y (translate U z X) =
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ)) * X *
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ))ᴴ := by
    simp only [translate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [eq,hm]
  simp [translate, Matrix.conjTranspose_smul, smul_smul, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, hc]

/-- In a finite projective group twirl, its squared Hilbert–Schmidt trace is
the average overlap of the original matrix with its translates. -/
theorem twirl_square {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) :
    let Y := (KrausChannel.uniformUnitary U).map X
    (Y*Y).trace = ((Fintype.card G : ℂ)⁻¹) * ∑ y, (X * translate U y X).trace := by
  classical
  let D : ℂ := Fintype.card G
  have hD : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero (α := G)
  have pair (y z : G) : (translate U y X * translate U z X).trace =
      (X * translate U (z-y) X).trace := by
    rw [← translate_trace U y (X * translate U (z-y) X), translate_mul, hact, add_sub_cancel]
  have row (y : G) : ∑ z, (X * translate U (y-z) X).trace =
      ∑ z, (X * translate U z X).trace :=
    (Equiv.subLeft y).sum_comp (fun z => (X * translate U z X).trace)
  have map_eq : (KrausChannel.uniformUnitary U).map X = D⁻¹ • ∑ y, translate U y X := by
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, translate, D, Finset.smul_sum]
  dsimp only
  rw [map_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, pair, row, Finset.sum_const, nsmul_eq_mul]
  change D⁻¹ * (D * (D⁻¹ * _)) = D⁻¹ * _
  field_simp

variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

/-- Counting the equal-size fibers of coordinate erasure. -/
theorem erase_sum (A : Finset (Fin m)) (f : V → ℝ) :
    (∑ y, f (MaskAction.erase (fun i => decide (i ∈ A)) y)) =
      (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then f y else 0 := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => ZMod p)
  let B := {i : Fin m // i ∉ A}
  let r := fun (a : A → ZMod p) (b : B → ZMod p) => E.symm (a,b)
  have er (a : A → ZMod p) (b : B → ZMod p) :
      MaskAction.erase (fun i => decide (i ∈ A)) (r a b) = r 0 b := by
    ext i
    by_cases hi : i ∈ A <;> simp [MaskAction.erase, E, r, Equiv.piEquivPiSubtypeProd, hi]
  have zero (a : A → ZMod p) (b : B → ZMod p) :
      (∀ i ∈ A, r a b i = 0) ↔ a = 0 := by
    constructor
    · intro h
      ext ⟨i,hi⟩
      simpa [r,E,Equiv.piEquivPiSubtypeProd,hi] using! h i hi
    · rintro rfl i hi
      simp [r,E,Equiv.piEquivPiSubtypeProd,hi]
  rw [← E.symm.sum_comp (fun y => f (MaskAction.erase (fun i => decide (i ∈ A)) y)),
      ← E.symm.sum_comp (fun y => if ∀ i ∈ A, y i = 0 then f y else 0),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ a : A → ZMod p, ∑ b : B → ZMod p,
      f (MaskAction.erase (fun i => decide (i ∈ A)) (r a b))) =
    (p:ℝ)^A.card * ∑ a : A → ZMod p, ∑ b : B → ZMod p,
      if ∀ i ∈ A, r a b i = 0 then f (r a b) else 0
  simp_rw [er, zero, Finset.sum_ite_irrel]
  simp

private theorem twirl_square_re {G : Type*} [Fintype G] [AddCommGroup G] (u : G → unitary (Matrix d d ℂ))
      (X : Matrix d d ℂ)
      (ha : ∀ y z X, translate u y (translate u z X) = translate u (y+z) X) :
      let b := (KrausChannel.uniformUnitary u).map X
      (b*b).trace.re = ∑ y, (Fintype.card G : ℝ)⁻¹ * (X * translate u y X).trace.re := by
    have hc := congrArg Complex.re (twirl_square u ha X)
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum, ← Finset.mul_sum] using hc

/-- Finite nonnegative measure giving all masked square traces of one positive input. -/
theorem unnormalizedCollisionLaw (U : V → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (X : Matrix d d ℂ) (hX : X.PosSemidef) :
    ∃ μ : V → ℝ, (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y) = (let b := (KrausChannel.uniformUnitary U).map X; (b*b).trace.re) ∧
      ∀ A : Finset (Fin m),
        let b := (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map X
        (b*b).trace.re = (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then μ y else 0 := by
  classical
  let μ (y : V) : ℝ := (Fintype.card V : ℝ)⁻¹ * (X * translate U y X).trace.re
  have hμ (y : V) : 0 ≤ μ y := by
    dsimp only [μ]
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hUy : (translate U y X).PosSemidef :=
      hX.mul_mul_conjTranspose_same (U y : Matrix d d ℂ)
    have ht := AdjointPurity.trace_mul_nonneg (A := X) (B := translate U y X) hX hUy
    exact (Complex.nonneg_iff.mp ht).1
  have H := twirl_square_re U X (translate_add U hmul)
  refine ⟨μ,hμ,H.symm,?_⟩
  intro A
  let b := fun i => decide (i ∈ A)
  let U' := fun y => U (MaskAction.erase b y)
  have hadd (y z : V) : MaskAction.erase b (y+z) = MaskAction.erase b y + MaskAction.erase b z := by
    ext i
    cases hb : b i <;> simp [MaskAction.erase,hb]
  have ha (y z : V) (M : Matrix d d ℂ) : translate U' y (translate U' z M) = translate U' (y+z) M := by
    exact (translate_add U hmul _ _ _).trans (congrArg (fun x => translate U x M) (hadd y z).symm)
  exact (twirl_square_re U' X ha).trans (erase_sum A μ)

end Nonadditivity.Collision

namespace Nonadditivity.Collision

variable {m : ℕ} {Y : Type*} [Fintype Y]

/-- Exchanging the mask and word averages gives a product conditional on the
word. The word coordinates may be arbitrarily correlated. -/
theorem sprinkle_product (s h : ℝ) (μ : Y → ℝ) (zeroAt : Y → Fin m → Bool) :
    (∑ b : Fin m → Bool, Tilt.maskMass s b *
      ∑ y, μ y * ∏ i, (if b i then (if zeroAt y i then h else 0) else 1)) =
    ∑ y, μ y * ∏ i, (1+s*((if zeroAt y i then h else 0)-1)) := by
  classical
  simp_rw [Finset.mul_sum, mul_left_comm (Tilt.maskMass s _) (μ _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  congr 1
  unfold Tilt.maskMass
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => (if b then s else 1-s) * (if b then (if zeroAt y i then h else 0) else 1))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases hzi : zeroAt y i <;> simp <;> ring

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder

section MatrixSprinkling
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
open Channels

/-- The collision score of a single whitened matrix in the conditional channel. -/
def maskScore (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ)
    (A : Finset (Fin m)) : ℝ :=
  let Y := (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map X
  (Y*Y).trace.re

end MatrixSprinkling

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

end Nonadditivity.Collision

namespace Nonadditivity.Collision

variable {d : Type*} [Fintype d]

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]

/-- Every member of a projective group fixes its twirl by conjugation. -/
theorem conjugate_average (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) (y : G) :
    translate U y ((KrausChannel.uniformUnitary U).map X) =
      (KrausChannel.uniformUnitary U).map X := by
  classical
  let t : ℂ := ((Fintype.card G : ℝ)⁻¹:ℝ)
  have av : (KrausChannel.uniformUnitary U).map X = t • ∑ z, translate U z X := by
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, t, translate, Finset.smul_sum]
  rw [av]
  have eq : translate U y (t • ∑ z, translate U z X) = t • ∑ z, translate U y (translate U z X) := by
    simp only [translate,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  rw [eq]
  simp_rw [hact]
  exact congrArg (t • ·) (Equiv.sum_comp (Equiv.addLeft y) (fun z => translate U z X))

private theorem commuting_filter (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) (b : d → ℝ)
    (hb : (KrausChannel.uniformUnitary U).map X = Matrix.diagonal (fun i => (b i : ℂ)))
    (f : ℝ → ℝ) (y : G) :
    (U y : Matrix d d ℂ) * Matrix.diagonal (fun i => (f (b i):ℂ)) =
        Matrix.diagonal (fun i => (f (b i):ℂ)) * (U y : Matrix d d ℂ) := by
  have fix := conjugate_average U hact X y
  rw [hb] at fix
  have comm := congrArg (fun M => M * (U y : Matrix d d ℂ)) fix
  have cancel : (U y : Matrix d d ℂ)ᴴ * (U y : Matrix d d ℂ) = 1 := Unitary.coe_star_mul_self _
  simp only [translate,Matrix.mul_assoc,cancel,Matrix.mul_one] at comm
  ext i j
  have ent := congrArg (fun M : Matrix d d ℂ => M i j) comm
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at ent ⊢
  by_cases hij : b i = b j
  · rw [hij,mul_comm]
  · have hneq : (b i : ℂ) ≠ b j := by exact_mod_cast hij
    have hz : (U y : Matrix d d ℂ) i j = 0 := by
      apply (mul_eq_zero.mp (show ((b i : ℂ)-b j) * (U y : Matrix d d ℂ) i j = 0 by
        rw [sub_mul,←ent,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr hneq)
    simp [hz]

/-- The twirl over any subgroup or list of translates is a bimodule map for
filters of the full-twirl output, in an eigenbasis of that output. -/
theorem bin_filter_map {I : Type*} [Fintype I] [Nonempty I]
    (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (ρ : Matrix d d ℂ) (b : d → ℝ)
    (hb : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (f : ℝ → ℝ) (a : I → G) (X : Matrix d d ℂ) :
    let B := Matrix.diagonal (fun i => (f (b i):ℂ))
    let T := KrausChannel.uniformUnitary (fun i => U (a i))
    T.map (B*X*B) = B*T.map X*B := by
  classical
  let B := Matrix.diagonal (fun i => (f (b i):ℂ))
  have hB : Bᴴ = B := by simp [B]
  have each (t : I) :
      translate U (a t) (B*X*B) = B*translate U (a t) X*B := by
    let V : Matrix d d ℂ := U (a t)
    have comm : V*B = B*V := commuting_filter U hact ρ b hb f (a t)
    have adj : B*Vᴴ = Vᴴ*B := by simpa [hB] using! congrArg Matrix.conjTranspose comm
    change V*(B*X*B)*Vᴴ = B*(V*X*Vᴴ)*B
    calc
      _ = V*B*X*(B*Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [comm,adj]; simp only [Matrix.mul_assoc]
  dsimp only
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  exact Finset.sum_congr rfl (fun t _ => congrArg (_ • ·) (each t))

variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Enlarging a mask by r sites can raise the genuine square trace by at
most p^r, uniformly for every positive input and every blocklength. -/
theorem completion_purity_cost {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) {A B : Finset (Fin m)} (hab : A ⊆ B) :
    maskScore U ρ B ≤ (p:ℝ)^(B.card-A.card) * maskScore U ρ A := by
  classical
  obtain ⟨μ,hμ,_,h⟩ := unnormalizedCollisionLaw U hm ρ hρ
  have eq (S : Finset (Fin m)) : maskScore U ρ S =
      (p:ℝ)^S.card * ∑ y, if ∀ i ∈ S, y i = 0 then μ y else 0 := h S
  rw [eq,eq,←mul_assoc,←pow_add,Nat.sub_add_cancel (Finset.card_le_card hab)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : ∀ i ∈ B, y i = 0
  · have ha : ∀ i ∈ A, y i = 0 := fun i hi => hy i (hab hi)
    rw [if_pos hy, if_pos ha]
  · simp only [if_neg hy]
    exact ite_nonneg (hμ y) le_rfl

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The genuine unpinched conditional collision trace in a diagonal basis for b. -/
def relativeSquare {d : Type*} [Fintype d] [DecidableEq d] (b : d → ℝ) (γ : Matrix d d ℂ) : ℝ :=
  let R := Matrix.diagonal (fun i => (((Real.sqrt (Real.sqrt (b i)))⁻¹ : ℝ):ℂ))
  let H := R*γ*R
  (H*H).trace.re

end Nonadditivity.Collision

end
end

section

/- CapacityGap.MaskAffinity -/
noncomputable section
namespace Nonadditivity.MaskAffinity
open Channels Entropy MaskAction
open scoped MatrixOrder Matrix ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

/-- Retaining one extra mask coordinate multiplies the output by at most the
alphabet size in Loewner order. The removed coordinate's zero displacement
gives precisely the more-retained state inside the old Kraus average. -/
theorem adjacent_domination (U : (Fin m → ZMod p) → unitary (Mat d))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    ((conditionalChannel (Function.update b i true) U).output ρ).matrix ≤
      (p:ℝ) • ((conditionalChannel b U).output ρ).matrix := by
  classical
  let S := Equiv.funSplitAt i (ZMod p)
  let A (y : Fin m → ZMod p) := (U y : Mat d) * ρ.matrix * (U y : Mat d)ᴴ
  let c : ℝ := 1/Fintype.card (Fin m → ZMod p)
  have hA (y : Fin m → ZMod p) : 0 ≤ c • A y := smul_nonneg (by dsimp [c]; positivity)
    (ρ.positive.mul_mul_conjTranspose_same _).nonneg
  have havg (b' : Fin m → Bool) : ((conditionalChannel b' U).output ρ).matrix =
      ∑ y, c • A (erase b' y) := by
    change (conditionalChannel b' U).map ρ.matrix = _
    simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    apply Finset.sum_congr rfl
    intro y _
    ext u v : 1
    simp [c, A, Complex.real_smul, smul_eq_mul]
  have heq (k : ZMod p) (z : {j // j ≠ i} → ZMod p) :
      erase (Function.update b i true) (S.symm (k,z)) = erase b (S.symm (0,z)) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [erase, S, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [erase, S, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  let f (k : ZMod p) (z : {j // j ≠ i} → ZMod p) := c • A (erase b (S.symm (k,z)))
  have hsingle (z : {j // j ≠ i} → ZMod p) : f 0 z ≤ ∑ k, f k z :=
    Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hA _) (Finset.mem_univ 0)
  rw [havg, havg, ← S.symm.sum_comp (fun y => c • A (erase (Function.update b i true) y)),
    ← S.symm.sum_comp (fun y => c • A (erase b y)), Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [heq]
  change (∑ _ : ZMod p, ∑ z, f 0 z) ≤ (p : ℝ) • ∑ k, ∑ z, f k z
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ p,
    Finset.sum_comm (f := fun k z => f k z)]
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum (fun z _ => hsingle z)) (Nat.cast_nonneg _)

end Nonadditivity.MaskAffinity

end
end

section

/- CapacityGap.WindowTests -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

private noncomputable def bit (τ : ℝ → Option L) (l : L) (x : ℝ) : ℝ :=
  if τ x = some l then 1 else 0

/-- The projector of a positive-eigenvalue window. A value tagged none lies
outside the bins, allowing the kernel to be omitted. -/
def window (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) : Mat d :=
  spectral (basis a) (fun i => bit τ l (a.weights i))

private theorem m_spectral (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  simp only [spectral, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

private theorem sum_spectral {I : Type*} [Fintype I] (U : unitary (Mat d)) (f : I → d → ℝ) :
    (∑ k, spectral U (f k)) = spectral U (fun i => ∑ k, f k i) := by
  unfold spectral
  rw [← map_sum]
  congr 1
  ext i j : 1
  by_cases h : i=j <;> simp [Matrix.sum_apply, h]

private theorem mono_spectral (U : unitary (Mat d)) {f g : d → ℝ} (h : ∀ i, f i ≤ g i) :
    spectral U f ≤ spectral U g := by
  have hn := (spectral_psd U (fun i => g i-f i) (fun i => sub_nonneg.mpr (h i))).nonneg
  apply sub_nonneg.mp
  convert hn using 1
  unfold spectral
  rw [← map_sub, Matrix.diagonal_sub]
  congr 2
  funext i
  simp

private theorem spec_one (U : unitary (Mat d)) : spectral U (fun _ => 1) = 1 := by
  simp [spectral]

omit [Fintype L] in
private theorem bit_nonneg (τ : ℝ → Option L) (l : L) (x : ℝ) : 0 ≤ bit τ l x := by
  unfold bit; split <;> norm_num

omit [Fintype L] in
theorem window_effect (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    0 ≤ window a τ l ∧ window a τ l ≤ 1 ∧ window a τ l * window a τ l = window a τ l := by
  refine ⟨(spectral_psd _ _ (fun i => bit_nonneg _ _ _)).nonneg, ?_, ?_⟩
  · rw [← spec_one (basis a)]
    apply mono_spectral
    intro i
    unfold bit; split <;> norm_num
  · unfold window
    rw [m_spectral]
    congr 1
    funext i
    unfold bit; split <;> norm_num

private theorem window_sum_le (a : DensityMatrix d) (τ : ℝ → Option L) : ∑ l, window a τ l ≤ 1 := by
  unfold window
  rw [sum_spectral, ← spec_one (basis a)]
  apply mono_spectral
  intro i
  cases h : τ (a.weights i) <;> simp [bit, h]

/-- The matched-bin test on the original Hilbert space. -/
def binnedEffect (a b : DensityMatrix d) (τ υ : ℝ → Option L) : Mat d :=
  ∑ l, window b υ l * window a τ l * window b υ l

theorem binned_effect_bounds (a b : DensityMatrix d) (τ υ : ℝ → Option L) :
    0 ≤ binnedEffect a b τ υ ∧ binnedEffect a b τ υ ≤ 1 := by
  have hQ (l : L) := window_effect b υ l
  have hP (l : L) := window_effect a τ l
  have hs (l : L) : (window b υ l)ᴴ = window b υ l :=
    (Matrix.nonneg_iff_posSemidef.mp (hQ l).1).isHermitian.eq
  constructor
  · apply Finset.sum_nonneg
    intro l _
    simpa only [hs] using! ((Matrix.nonneg_iff_posSemidef.mp (hP l).1).mul_mul_conjTranspose_same
      (window b υ l)).nonneg
  · apply le_trans _ (window_sum_le b υ)
    apply Finset.sum_le_sum
    intro l _
    have h := (Matrix.le_iff.mp (hP l).2.1).mul_mul_conjTranspose_same (window b υ l)
    simpa only [hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (hQ l).2.2,
      ← Matrix.le_iff] using h

private def binMass (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) : Mat d :=
  spectral (basis a) (fun i => a.weights i * bit τ l (a.weights i))

omit [Fintype L] in
private theorem mass_props (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    0 ≤ binMass a τ l ∧ binMass a τ l ≤ a.matrix ∧
      binMass a τ l * window a τ l = binMass a τ l ∧
      window a τ l * binMass a τ l = binMass a τ l := by
  refine ⟨(spectral_psd _ _ (fun i => mul_nonneg (a.weights_nonneg i) (bit_nonneg _ _ _))).nonneg,
    ?_, ?_, ?_⟩
  · rw [← spectral_weights a]
    apply mono_spectral
    intro i
    unfold bit
    split <;> simp [a.weights_nonneg]
  all_goals
    unfold binMass window
    rw [m_spectral]
    congr 1
    funext i
    unfold bit; split <;> simp

private theorem mass_sum (a : DensityMatrix d) (τ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) : ∑ l, binMass a τ l = a.matrix := by
  unfold binMass
  rw [sum_spectral, ← spectral_weights a]
  congr 1
  funext i
  cases h : τ (a.weights i) with
  | none => simp [hc i h]
  | some l => simp [bit, h, mul_ite]

/-- Joint probability that the two measured eigenvalues occupy the same
positive bin, in the actual spectral-pair law. -/
def agreedMass (a b : DensityMatrix d) (τ υ : ℝ → Option L) : ℝ :=
  ∑ l, ∑ i, ∑ j, (a.weights i * bit τ l (a.weights i)) * bit υ l (b.weights j) *
      mix (basis a) (basis b) i j

/-- The probability appearing in the acceptance bound is exactly the
mismatched-bin mass for successive spectral measurements, including kernels. -/
theorem disagreement_eq (a b : DensityMatrix d) (τ υ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) :
    1-agreedMass a b τ υ =
      ∑ i, ∑ j, if τ (a.weights i) = υ (b.weights j) then 0
        else a.weights i * mix (basis a) (basis b) i j := by
  let w (i j : d) := a.weights i * mix (basis a) (basis b) i j
  have hnorm : (∑ i, ∑ j, w i j) = 1 := by
    simp only [w, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have rearr : agreedMass a b τ υ = ∑ i, ∑ j, ∑ l,
      (a.weights i * bit τ l (a.weights i)) * bit υ l (b.weights j) *
        mix (basis a) (basis b) i j := by
    rw [agreedMass, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [← hnorm, rearr, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases tx : τ (a.weights i) with
  | none =>
    have hzero := hc i tx
    simp [w, bit, hzero]
  | some l =>
    cases ty : υ (b.weights j) with
    | none => simp [w, bit, tx, ty]
    | some v =>
      by_cases h : l=v <;> simp [w, bit, tx, ty, h, mul_ite, ite_mul]

private theorem accepted_bin (A B P Q : Mat d) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hP : 0 ≤ P) (hQ : Qᴴ = Q) (hBP : B*P=B) (hPB : P*B=B) :
    2*(B*Q).trace.re - B.trace.re ≤ (A*(Q*P*Q)).trace.re := by
  let J := 1-Q
  have hJ : Jᴴ = J := by simp [J, hQ]
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same J
  rw [hJ] at h₁
  have hpos := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg
    (Matrix.nonneg_iff_posSemidef.mp hB) h₁)).1
  have hcyc : (B*Q*P).trace = (B*Q).trace := by rw [Matrix.trace_mul_cycle, hPB]
  have heq : B*(J*P*J) = B*P - B*P*Q - B*Q*P + B*(Q*P*Q) := by
    dsimp [J]; noncomm_ring
  rw [heq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcyc, hBP] at hpos
  change 0 ≤ (B.trace.re - (B*Q).trace.re - (B*Q).trace.re + (B*(Q*P*Q)).trace.re) at hpos
  have h₂ := (Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same Q
  rw [hQ] at h₂
  have hm := trace_mono _ h₂ hBA
  rw [Matrix.trace_mul_comm (Q*P*Q) B, Matrix.trace_mul_comm (Q*P*Q) A] at hm
  linarith only [hpos, hm]

/-- Noncommuting eigenwindows preserve acceptance to within twice the
spectral-pair disagreement probability. Null eigenvalues need no bin. -/
theorem binned_acceptance (a b : DensityMatrix d) (τ υ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) :
    1-2*(1-agreedMass a b τ υ) ≤ (a.matrix * binnedEffect a b τ υ).trace.re := by
  let B := binMass a τ
  let P := window a τ
  let Q := window b υ
  have h (l : L) := accepted_bin a.matrix (B l) (P l) (Q l) (mass_props a τ l).1
    (mass_props a τ l).2.1 (window_effect a τ l).1
    (Matrix.nonneg_iff_posSemidef.mp (window_effect b υ l).1).isHermitian.eq
    (mass_props a τ l).2.2.1 (mass_props a τ l).2.2.2
  have hh := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => h l)
  have hag : (∑ l, (B l*Q l).trace.re) = agreedMass a b τ υ := by
    unfold agreedMass
    apply Finset.sum_congr rfl
    intro l _
    apply spectral_pair
  have hsum : (∑ l, (B l).trace.re) = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, show ∑ l, B l = a.matrix from mass_sum a τ hc,
      a.normalized, Complex.one_re]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hag, hsum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.mul_sum] at hh
  change _ ≤ (a.matrix * (∑ l, Q l * P l * Q l)).trace.re
  linarith only [hh]

private theorem smul_spectral (U : unitary (Mat d)) (r : ℝ) (f : d → ℝ) :
    r • spectral U f = spectral U (fun i => r * f i) := by
  have h : r • Matrix.diagonal (fun i => (f i : ℂ)) =
      Matrix.diagonal (fun i => ((r*f i : ℝ) : ℂ)) := by
    ext i j : 1
    by_cases h : i=j <;> simp [h, Matrix.smul_apply, Complex.real_smul]
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, h]

omit [Fintype L] in
private theorem window_eq_cfc (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    window a τ l = cfc (bit τ l) a.matrix := by
  rw [a.positive.isHermitian.cfc_eq]
  rfl

open Channels

/-- When every Kraus operator commutes with the output, its core fixes the
output spectral windows bimodularly. The matched-bin test obeys the packing
bound calculated from the two bins' eigenvalue endpoints. -/
theorem binned_core_packing {I : Type*} [Fintype I] (T : KrausChannel d d I)
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (scale : L → ℝ) (cap : ℝ)
    (hs : ∀ l, 0 ≤ scale l) (hcap : 0 ≤ cap)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → 1 ≤ scale l * a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → scale l * (T.output a).weights j ≤ cap) :
    T.map (binnedEffect a (T.output a) τ υ) ≤ cap • (1 : Mat d) := by
  let b := T.output a
  let P := window a τ
  let Q := window b υ
  have hQ (l : L) : (Q l)ᴴ = Q l := (Matrix.nonneg_iff_posSemidef.mp
    (window_effect b υ l).1).isHermitian.eq
  have hcomm (l : L) (k : I) : Commute (Q l) (T.kraus k) := by
    dsimp [Q]
    rw [window_eq_cfc]
    exact (hfix k).cfc_real _
  have bimodule (l : L) : T.map (Q l * P l * Q l) = Q l * T.map (P l) * Q l := by
    unfold KrausChannel.map
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    let V := T.kraus k
    have hc : Q l * V = V * Q l := (hcomm l k).eq
    have hd := congrArg Matrix.conjTranspose hc
    simp only [Matrix.conjTranspose_mul, hQ] at hd
    change V*(Q l * P l * Q l)*Vᴴ = Q l*(V*P l*Vᴴ)*Q l
    rw [show V*(Q l * P l * Q l)*Vᴴ = (V*Q l)*P l*(Q l*Vᴴ) by noncomm_ring, ← hc, ← hd]
    noncomm_ring
  have lo (l : L) : P l ≤ scale l • a.matrix := by
    rw [← spectral_weights a, smul_spectral]
    apply mono_spectral
    intro i
    by_cases h : τ (a.weights i) = some l
    · simpa [bit, h] using! hlower l i h
    · simpa [bit, h] using! mul_nonneg (hs l) (a.weights_nonneg i)
  have map_le (l : L) : T.map (P l) ≤ scale l • b.matrix := by
    have h := T.map_posSemidef _ (Matrix.le_iff.mp (lo l))
    change (T.linearMap (scale l • a.matrix-P l)).PosSemidef at h
    rw [map_sub, T.linearMap.map_smul_of_tower] at h
    exact h
  have hi (l : L) : Q l*(scale l • b.matrix)*Q l ≤ cap • Q l := by
    rw [← spectral_weights b, smul_spectral]
    dsimp only [Q, window]
    rw [m_spectral, m_spectral, smul_spectral]
    apply mono_spectral
    intro j
    by_cases h : υ (b.weights j) = some l
    · simpa [bit, h] using! hupper l j h
    · simp [bit, h]
  change T.linearMap (∑ l, Q l*P l*Q l) ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ l, cap • Q l := by
      apply Finset.sum_le_sum
      intro l _
      change T.map (Q l * P l * Q l) ≤ _
      rw [bimodule]
      apply le_trans _ (hi l)
      have h := (Matrix.le_iff.mp (map_le l)).mul_mul_conjTranspose_same (Q l)
      simpa only [hQ, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] using! h
    _ ≤ _ := by rw [← Finset.smul_sum]; exact smul_le_smul_of_nonneg_left (window_sum_le b υ) hcap

/-- The single-coordinate binary test, with the paper's packing factor
and the exact disagreement probability under the pair of eigenspaces.
The lower endpoints are positive and the log windows have width ω. -/
theorem binned_local_test {I : Type*} [Fintype I] (T : KrausChannel d d I)
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (z : L → ℝ) (K ω : ℝ)
    (hK : 0 < K) (hz : ∀ l, 0 < z l)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → K*z l ≤ a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → (T.output a).weights j ≤ Real.exp ω*z l) :
    let b := T.output a
    let P := binnedEffect a b τ υ
    0 ≤ P ∧ P ≤ 1 ∧ 1-2*(1-agreedMass a b τ υ) ≤ (a.matrix*P).trace.re ∧
      T.map P ≤ (K⁻¹ * Real.exp ω) • (1 : Mat d) := by
  refine ⟨(binned_effect_bounds a _ τ υ).1, (binned_effect_bounds a _ τ υ).2,
    binned_acceptance a _ τ υ hc, ?_⟩
  apply binned_core_packing T a τ υ (fun l => (K*z l)⁻¹) _ (fun l => (inv_pos.mpr (mul_pos hK (hz l))).le)
    (mul_nonneg (inv_nonneg.mpr hK.le) (Real.exp_pos _).le) hfix
  · intro l i h
    rw [inv_mul_eq_div, one_le_div (mul_pos hK (hz l))]
    exact hlower l i h
  · intro l j h
    rw [inv_mul_eq_div, div_le_iff₀ (mul_pos hK (hz l))]
    calc
      _ ≤ Real.exp ω * z l := hupper l j h
      _ = _ := by field_simp

end Nonadditivity.Affinity

end
end

section

/- CapacityGap.MaskWindow -/
noncomputable section
namespace Nonadditivity.MaskCore
open Channels Entropy
open scoped Matrix MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

/-- A projective finite group average commutes with every Kraus operator,
including on states with nontrivial kernel. -/
theorem projective_twirl_commutes {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (a : DensityMatrix d) (y : G) :
    Commute ((KrausChannel.uniformUnitary U).output a).matrix
      ((KrausChannel.uniformUnitary U).kraus y) := by
  let T := KrausChannel.uniformUnitary U
  let b := T.output a
  let N : ℂ := Fintype.card G
  have heq : b.matrix = N⁻¹ • ∑ k, Collision.translate U k a.matrix := by
    change (KrausChannel.uniformUnitary U).map _ = _
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Collision.translate, N, Finset.smul_sum]
  have hs : Collision.translate U y b.matrix = b.matrix := by
    rw [heq]
    dsimp only [Collision.translate]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    change (∑ z, Collision.translate U y (Collision.translate U z a.matrix)) = _
    simp_rw [Collision.translate_add U hmul]
    exact Equiv.sum_comp (Equiv.addLeft y) (fun z => Collision.translate U z a.matrix)
  have hU : (U y : Mat d)ᴴ * U y = 1 := Unitary.coe_star_mul_self _
  have comm : Commute b.matrix (U y : Mat d) := by
    have h := congrArg (fun X : Mat d => X*(U y : Mat d)) hs
    dsimp only [Collision.translate] at h
    rw [Matrix.mul_assoc _ (U y : Mat d)ᴴ, hU, Matrix.mul_one] at h
    exact h.symm
  change Commute b.matrix ((Real.sqrt (1/Fintype.card G:ℝ):ℂ) • (U y : Mat d))
  exact comm.smul_right _

/-- The core Kraus commutation used in logarithmic-window packing holds
for every actual mask of a projective Weyl family. -/
theorem mask_core_commutes {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (b : Fin m → Bool) (a : DensityMatrix d) (y : Fin m → ZMod p) :
    Commute ((MaskAction.conditionalChannel b U).output a).matrix
      ((MaskAction.conditionalChannel b U).kraus y) := by
  apply projective_twirl_commutes
  intro x z
  have h : MaskAction.erase b (x+z) = MaskAction.erase b x + MaskAction.erase b z := by
    funext j
    cases h : b j <;> simp [MaskAction.erase, h]
  rw [h]
  exact hmul _ _

end Nonadditivity.MaskCore

end
end

section

/- CapacityGap.FineWindow -/
noncomputable section
namespace Nonadditivity.FineWindow
open Affinity Channels Entropy
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Every constructed test belongs to the double commutant of the two input
densities: it commutes with every symmetry shared by both physical states. -/
theorem binned_commutes {L : Type*} [Fintype L] [DecidableEq L] (a b : DensityMatrix d)
    (τ υ : ℝ → Option L) (X : Mat d) (ha : Commute a.matrix X) (hb : Commute b.matrix X) :
    Commute (binnedEffect a b τ υ) X := by
  have hh (c : DensityMatrix d) (v : ℝ → Option L) (l : L) (h : Commute c.matrix X) :
      Commute (window c v l) X := by
    rw [show window c v l = cfc (fun x : ℝ => if v x = some l then (1:ℝ) else 0) c.matrix by
      rw [c.positive.isHermitian.cfc_eq]; rfl]
    exact h.cfc_real _
  apply Commute.sum_left
  intro l _
  exact ((hh b υ l hb).mul_left (hh a τ l ha)).mul_left (hh b υ l hb)

end Nonadditivity.FineWindow

end
end

section

/- CapacityGap.MaskDerivative -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def bit (p : ℝ) (x : Bool) := if x then p else 1-p

def mean (f : (I → Bool) → ℝ) (p : ℝ) :=
  ∑ b, (∏ i, bit p (b i)) * f b

def increment (f : (I → Bool) → ℝ) (i : I) (b : I → Bool) :=
  f (Function.update b i true) - f (Function.update b i false)

private def omitWeight (p : ℝ) (i : I) (b : I → Bool) :=
  ∏ j ∈ univ.erase i, bit p (b j)

private theorem coordinate (p : ℝ) (f : (I → Bool) → ℝ) (i : I) :
    (∑ b : I → Bool, omitWeight p i b * (if b i then (1:ℝ) else -1) * f b) =
      mean (increment f i) p := by
  classical
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have at_i (x) (a) : form x a i = x := by simp [form, E]
  have elsewhere (x) (a) (j : I) (h : j ≠ i) : form x a j = a ⟨j,h⟩ := by
    simp [form,E,h]
  have upd (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [at_i]
    · simp [Function.update_of_ne h, elsewhere _ _ _ h]
  have om (x) (a) : omitWeight p i (form x a) = omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [elsewhere _ _ _ (Finset.ne_of_mem_erase hj)]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), at_i, ← om x a]
    rfl
  unfold mean
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (∏ j, bit p (b j)) * increment f i b),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change omitWeight p i (form true a) * _ * _ + omitWeight p i (form false a) * _ * _ = _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, upd, at_i, om true]
  rw [mass true a, mass false a]
  simp only [bit, if_true, Bool.false_eq_true, if_false]
  ring

theorem mean_hasDerivAt (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) p) p := by
  have db (x : Bool) : HasDerivAt (fun s => bit s x) (if x then 1 else -1) p := by
    cases x
    · simpa [bit] using! (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
    · simpa [bit] using! hasDerivAt_id p
  have h := HasDerivAt.fun_sum (u := (univ : Finset (I → Bool))) (fun b _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => db (b i))).mul_const (f b))
  convert! h using 1
  simp only [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (coordinate p f i).symm)

/-- A supermodular mask deficit has a convex Bernoulli average. The diagonal
second differences vanish because writing the same coordinate twice is idempotent. -/
theorem mean_convex (f : (I → Bool) → ℝ)
    (h : ∀ i j b, i ≠ j → 0 ≤ increment (increment f i) j b) :
    ConvexOn ℝ (Set.Icc 0 1) (mean f) := by
  let d (p : ℝ) := ∑ i, mean (increment f i) p
  let dd (p : ℝ) := ∑ i, ∑ j, mean (increment (increment f i) j) p
  have d1 (p : ℝ) : HasDerivAt (mean f) (d p) p := mean_hasDerivAt f p
  have d2 (p : ℝ) : HasDerivAt d (dd p) p :=
    HasDerivAt.fun_sum (fun i _ => mean_hasDerivAt (increment f i) p)
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := d) (f'' := dd) (convex_Icc 0 1)
    (fun p _ => (d1 p).continuousAt.continuousWithinAt)
    (fun p _ => (d1 p).hasDerivWithinAt) (fun p _ => (d2 p).hasDerivWithinAt) ?_
  intro p hp
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := interior_subset hp
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun b _ =>
    mul_nonneg (Finset.prod_nonneg (fun k _ => by cases b k <;>
      simp [bit, hp'.1, sub_nonneg.mpr hp'.2])) (by
        by_cases hij : i = j
        · subst j; simp [increment, Function.update_idem]
        · exact h i j b hij))))

/-- Marginalizing a second, independent, Bernoulli mask sends the retention
probability to p+(1-p)q. There is no independence assumption on f. -/
theorem mean_union (f : (I → Bool) → ℝ) (p q : ℝ) :
    mean (fun b => mean (fun c => f (fun i => b i || c i)) q) p =
      mean f (p+(1-p)*q) := by
  classical
  let g (i : I) (x : Bool × Bool) (y : Bool) := if (x.1 || x.2) = y then
    bit p x.1 * bit q x.2 else 0
  have row (i : I) (y : Bool) : (∑ x : Bool × Bool, g i x y) = bit (p+(1-p)*q) y := by
    cases y <;> simp [g, bit, Fintype.sum_prod_type] <;> ring
  have prod (b c y : I → Bool) :
      (∏ i, g i (b i, c i) (y i)) =
        if (fun i => b i || c i) = y then (∏ i, bit p (b i)) * ∏ i, bit q (c i) else 0 := by
    simp only [g, Fintype.prod_ite_zero, Finset.prod_mul_distrib, funext_iff]
  unfold mean
  have weight (y : I → Bool) : (∏ i, bit (p+(1-p)*q) (y i)) =
      ∑ x : I → Bool × Bool, ∏ i, g i (x i) (y i) := by
    calc
      _ = ∏ i, ∑ x, g i x (y i) := Finset.prod_congr rfl (fun i _ => (row i _).symm)
      _ = _ := Fintype.prod_sum _
  simp_rw [weight, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (I → Bool))) (t := (Finset.univ : Finset (I → Bool × Bool)))]
  let E := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)
  rw [← E.symm.sum_comp (fun x => ∑ y, (∏ i, g i (x i) (y i)) * f y), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change _ = ∑ y, (∏ i, g i (b i, c i) (y i)) * f y
  simp_rw [prod, ite_mul, zero_mul]
  simp [mul_assoc]

/-- Expected increment over eligible coordinates, with the probability of
eligibility retained in the normalization. This is equation (5) of the paper. -/
theorem eligible_slope (f : (I → Bool) → ℝ) (p : ℝ) :
    mean (fun b => ∑ i, if b i then 0 else f (Function.update b i true) - f b) p =
      (1-p) * deriv (mean f) p := by
  classical
  rw [(mean_hasDerivAt f p).deriv, Finset.mul_sum]
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have hi (x) (a) : form x a i = x := by simp [form,E]
  have hu (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [form,E,h,Function.update_of_ne]
  have om (x) (a) : omitWeight p i (form x a) = omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [form,E,Finset.ne_of_mem_erase hj]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi, ← om x a]
    rfl
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (1-p) * ((∏ j, bit p (b j)) * increment f i b)),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, hu, hi]
  rw [mass true a, mass false a]
  simp [bit]
  ring

end
end Nonadditivity.MaskDerivative

end

section

/- CapacityGap.MaskIntersection -/
noncomputable section
namespace Nonadditivity.MaskIntersection
open Channels Entropy
open scoped Matrix

theorem eq_of_coefficients {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    [Fintype V] [Nonempty V] [DecidableEq V] (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (X Y : Matrix d d ℂ) (h : ∀ i, (X * W i).trace = (Y * W i).trace) : X = Y := by
  classical
  let D : ℂ := Fintype.card d
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero
  have coordinate (c : V → ℂ) (i : V) :
      ((∑ j, c j • (W j)ᴴ) * W i).trace = D * c i := by
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, horth, smul_eq_mul, mul_ite, D, mul_comm]
  have hli : LinearIndependent ℂ (fun j => (W j)ᴴ) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    have hi := coordinate c i
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hd
  have hdim : Fintype.card V = Module.finrank ℂ (Matrix d d ℂ) := by
    simpa [Module.finrank_matrix, pow_two] using! hcard
  let B := basisOfLinearIndependentOfCardEqFinrank hli hdim
  have hB : ⇑B = fun i => (W i)ᴴ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have H (Z : Matrix d d ℂ) (i : V) : (Z * W i).trace = D * B.repr Z i := by
    have e : ∑ j, B.repr Z j • (W j)ᴴ = Z := by simpa [hB] using! B.sum_repr Z
    have hh := coordinate (B.repr Z) i
    rwa [e] at hh
  apply B.repr.injective
  ext i
  exact mul_left_cancel₀ hd ((H X i).symm.trans ((h i).trans (H Y i)))

variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem compose (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (a b : Fin m → Bool) (ρ : DensityMatrix d) :
    (MaskAction.conditionalChannel a U).output ((MaskAction.conditionalChannel b U).output ρ) =
    (MaskAction.conditionalChannel (fun i => a i && b i) U).output ρ := by
  apply DensityMatrix.ext
  apply eq_of_coefficients W hcard horth
  change ∀ v, (((MaskAction.conditionalChannel a U).map ((MaskAction.conditionalChannel b U).map ρ.matrix)) * W v).trace =
    (((MaskAction.conditionalChannel (fun i => a i && b i) U).map ρ.matrix) * W v).trace
  intro v
  simp only [MaskAction.conditional_coefficient U W hconj, Bool.and_eq_true]
  have pair : (∀ i, v i ≠ 0 → a i = true ∧ b i = true) ↔
      ((∀ i, v i ≠ 0 → a i = true) ∧ ∀ i, v i ≠ 0 → b i = true) :=
    ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
     fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  simp only [pair, ite_and]

end Nonadditivity.MaskIntersection

end
end

section

/- CapacityGap.MaskConvexity -/
noncomputable section
namespace Nonadditivity.MaskConvexity
open Channels Entropy MaskDerivative
open scoped Matrix
variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

/-- The coefficient and phase assumptions refer to one family of physical
unitaries on the full input space. The density matrix is arbitrary. -/
theorem deficit_supermodular (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    let f := fun b => Real.log (Fintype.card d)-((MaskAction.conditionalChannel b U).output ρ).vonNeumann
    ∀ i j b, i ≠ j → 0 ≤ increment (increment f i) j b := by
  let E (b : Fin m → Bool) := (MaskAction.conditionalChannel b U).output
  dsimp only
  intro i j b hij
  let a (k : Fin m) := decide (k ≠ i)
  let c (k : Fin m) := decide (k ≠ j)
  let sites (x y : Bool) := Function.update (Function.update b j y) i x
  let A (y : V) := U (MaskAction.erase a y)
  let C (y : V) := U (MaskAction.erase c y)
  have commute (x y : V) (s : DensityMatrix d) :
      (s.unitaryConjugate (A x)).unitaryConjugate (C y) =
      (s.unitaryConjugate (C y)).unitaryConjugate (A x) := by
    have h : ∀ (g k : V), Collision.translate U g (Collision.translate U k s.matrix) =
        Collision.translate U k (Collision.translate U g s.matrix) := by
      intro g k
      rw [Collision.translate_add U hmul, Collision.translate_add U hmul, add_comm g k]
    apply DensityMatrix.ext
    exact h _ _
  have hi (y : Bool) : (fun k => a k && sites true y k) = sites false y := by
    funext k
    by_cases h : k = i
    · subst k; simp [a, sites]
    · simp [a, sites, h, Function.update_of_ne]
  have hj (x : Bool) : (fun k => c k && sites x true k) = sites x false := by
    funext k
    by_cases h : k = j
    · subst k; simp [c, sites, hij.symm, Function.update_of_ne]
    · by_cases h' : k = i
      · subst k; simp [c, sites, hij]
      · simp [c, sites, h, h', Function.update_of_ne]
  have er_i (y) : EntropyTwirl.twirl A (E (sites true y) ρ) = E (sites false y) ρ :=
    (MaskIntersection.compose U W hcard horth hconj a _ ρ).trans (congrArg (fun u => E u ρ) (hi y))
  have er_j (x) : EntropyTwirl.twirl C (E (sites x true) ρ) = E (sites x false) ρ :=
    (MaskIntersection.compose U W hcard horth hconj c _ ρ).trans (congrArg (fun u => E u ρ) (hj x))
  have ssa := EntropyTwirl.commutingTwirlEntropy A C commute (E (sites true true) ρ)
  simp only [er_j, er_i] at ssa
  change 0 ≤ ((Real.log _ - (E (sites true true) ρ).vonNeumann) - (Real.log _ - (E (sites false true) ρ).vonNeumann)) -
    ((Real.log _ - (E (sites true false) ρ).vonNeumann) - (Real.log _ - (E (sites false false) ρ).vonNeumann))
  linarith only [ssa]

theorem deficit_convex (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    ConvexOn ℝ (Set.Icc 0 1) (mean (fun b => Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) := by
  exact mean_convex _ (deficit_supermodular U W hcard horth hconj hmul ρ)

end Nonadditivity.MaskConvexity

end
end


