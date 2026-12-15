-- Prove2me | Definitions.hex_9d.hex_80.Def_NCEntropy18
-- name    : NCEntropy18
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:44:30.049795+00:00
-- url     : https://prove2.me/theorems/9d803aeb-e199-5d4d-b145-384816edba88
-- title:
--   Recovering conditional states from Pauli coefficients
-- statement:
--   The character moments of the selected payload determine the blocks of the reported classical and quantum state. Tracing out a subset of the residual registers gives the corresponding marginal reports. One family of weighted conditional states realizes these identities for every activation and every choice of which symbols to report.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.RotatedEntry, Noncomputability.RetainedCharacter, Noncomputability.JointMoments, Noncomputability.JointSplitMoments.

import Definitions.hex_05.hex_fb.Def_NCEntropy17
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/- Noncomputability.RotatedEntry -/
section
/-! # Character identity with the second register retained -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker

/-- The character sum computes each entry of the partial trace of the
product. The spectator indices may differ and the input matrix may be
an off-diagonal block with respect to a further reference system. -/
theorem rotated_character_entry {A P I X : Type} [Fintype A] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Fintype X]
    (E : I ≃ A) (D : A × P ≃ X) (U : unitary (Matrix I I ℂ))
    (M Y : Matrix X X ℂ) (Z : Matrix A A ℂ) (f : I → ℂ)
    (split : Y.submatrix D D = Z ⊗ₖ (1 : Matrix P P ℂ))
    (diag : U.val * Z.submatrix E E * U.valᴴ = Matrix.diagonal f) (p q : P) :
    (∑ a, (M * Y) (D (a,p)) (D (a,q))) =
      ∑ i, f i * (U.val * (Matrix.of fun a b => M (D (E a,p)) (D (E b,q))) * U.valᴴ) i i := by
  let B : Matrix A A ℂ := Matrix.of fun a b => M (D (a,p)) (D (b,q))
  have entry : (∑ a, (M * Y) (D (a,p)) (D (a,q))) = (B * Z).trace := by
    change (∑ a, (M * Y).submatrix D D (a,p) (a,q)) = _
    rw [← Matrix.submatrix_mul_equiv M Y D D D, split]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      if_true, Matrix.trace, Matrix.diag_apply]
    rfl
  have reduce : (Z * B).trace = (Z.submatrix E E * B.submatrix E E).trace := by
    rw [Matrix.submatrix_mul_equiv]
    exact (E.sum_comp fun a => (Z * B) a a).symm
  have unit : U.valᴴ * U.val = 1 := U.property.1
  have rotate (S T : Matrix I I ℂ) :
      (S * T).trace = ((U.val * S * U.valᴴ) * (U.val * T * U.valᴴ)).trace := by
    have h : (U.val * S * U.valᴴ) * (U.val * T * U.valᴴ) =
        U.val * (S * (U.valᴴ * U.val) * T) * U.valᴴ := by simp only [Matrix.mul_assoc]
    rw [h, unit, Matrix.mul_one, Matrix.trace_mul_cycle, unit, Matrix.one_mul]
  rw [entry, Matrix.trace_mul_comm, reduce, rotate, diag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rfl

end Noncomputability.Switching
end

/- Noncomputability.RetainedCharacter -/
section
/-! # Joint character of a readout with a padded spectator -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker

/-- The diagonal readout blocks retain the full padded output. Applying
the character to the classical outcome gives the erasure map on the
input times the observable. The input can be any reference block. -/
theorem retained_character {A P I X G : Type} [Fintype A] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype G]
    (E : I ≃ A) (D : A × P ≃ X) (U : unitary (Matrix I I ℂ))
    (M Y : Matrix X X ℂ) (Z B : Matrix A A ℂ) (f : I → ℂ)
    (split : Y.submatrix D D = Z ⊗ₖ (1 : Matrix P P ℂ))
    (diag : U.val * Z.submatrix E E * U.valᴴ = Matrix.diagonal f)
    (V : G → unitary (Matrix X X ℂ)) (fix : ∀ g, (V g).valᴴ * Y * (V g).val = Y)
    (N : Matrix X X ℂ → Matrix X X ℂ) (R : I → Matrix X X ℂ) :
    let H := fun T : Matrix X X ℂ =>
      (Fintype.card G : ℂ)⁻¹ • ∑ g, (V g).val * T * (V g).valᴴ
    (∀ T a c p q, N T (D (a,p)) (D (c,q)) =
      B a c * ∑ z, H T (D (z,p)) (D (z,q))) →
    (∀ i a c p q, R i (D (a,p)) (D (c,q)) = B a c *
      (U.val * (Matrix.of fun j k => H M (D (E j,p)) (D (E k,q))) * U.valᴴ) i i) →
    ∑ i, f i • R i = N (M * Y) := by
  intro H erase entries
  have fixed (g : G) : Y * (V g).valᴴ = (V g).valᴴ * Y := by
    have hv : (V g).val * (V g).valᴴ = 1 := (V g).property.2
    calc
      _ = ((V g).valᴴ * Y * (V g).val) * (V g).valᴴ := by rw [fix]
      _ = _ := by rw [Matrix.mul_assoc _ (V g).val, hv, Matrix.mul_one]
  have commute : H (M * Y) = H M * Y := by
    unfold H
    rw [Matrix.smul_mul, Finset.sum_mul]
    apply congrArg (_ • ·)
    exact sum_congr rfl fun g _ => by simp only [Matrix.mul_assoc, fixed]
  ext x y : 1
  obtain ⟨⟨a,p⟩,rfl⟩ := D.surjective x
  obtain ⟨⟨c,q⟩,rfl⟩ := D.surjective y
  rw [erase, commute, rotated_character_entry E D U (H M) Y Z f split diag,
    Matrix.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, entries, mul_left_comm]

end Noncomputability.Switching
end

/- Noncomputability.JointMoments -/
section
/-! # The profile gap and retained character moments for the same state -/

namespace Noncomputability.Switching
open Finset
open scoped Matrix Kronecker

/-- Average the input by a finite family of unitaries. After replacing
either tensor factor the entropy gap is a conditional information. The
same readout state furnishes the matrix moments for every fixed observable
on the selected factor, including off-diagonal reference blocks. -/
theorem joint_moments {A P I Q X G : Type}
    [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    [Fintype X] [DecidableEq X] [Fintype G]
    (E : I ≃ A) (D : A × P ≃ X) (U : unitary (Matrix I I ℂ))
    (B : QIT.State A) (C : QIT.State P) (Z ρ L R : QIT.State (Q × X))
    (V : G → unitary (Matrix X X ℂ)) (N : Matrix X X ℂ → Matrix X X ℂ) :
    let H := fun T : Matrix X X ℂ =>
      (Fintype.card G : ℂ)⁻¹ • ∑ g, (V g).val * T * (V g).valᴴ
    let M := fun x y : Q => Matrix.of fun a c : X => Z.matrix (x,a) (y,c)
    let g := (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm X Q)).trans
      (Equiv.prodAssoc I Q X).symm
    (∀ x y a c, ρ.matrix (x,a) (y,c) = H (M x y) a c) →
    (∀ x y a c, L.matrix (x,a) (y,c) = N (M x y) a c) →
    (∀ T a c p q, N T (D (a,p)) (D (c,q)) =
      B.matrix a c * ∑ z, H T (D (z,p)) (D (z,q))) →
    (∀ x y a c p q, R.matrix (x,D (a,p)) (y,D (c,q)) =
      (∑ z, ρ.matrix (x,D (a,z)) (y,D (c,z))) * C.matrix p q) →
    ∃ ξ : QIT.State (I × (X × Q)),
      (ξ.reindex g).condMutualInfo = L.vonNeumann + R.vonNeumann - ρ.vonNeumann -
        (ρ.marginalA.vonNeumann + B.vonNeumann + C.vonNeumann) ∧
      (ξ.reindex g).marginalBC = L ∧
      ∀ (Y : Matrix X X ℂ) (W : Matrix A A ℂ) (f : I → ℂ),
        Y.submatrix D D = W ⊗ₖ (1 : Matrix P P ℂ) →
        U.val * W.submatrix E E * U.valᴴ = Matrix.diagonal f →
        (∀ h, (V h).valᴴ * Y * (V h).val = Y) →
        ∀ x y : Q, (∑ i, f i • (Matrix.of fun a c : X => ξ.matrix (i,a,x) (i,c,y))) =
          N (M x y * Y) := by
  intro H M g avg out erase right
  have left (x y a c p q) : L.matrix (x,D (a,p)) (y,D (c,q)) =
      B.matrix a c * ∑ z, ρ.matrix (x,D (z,p)) (y,D (z,q)) := by
    rw [out, erase]
    simp only [avg]
  obtain ⟨ξ,cmi,side,entries⟩ := joint_information E D U B C ρ L R left right
  refine ⟨ξ,cmi,side,?_⟩
  intro Y W f split diag fix x y
  let T := fun i : I => Matrix.of fun a c : X => ξ.matrix (i,a,x) (i,c,y)
  refine retained_character E D U (M x y) Y W B.matrix f split diag V fix N T erase ?_
  intro i a c p q
  change ξ.matrix (i,D (a,p),x) (i,D (c,q),y) = _
  rw [entries]
  simp only [avg]
  rfl

end Noncomputability.Switching
end

/- Noncomputability.JointSplitMoments -/
section
/-! # Joint moments at the first retained register -/

namespace Noncomputability.Switching
open Mask ReferencePurity RealPauli Finset
open scoped Matrix Kronecker Classical

/-- The two partial-trace identities of the split masks suffice to construct a
single readout for every supported Pauli. Both spectator and reference indices
are retained, including the off-diagonal blocks of an entangled input. -/
theorem joint_split_moments {Ω A P I Q : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (d : Ω → ℕ) {b : ℕ} (e : Mask.Label d ≃+ Survival.Label b 1)
    (V : Dual d → unitary (QIT.CMatrix (Survival.Rows b 1)))
    (act : ∀ φ x, (V φ).valᴴ * W (e x) * (V φ).val = sign (φ x) • W (e x))
    (S T : Finset Ω) (E : I ≃ A) (D : Survival.Rows b 1 ≃ A × P)
    (U : unitary (QIT.CMatrix I)) (Z ρ L R : QIT.State (Q × Survival.Rows b 1)) :
    let N := fun (F : Finset Ω) (X : QIT.CMatrix (Survival.Rows b 1)) =>
      (Fintype.card (forget d F) : ℂ)⁻¹ •
        ∑ h : forget d F, (V h.val).val * X * (V h.val).valᴴ
    let B := QIT.State.maximallyMixed A
    let C := QIT.State.maximallyMixed P
    let g := (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm (Survival.Rows b 1) Q)).trans
      (Equiv.prodAssoc I Q (Survival.Rows b 1)).symm
    (∀ X, (N S X).submatrix D.symm D.symm =
        B.matrix ⊗ₖ QIT.partialTraceA ((N (S ∪ T) X).submatrix D.symm D.symm) ∧
      (N T X).submatrix D.symm D.symm =
        QIT.partialTraceB ((N (S ∪ T) X).submatrix D.symm D.symm) ⊗ₖ C.matrix) →
    (∀ x y, block ρ.matrix x y = N (S ∪ T) (block Z.matrix x y)) →
    (∀ x y, block L.matrix x y = N S (block Z.matrix x y)) →
    (∀ x y, block R.matrix x y = N T (block Z.matrix x y)) →
    ∃ ξ : QIT.State (I × (Survival.Rows b 1 × Q)),
      (ξ.reindex g).condMutualInfo = L.vonNeumann + R.vonNeumann - ρ.vonNeumann -
        (ρ.marginalA.vonNeumann + B.vonNeumann + C.vonNeumann) ∧
      (ξ.reindex g).marginalBC = L ∧
      ∀ (v : Mask.Label d) (Y : QIT.CMatrix A) (f : I → ℂ),
        Mask.support d v ⊆ S ∪ T →
        (W (e v)).submatrix D.symm D.symm = Y ⊗ₖ (1 : QIT.CMatrix P) →
        U.val * Y.submatrix E E * U.valᴴ = Matrix.diagonal f →
        ∀ x y : Q, (∑ i, f i • (Matrix.of fun a c : Survival.Rows b 1 =>
          ξ.matrix (i,a,x) (i,c,y))) = N S (block Z.matrix x y * W (e v)) := by
  intro N B C g split both left right
  have erase (X : QIT.CMatrix (Survival.Rows b 1)) (a c : A) (p q : P) :
      N S X (D.symm (a,p)) (D.symm (c,q)) =
        B.matrix a c * ∑ z, N (S ∪ T) X (D.symm (z,p)) (D.symm (z,q)) :=
    congrArg (fun M => M (a,p) (c,q)) (split X).1
  have opposite (x y : Q) (a c : A) (p q : P) :
      R.matrix (x,D.symm (a,p)) (y,D.symm (c,q)) =
        (∑ z, ρ.matrix (x,D.symm (a,z)) (y,D.symm (c,z))) * C.matrix p q := by
    change block R.matrix x y (D.symm (a,p)) (D.symm (c,q)) =
      (∑ z, block ρ.matrix x y (D.symm (a,z)) (D.symm (c,z))) * C.matrix p q
    rw [right, both]
    exact congrArg (fun M => M (a,p) (c,q)) (split (block Z.matrix x y)).2
  obtain ⟨ξ, info, side, moments⟩ :=
    joint_moments E D.symm U B C Z ρ L R (fun h : forget d (S ∪ T) => V h.val) (N S)
      (fun x y a c => congrFun (congrFun (both x y) a) c)
      (fun x y a c => congrFun (congrFun (left x y) a) c) erase opposite
  refine ⟨ξ, info, side, ?_⟩
  intro v Y f retained factor diag
  apply moments (W (e v)) Y f factor diag
  intro h
  rw [act, h.property v retained, sign_zero, one_smul]

end Noncomputability.Switching
end

/- Noncomputability.SplitPauli -/
section
/-! # Splitting a flattened Pauli observable along a partition of the ports -/

namespace Noncomputability.Mask
open RealPauli
open scoped Kronecker

/-- The same permutation of the computational basis factors every Pauli
observable into its restrictions to the two arrays. -/
theorem split_pauli {Ω : Type} (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
    {n k m : ℕ} (s : (Fin k ⊕ Fin m) ≃ Fin n) :
    ∃ P : Survival.Rows (b*n) 1 ≃ Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1,
      ∀ x : Label (portWidths d n), (W (flatEquiv d e n x)).submatrix P.symm P.symm =
        W (flatEquiv d e k (fun i => x (s (.inl i.1),i.2))) ⊗ₖ
        W (flatEquiv d e m (fun i => x (s (.inr i.1),i.2))) := by
  let E := (s.symm.arrowCongr (Equiv.refl (Sharing.Word b))).trans <|
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin m) (Sharing.Word b)).trans <|
    (flatRows b k).toEquiv.prodCongr (flatRows b m).toEquiv
  let P := (flatRows b n).symm.toEquiv.trans E
  have join (u : Survival.Rows b n) : P.symm (E u) = flatRows b n u := by
    change flatRows b n (E.symm (E u)) = _
    rw [Equiv.symm_apply_apply]
  have split (u : Survival.Rows b n) :
      E u = (flatRows b k (fun i => u (s (.inl i))),
        flatRows b m (fun i => u (s (.inr i)))) := rfl
  refine ⟨P, fun x => ?_⟩
  ext u v : 1
  obtain ⟨u, rfl⟩ := E.surjective u
  obtain ⟨v, rfl⟩ := E.surjective v
  rw [Matrix.submatrix_apply, join, join, split, split]
  simp only [Matrix.kroneckerMap_apply, flat_W, port_w]
  rw [← s.prod_comp, Fintype.prod_sum_type]
  have factor (h : ℕ) (f : Fin h → Fin n) :=
    (flat_W d e h (fun i => x (f i.1,i.2)) (u ∘ f) (v ∘ f)).trans
      (port_w d e h (fun i => x (f i.1,i.2)) (u ∘ f) (v ∘ f))
  exact congrArg₂ (· * ·) (factor k (fun i => s (.inl i))).symm
    (factor m (fun i => s (.inr i))).symm

end Noncomputability.Mask
end

/- Noncomputability.SplitNoise -/
section
/-! # Tracing out either side of a partition after retaining whole ports

A split into whole ports yields tensor factors. Inside the second
factor the retained set U may still be an arbitrary collection of sites.
The identities hold on every matrix block of a reference state.
-/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem noise_support {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (A : Dual d → unitary (Register b m))
    (act : ActsBySigns d e A) (S : Finset Ω) (x : Label d) :
    noiseMap A (forget d S) (W (e x)) = if support d x ⊆ S then W (e x) else 0 := by
  rw [noise_character d e A act]
  by_cases h : support d x ⊆ S
  · rw [if_pos h, if_pos fun φ hφ => hφ x h]
  · rw [if_neg h, if_neg fun h' => h ((forget_iff d S x).mpr
      (fun φ => by rw [h' φ.val φ.property, sign_zero]))]

private theorem erase_left {a : ℕ} {P : Type} (x : Survival.Label a 1) (Y : Matrix P P ℂ) :
    (QIT.State.maximallyMixed (Survival.Rows a 1)).matrix ⊗ₖ QIT.partialTraceA (W x ⊗ₖ Y) =
      if x = 0 then W x ⊗ₖ Y else 0 := by
  have tr : QIT.partialTraceA (W x ⊗ₖ Y) = (W x).trace • Y :=
    QIT.partialTraceA_kronecker _ _
  rw [tr]
  by_cases h : x = 0
  · rw [if_pos h, h, W_zero, Matrix.trace_one, QIT.State.maximallyMixed_matrix,
      Complex.ofReal_inv, Complex.ofReal_natCast, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  · rw [if_neg h, W_trace_zero x h, zero_smul, Matrix.kronecker_zero]

private theorem erase_right {a : ℕ} {P : Type} (X : Matrix P P ℂ) (y : Survival.Label a 1) :
    QIT.partialTraceB (X ⊗ₖ W y) ⊗ₖ (QIT.State.maximallyMixed (Survival.Rows a 1)).matrix =
      if y = 0 then X ⊗ₖ W y else 0 := by
  have tr : QIT.partialTraceB (X ⊗ₖ W y) = (W y).trace • X :=
    QIT.partialTraceB_kronecker _ _
  rw [tr]
  by_cases h : y = 0
  · rw [if_pos h, h, W_zero, Matrix.trace_one, QIT.State.maximallyMixed_matrix,
      Complex.ofReal_inv, Complex.ofReal_natCast, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  · rw [if_neg h, W_trace_zero y h, zero_smul, Matrix.zero_kronecker]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Label d ≃+ Survival.Label b 1) {n k m : ℕ}
    (s : (Fin k ⊕ Fin m) ≃ Fin n) (T : Finset (Fin n))
    (hl : ∀ i, s (.inl i) ∈ T) (hr : ∀ i, s (.inr i) ∉ T)
    (U : Finset (Fin n × Ω)) (disj : Disjoint U (T ×ˢ (univ : Finset Ω)))

include hl hr disj

theorem split_noise
    (A : Dual (portWidths d n) → unitary (Register (b*n) 1))
    (act : ActsBySigns (portWidths d n) (flatEquiv d e n) A)
    (D : Survival.Rows (b*n) 1 ≃ Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1)
    (split : ∀ x : Label (portWidths d n), (W (flatEquiv d e n x)).submatrix D.symm D.symm =
      W (flatEquiv d e k (fun i => x (s (.inl i.1),i.2))) ⊗ₖ
      W (flatEquiv d e m (fun i => x (s (.inr i.1),i.2))))
    (X : Register (b*n) 1) :
    let V := T ×ˢ (univ : Finset Ω)
    let N := fun S => (noiseMap A (forget (portWidths d n) S) X).submatrix D.symm D.symm
    N U = (QIT.State.maximallyMixed _).matrix ⊗ₖ QIT.partialTraceA (N (U ∪ V)) ∧
    N V = QIT.partialTraceB (N (U ∪ V)) ⊗ₖ (QIT.State.maximallyMixed _).matrix := by
  intro V
  dsimp only
  have zA : QIT.partialTraceA (0 : Matrix (Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1)
      (Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1) ℂ) = 0 := by ext; simp [QIT.partialTraceA]
  have zB : QIT.partialTraceB (0 : Matrix (Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1)
      (Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1) ℂ) = 0 := by ext; simp [QIT.partialTraceB]
  have span : X ∈ Submodule.span ℂ (Set.range (fun x => W (flatEquiv d e n x))) := by
    rw [(pauli_basis (portWidths d n) (flatEquiv d e n)).span]
    exact Submodule.mem_top
  induction span using Submodule.span_induction with
  | zero => simp [zA,zB]
  | add X Y _ _ hX hY =>
    have plus (L R : Register (b*n) 1) :
        (L+R).submatrix D.symm D.symm = L.submatrix D.symm D.symm + R.submatrix D.symm D.symm := rfl
    simp only [map_add, plus, QIT.partialTraceA_add, QIT.partialTraceB_add,
      Matrix.kronecker_add, Matrix.add_kronecker, hX.1,hX.2,hY.1,hY.2, and_self]
  | smul c X _ hX =>
    have scale (L : Register (b*n) 1) :
        (c • L).submatrix D.symm D.symm = c • L.submatrix D.symm D.symm := rfl
    simp only [map_smul, scale, QIT.partialTraceA_smul, QIT.partialTraceB_smul,
      Matrix.kronecker_smul, Matrix.smul_kronecker, hX.1,hX.2, and_self]
  | mem X h =>
    obtain ⟨x,rfl⟩ := h
    dsimp only
    let l : Label (portWidths d k) := fun i => x (s (.inl i.1),i.2)
    let r : Label (portWidths d m) := fun i => x (s (.inr i.1),i.2)
    let H := support (portWidths d n) x
    have loc (i : Fin n) (a : Ω) : (i,a) ∈ H ↔ x (i,a) ≠ 0 := by simp [H,support]
    rw [noise_support _ _ A act, noise_support _ _ A act, noise_support _ _ A act]
    by_cases both : H ⊆ U ∪ V
    · have left : H ⊆ U ↔ l = 0 := by
        constructor
        · intro sub
          funext ⟨i,a⟩
          by_contra ne
          exact disjoint_left.mp disj (sub ((loc _ _).mpr ne)) (mem_product.mpr ⟨hl i,mem_univ a⟩)
        · intro z j hj
          rcases j with ⟨j,a⟩
          obtain ⟨i,rfl⟩ := s.surjective j
          cases i with
          | inl i => exact ((loc _ _).mp hj (congrFun z (i,a))).elim
          | inr i => exact (mem_union.mp (both hj)).resolve_right fun hv => hr i (mem_product.mp hv).1
      have right : H ⊆ V ↔ r = 0 := by
        constructor
        · intro sub
          funext ⟨i,a⟩
          by_contra ne
          exact hr i (mem_product.mp (sub ((loc _ _).mpr ne))).1
        · rintro z ⟨j,a⟩ hj
          obtain ⟨i,rfl⟩ := s.surjective j
          cases i with
          | inl i => exact mem_product.mpr ⟨hl i,mem_univ _⟩
          | inr i => exact ((loc _ _).mp hj (congrFun z (i,a))).elim
      rw [if_pos both, split, erase_left, erase_right]
      have leq : flatEquiv d e k l = 0 ↔ H ⊆ U := by rw [map_eq_zero_iff _ (flatEquiv d e k).injective, left]
      have req : flatEquiv d e m r = 0 ↔ H ⊆ V := by rw [map_eq_zero_iff _ (flatEquiv d e m).injective, right]
      constructor
      · by_cases h : H ⊆ U
        · rw [if_pos h,if_pos (leq.mpr h),split]
        · rw [if_neg h,if_neg (mt leq.mp h)]; rfl
      · by_cases h : H ⊆ V
        · rw [if_pos h,if_pos (req.mpr h),split]
        · rw [if_neg h,if_neg (mt req.mp h)]; rfl
    · have noU : ¬ H ⊆ U := fun h => both (h.trans subset_union_left)
      have noV : ¬ H ⊆ V := fun h => both (h.trans subset_union_right)
      rw [if_neg both, if_neg noU, if_neg noV]
      simp [zA,zB]

end Noncomputability.Mask
end

/- Noncomputability.PayloadPartition -/
section
/-! # Locality and support of a payload shift extended by zero -/

namespace Noncomputability.Control
open Graph RealPauli Survival Finset
open scoped Kronecker
set_option maxRecDepth 4096

/-- The physical shift on the selected ports acts trivially on their complement.
Its mask label is supported on the very same set of ports. -/
theorem payload_partition {b n k m : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (D : PortWord b n ≃ PortWord b k × PortWord b m)
    (split : ∀ x : Mask.Label (Mask.portWidths (widths b) n),
      (W (Mask.flatEquiv (widths b) (physical L w) n x)).submatrix D.symm D.symm =
        W (Mask.flatEquiv (widths b) (physical L w) k (fun i => x (s (.inl i.1),i.2))) ⊗ₖ
        W (Mask.flatEquiv (widths b) (physical L w) m (fun i => x (s (.inr i.1),i.2))))
    (v : Rows b k) :
    (Noncomputability.RealPauli.W (payloadMap L w n (extendRows s v,0))).submatrix D.symm D.symm =
      Noncomputability.RealPauli.W (payloadMap L w k (v,0)) ⊗ₖ (1 : Matrix (PortWord b m) (PortWord b m) ℂ) ∧
    Mask.support (Mask.portWidths (widths b) n) (payloadArray b n (extendRows s v,0)) ⊆
      (univ.image (fun i => s (.inl i))) ×ˢ univ := by
  let x := payloadArray b n (extendRows s v,0)
  have left : (fun i : Fin k × Site => x (s (.inl i.1),i.2)) = payloadArray b k (v,0) := by
    funext ⟨i,t⟩
    rcases t with ((j|a)|z) <;> simp [x, payloadArray, extendRows] <;> rfl
  have right : (fun i : Fin m × Site => x (s (.inr i.1),i.2)) =
      (0 : Mask.Label (Mask.portWidths (widths b) m)) := by
    funext ⟨i,t⟩
    rcases t with ((j|a)|z) <;> simp [x, payloadArray, extendRows] <;> rfl
  constructor
  · change (W (Mask.flatEquiv (widths b) (physical L w) n x)).submatrix D.symm D.symm = _
    rw [split, left, right, map_zero, W_zero]
    rfl
  · rintro ⟨j,t⟩ hj
    have nz : x (j,t) ≠ 0 := (mem_filter.mp hj).2
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    obtain ⟨i,rfl⟩ := s.surjective j
    cases i with
    | inl i => exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    | inr i => exact (nz (congrFun right (i,t))).elim

end Noncomputability.Control
end

/- Noncomputability.PayloadSectors -/
section
/-! # Joint eigenspaces of the physical payload shifts

After separating the payload coordinates, undo the action of a shift
on the other coordinates and take the binary Fourier transform. The
first output coordinate then records all payload eigenvalue bits.
-/

namespace Noncomputability.Control
open RealPauli Survival Graph Finset
open scoped Matrix Kronecker
noncomputable section

variable {b k : ℕ} {J : Type} [Fintype J] [DecidableEq J]

private def sectorMatrix (B : Rows b k → Matrix J J ℂ) :
    Matrix (Rows b k × J) (Rows b k × J) ℂ :=
  fun y z => gateArray b (fun _ => false) y.1 z.1 * B z.1 y.2 z.2

private theorem sectorMatrix_unitary (B : Rows b k → Matrix J J ℂ)
    (unit : ∀ z, (B z)ᴴ * B z = 1) :
    (sectorMatrix B)ᴴ * sectorMatrix B = 1 := by
  let H := gateArray b (fun _ : Fin k => false)
  ext ⟨x,i⟩ ⟨z,j⟩ : 1
  have inner (y : Rows b k) :
      (∑ l, star (sectorMatrix B (y,l) (x,i)) * sectorMatrix B (y,l) (z,j)) =
      (star (H y x) * H y z) * ((B x)ᴴ * B z) i j := by
    rw [Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [sectorMatrix, H, Matrix.conjTranspose_apply, star_mul]
    ac_rfl
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, inner, ← sum_mul, H, array_columns]
  by_cases h : x = z
  · subst z
    simp [unit, Matrix.one_apply]
  · simp [h]

private theorem sectorMatrix_action (B : Rows b k → Matrix J J ℂ)
    (mul : ∀ u v, B (u+v) = B u * B v) (v : Rows b k) :
    sectorMatrix B * (W (v,0) ⊗ₖ B v) =
      (Matrix.diagonal (fun y => sign (parity (v,y))) ⊗ₖ (1 : Matrix J J ℂ)) *
        sectorMatrix B := by
  let H := gateArray b (fun _ : Fin k => false)
  ext ⟨y,i⟩ ⟨z,j⟩ : 1
  have twice : v + v = 0 := funext fun a => Sharing.word_add_self (v a)
  have cancel : B (z+v) * B v = B z := by rw [← mul, add_assoc, twice, add_zero]
  have phase : H y (z+v) = sign (parity (v,y)) * H y z := by
    simpa [H, parity, dot, show (fun _ : Fin k => (0 : Sharing.Word b)) = (0 : Rows b k)
      from rfl] using
      array_intertwine (fun _ : Fin k => false) v 0 y z
  calc
    _ = H y (z+v) * (B (z+v) * B v) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem (z+v) (mem_univ _)]
      · rw [Matrix.mul_apply, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        simp [sectorMatrix, H, W_apply, parity, dot, mul_assoc]
      · intro t _ ht
        simp [W_apply, ht]
    _ = sign (parity (v,y)) * sectorMatrix B (y,i) (z,j) := by
      rw [phase, cancel, mul_assoc]
      rfl
    _ = _ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp [Matrix.diagonal_apply, Matrix.one_apply, ite_mul, mul_ite]

/-- The same basis identifies the joint sectors for all payload shifts.
Each eigenvalue pattern has the same nonempty spectator space. -/
theorem payload_sectors {b : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (P : Rows b k × J ≃ Rows (Graph.total b*k) 1)
      (U : unitary (Matrix (Rows b k × J) (Rows b k × J) ℂ)),
      ∀ v : Rows b k,
        U.val * (Noncomputability.RealPauli.W (payloadMap L w k (v,0))).submatrix P P * U.valᴴ =
          Matrix.diagonal (fun y : Rows b k => sign (parity (v,y))) ⊗ₖ (1 : Matrix J J ℂ) := by
  obtain ⟨J, fJ, dJ, P, B, split⟩ := payload_product L w k
  obtain ⟨unit, mul⟩ := product_action P (payloadMap L w k) (payload_cross L w k) B split
  let C (v : Rows b k) := B (v,0)
  have law (u v : Rows b k) : C (u+v) = C u * C v := by
    simpa [C] using mul (u,0) (v,0)
  have h := sectorMatrix_unitary C (fun v => unit (v,0))
  let U : unitary (Matrix (Rows b k × J) (Rows b k × J) ℂ) :=
    ⟨sectorMatrix C, h, mul_eq_one_comm.mp h⟩
  refine ⟨J, fJ, dJ, ⟨(P.symm 0).2⟩, P, U, fun v => ?_⟩
  rw [split]
  change sectorMatrix C * (W (v,0) ⊗ₖ C v) * (sectorMatrix C)ᴴ = _
  rw [sectorMatrix_action C law, Matrix.mul_assoc, mul_eq_one_comm.mp h, Matrix.mul_one]

end
end Noncomputability.Control
end

/- Noncomputability.SelectedJointInput -/
section
/-! # Retained-register moments for a selected payload -/

namespace Noncomputability.Control
open Graph ReferencePurity RealPauli Finset
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Select the payload once. The same state realizes the profile gap,
the entire retained output, and the operator-valued Fourier moments. -/
theorem selected_joint_input {b n k m : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b))
    (s : (Fin k ⊕ Fin m) ≃ Fin n) (T : Finset (Fin n))
    (hl : ∀ i, s (.inl i) ∈ T) (hr : ∀ i, s (.inr i) ∉ T)
    (U : Finset (Fin n × Site)) (disj : Disjoint U (T ×ˢ (univ : Finset Site)))
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical L w) n) A)
    {Q : Type} [Fintype Q] [DecidableEq Q] (Z : QIT.State (Q × PortWord b n)) :
    let V := T ×ˢ (univ : Finset Site)
    let H := fun S => Mask.forget (Mask.portWidths (widths b) n) S
    let N := fun S => twirlState A (H S) Z
    let g := fun I : Type => (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm (PortWord b n) Q)).trans
      (Equiv.prodAssoc _ _ _).symm
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (ξ : QIT.State ((Survival.Rows b k × J) × PortWord b n × Q)),
      (ξ.reindex (g _)).condMutualInfo = (N U).vonNeumann + (N V).vonNeumann -
        (N (U ∪ V)).vonNeumann - (N ∅).vonNeumann ∧
      (ξ.reindex (g _)).marginalBC = N U ∧
      ∀ (v : Survival.Rows b k) (x y : Q),
        (∑ i, sign (Survival.parity (v,i.1)) •
          (Matrix.of fun a c : PortWord b n => ξ.matrix (i,a,x) (i,c,y))) =
        noiseMap A (H U) (block Z.matrix x y * Noncomputability.RealPauli.W (payloadMap L w n (extendRows s v,0))) := by
  intro V H N g
  let d := Mask.portWidths (widths b) n
  let e := Mask.flatEquiv (widths b) (physical L w) n
  obtain ⟨D,basis⟩ := Mask.split_pauli (widths b) (physical L w) s
  obtain ⟨J,fJ,dJ,nJ,P,F,sectors⟩ := payload_sectors L w k
  have split := Mask.split_noise (widths b) (physical L w) s T hl hr U disj A act D basis
  obtain ⟨ξ,info,side,moments⟩ := Switching.joint_split_moments d e A act U V P D F Z
    (N (U ∪ V)) (N U) (N V) split (twirl_block A (H (U ∪ V)) Z)
      (twirl_block A (H U) Z) (twirl_block A (H V) Z)
  refine ⟨J,fJ,dJ,nJ,ξ,info.trans ?_,side,?_⟩
  · have keep : (N (U ∪ V)).marginalA = Z.marginalA :=
      Mask.retain_marginal d e (U ∪ V) A act Z
    have base : N ∅ = Z.marginalA.prod (QIT.State.maximallyMixed (PortWord b n)) :=
      Mask.empty_twirl d e A act Z
    rw [keep, base, QIT.State.vonNeumann_prod]
    simp only [QIT.State.vonNeumann_maximallyMixed]
    rw [Fintype.card_congr D, Fintype.card_prod, Nat.cast_mul,
      QIT.log2_mul (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero),
      add_assoc]
  intro v
  obtain ⟨factor,supported⟩ := payload_partition L w s D basis v
  have sub : Mask.support d (payloadArray b n (extendRows s v,0)) ⊆ U ∪ V := by
    refine supported.trans fun z hz => mem_union_right _ ?_
    obtain ⟨h,h'⟩ := mem_product.mp hz
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact mem_product.mpr ⟨hi ▸ hl i,h'⟩
  refine moments (payloadArray b n (extendRows s v,0)) (Noncomputability.RealPauli.W (payloadMap L w k (v,0)))
    (fun i => sign (Survival.parity (v,i.1))) sub factor ?_
  rw [sectors, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [mul_one]

end Noncomputability.Control
end

/- Noncomputability.JointSideChannel -/
section
/-! # Relabelling a report while retaining both output registers -/

namespace Noncomputability.Switching
open Survival

/-- The recorded pair and the encoded word may have different alphabets.
A lift of one report induces a lift of every report with the same fibres. -/
theorem relabel_report {b n k m : ℕ} {J Y Z : Type}
    (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (f : Rows b k × J → Y) (g : Rows b n → Y) (h : Rows b n → Z)
    (lift : ∀ i w, i.1 = (fun j => w (s (.inl j))) → f i = g w)
    (fibres : ∀ x y, g x = g y ↔ h x = h y) :
    ∃ r : Rows b k × J → Z, (∀ i j, r i = r j ↔ f i = f j) ∧
      ∀ i w, i.1 = (fun j => w (s (.inl j))) → r i = h w := by
  let fill (i : Rows b k × J) := Control.extendRows s i.1
  have read (i) : f i = g (fill i) := by
    apply lift
    funext j
    simp [fill, Control.extendRows]
  refine ⟨fun i => h (fill i), ?_, ?_⟩
  · intro i j
    rw [read i, read j, fibres]
  · intro i w hw
    exact (fibres _ _).mp ((read i).symm.trans (lift i w hw))

/-- After a local report, the whole retained state agrees with the
prescribed marginal, up to the indicated permutation of registers. -/
theorem reported_side {I X Q K : Type}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]
    (ξ : QIT.State (I × X × Q)) (Φ : QIT.Channel I K) (η : QIT.State (Q × X)) :
    let g := (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm X Q)).trans
      (Equiv.prodAssoc I Q X).symm
    let σ := (Φ.prod (QIT.Channel.idChannel (X × Q))).applyState ξ
    (ξ.reindex g).marginalBC = η →
      σ.marginalB.reindex (Equiv.prodComm X Q) = η ∧ σ.marginalB.vonNeumann = η.vonNeumann := by
  intro g σ side
  have same : σ.marginalB.reindex (Equiv.prodComm X Q) = η := by
    unfold σ
    rw [QIT.State.marginalB_applyState_prod_id]
    exact side
  refine ⟨same, ?_⟩
  rw [← same, QIT.State.vonNeumann_reindex]

end Noncomputability.Switching
end

/- Noncomputability.TracedJointMoment -/
section
/-! # Recovering the reference coefficient from a retained joint moment -/

namespace Noncomputability.Switching
open ReferencePurity Finset
open scoped Matrix

/-- Trace the retained output after taking a character moment. The
displacement average leaves the entire reference coefficient unchanged. -/
theorem traced_joint_moment {I X Q G : Type}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Q] [DecidableEq Q] [Fintype G] [Nonempty G]
    (V : G → unitary (QIT.CMatrix X)) (Z : QIT.State (Q × X))
    (ξ : QIT.State (I × X × Q)) (Y : QIT.CMatrix X) (f : I → ℂ)
    (moment : ∀ x y : Q,
      (∑ i, f i • (Matrix.of fun a c : X => ξ.matrix (i,a,x) (i,c,y))) =
      (Fintype.card G : ℂ)⁻¹ •
        ∑ h, (V h).val * (block Z.matrix x y * Y) * (V h).valᴴ) :
    let g := (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm X Q)).trans
      (Equiv.prodAssoc I Q X).symm
    (∑ i, f i • block (ξ.reindex g).marginalA.matrix i i) = coeff Z.matrix Y := by
  intro g
  have trace (B : QIT.CMatrix X) :
      ((Fintype.card G : ℂ)⁻¹ • ∑ h, (V h).val * B * (V h).valᴴ).trace = B.trace := by
    have term (h : G) : ((V h).val * B * (V h).valᴴ).trace = B.trace := by
      have unit : (V h).valᴴ * (V h).val = 1 := (V h).property.1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unit, Matrix.one_mul]
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp only [term, sum_const, card_univ, nsmul_eq_mul, smul_eq_mul]
    exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _
  ext x y : 1
  have h := congrArg Matrix.trace (moment x y)
  rw [trace, Matrix.trace_sum] at h
  simp only [Matrix.trace_smul] at h
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply]
  exact h

end Noncomputability.Switching
end

/- Noncomputability.FiberEntropy -/
section
/-! # Relabeling the attainable outcomes of a classical-quantum state -/

noncomputable section
namespace Noncomputability.Switching
open ReferencePurity Finset
open scoped Classical ComplexOrder

variable {I B X Y : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The entropy contribution depends on the unnormalized block alone. -/
private def contribution (M : Matrix B B ℂ) : ℝ :=
  if h : M.PosSemidef ∧ M.trace.re ≠ 0 then
    -QIT.xlog2 M.trace.re + M.trace.re * (QIT.State.normalizePSD M h.1 h.2).vonNeumann
  else 0

private theorem contribution_sum [Nonempty B] (σ : QIT.State (X × B))
    (diag : ∀ x y, x ≠ y → block σ.matrix x y = 0) :
    σ.vonNeumann = ∑ x, contribution (block σ.matrix x x) := by
  obtain ⟨E, rfl⟩ := ensemble_of_diagonal σ diag
  rw [QIT.cqState_vonNeumann, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  let M := block E.cqState.matrix x x
  have pos : M.PosSemidef := E.cqState.pos.submatrix (fun b => (x,b))
  have scale : M = ((E.probs x : ℝ) : ℂ) • (E.states x).matrix :=
    QIT.Classical.cqState_block_self E x
  have trace : M.trace.re = (E.probs x : ℝ) := by
    rw [scale, Matrix.trace_smul, (E.states x).trace_eq_one, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  change _ = contribution M
  by_cases hz : M.trace.re = 0
  · simp [contribution, hz, ← trace, QIT.xlog2]
  · rw [contribution, dif_pos ⟨pos,hz⟩]
    have same : QIT.State.normalizePSD M pos hz = E.states x := by
      apply QIT.State.ext
      change M.trace.re⁻¹ • M = _
      rw [← trace] at scale
      conv_lhs => arg 2; rw [scale]
      ext u v : 1
      rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hz)]
    rw [same, trace]

private theorem reported_entropy [Nonempty B] (ρ : QIT.State (I × B)) (f : I → X)
    (σ : QIT.State (X × B)) (hs : ∀ x y, block σ.matrix x y =
      if x = y then ∑ i, if f i = x then block ρ.matrix i i else 0 else 0) :
    σ.vonNeumann = ∑ x ∈ univ.image f, contribution
      (∑ i, if f i = x then block ρ.matrix i i else 0) := by
  rw [contribution_sum σ (fun x y h => by rw [hs, if_neg h])]
  simp only [hs, if_true]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  have ne (i : I) : f i ≠ x := fun h => hx (mem_image.mpr ⟨i,mem_univ i,h⟩)
  simp [ne, contribution]

/-- The two reports can use different alphabets, including labels that
never occur. Only the partition of the source symbols matters. -/
theorem fiber_entropy [Nonempty B] (ρ : QIT.State (I × B)) (f : I → X) (g : I → Y)
    (fibers : ∀ i j, f i = f j ↔ g i = g j)
    (σ : QIT.State (X × B)) (τ : QIT.State (Y × B))
    (hs : ∀ x y, block σ.matrix x y =
      if x = y then ∑ i, if f i = x then block ρ.matrix i i else 0 else 0)
    (ht : ∀ x y, block τ.matrix x y =
      if x = y then ∑ i, if g i = x then block ρ.matrix i i else 0 else 0) :
    σ.vonNeumann = τ.vonNeumann := by
  rw [reported_entropy ρ f σ hs, reported_entropy ρ g τ ht]
  have src : ∀ x ∈ univ.image f, ∃ i, f i = x := fun x hx => by
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact ⟨i,hi⟩
  choose a ha using src
  refine sum_bij (fun x hx => g (a x hx)) (fun x hx => mem_image_of_mem g (mem_univ _))
    ?_ ?_ ?_
  · intro x hx y hy eq
    exact (ha x hx).symm.trans (((fibers _ _).mpr eq).trans (ha y hy))
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact ⟨f i, mem_image_of_mem f (mem_univ i), (fibers _ i).mp (ha _ _)⟩
  · intro x hx
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [← fibers, ha]

end Noncomputability.Switching
end
end

/- Noncomputability.SideChannel -/
section
/-! # A single state for all subtuple readouts with a quantum reference -/

namespace Noncomputability.Switching
open ReferencePurity Cyclic Finset

private theorem singleton_label {B X : Type} [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Unique X] (σ : QIT.State (X × B)) :
    σ.vonNeumann = σ.marginalB.vonNeumann := by
  have h : σ.marginalB = σ.reindex (Equiv.uniqueProd B X) := by
    apply QIT.State.ext
    ext u v : 1
    rw [QIT.State.marginalB_matrix, QIT.partialTraceA, Fintype.sum_unique]
    rfl
  rw [h, QIT.State.vonNeumann_reindex]

/-- The same joint state of all readouts and the reference works for every
subset and every faithful encoding of the observed subtuple. -/
theorem side_channel {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {n : ℕ} (r : I → Fin n → D) {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ρ : QIT.State (I × B)) :
    ∃ side : QIT.State ((Fin n → D) × B), ∀ (S : Finset (Fin n)) (M : Type)
      [Fintype M] [DecidableEq M] (f : I → M),
      (∀ i j, f i = f j ↔ ∀ l ∈ S, r i l = r j l) →
      ∃ Φ : QIT.Channel I M,
        let σ := (Φ.prod (QIT.Channel.idChannel B)).applyState ρ
        (∀ x y, block σ.matrix x y =
          if x = y then ∑ i, if f i = x then block ρ.matrix i i else 0 else 0) ∧
        σ.conditionalEntropy =
          (readoutState side S).vonNeumann - (readoutState side ∅).vonNeumann := by
  obtain ⟨T, hT⟩ := readout_measurement r
  let side := (T.prod (QIT.Channel.idChannel B)).applyState ρ
  have empty : (readoutState side ∅).vonNeumann = ρ.marginalB.vonNeumann := by
    obtain ⟨U,hU⟩ := hT ∅
    letI : IsEmpty ↥(∅ : Finset (Fin n)) := ⟨fun i => notMem_empty _ i.property⟩
    rw [(hU B ρ).1, singleton_label, QIT.State.marginalB_applyState_prod_id]
  refine ⟨side, ?_⟩
  intro S M _ _ f hf
  obtain ⟨Φ,hΦ⟩ := local_measurement f
  obtain ⟨Ψ,hΨ⟩ := hT S
  refine ⟨Φ, hΦ B ρ, ?_⟩
  rw [QIT.State.conditionalEntropy_eq, empty, QIT.State.marginalB_applyState_prod_id, (hΨ B ρ).1]
  have fibers (i j : I) : f i = f j ↔ (cut D S (r i)).1 = (cut D S (r j)).1 := by
    rw [hf]
    exact ⟨fun h => funext fun l => h l l.property,
      fun h l hl => congrFun h ⟨l,hl⟩⟩
  rw [fiber_entropy ρ f (fun i => (cut D S (r i)).1) fibers _ _ (hΦ B ρ) (hΨ B ρ).2]

end Noncomputability.Switching
end

/- Noncomputability.AssignmentReadout -/
section
/-! # One side state for all activations and report alphabets -/

namespace Noncomputability.Sampling
open Control Switching Graph RealPauli ReferencePurity Finset Sharing
open scoped Matrix Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 4200000

/-- The assignment and the input fix a single side state. Both the
encoded readout and the channel message may be requested afterwards. -/
theorem assignment_readout {b n : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (t : Assignment b n)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical L w) n) A)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (Z : QIT.State (Q × PortWord b n)) :
    ∃ side, AssignmentReadout L w t A Z side := by
  let T := assigned true t ∪ assigned false t
  let U := t.1 ∪ (t.2.1 ×ˢ (univ : Finset Site))
  let H := Mask.forget (Mask.portWidths (widths b) n) U
  obtain ⟨s,hs,hr⟩ := Mask.port_partition T
  have hl (i) : s (.inl i) ∈ T := (hs i).symm ▸ (T.equivFin.symm i).property
  obtain ⟨J,fJ,dJ,nJ,ξ,cmi,retained,mom⟩ :=
    selected_joint_input L w s T hl hr U (Layout.provisional_disjoint t) A act Z
  obtain ⟨a,lift⟩ := Layout.report_lift t s hl hr J
  obtain ⟨side,meas⟩ := side_channel a ξ
  refine ⟨side,s,J,fJ,dJ,nJ,ξ,hl,hr,cmi,retained,mom,?_,?_⟩
  · intro v
    exact traced_joint_moment (fun g : H => A g.val) Z ξ _ _ (mom v)
  intro S K fK dK h fibres
  -- Use representatives only to compare the two alphabets.
  choose rep right using fun i y => report_surjective t i y
  let code (x : Survival.Rows b n) (i : Fin n) :=
    if i ∈ S then rep i (reportMap t i (x i)) else 0
  have inj (i) : Function.Injective (rep i) := Function.LeftInverse.injective (right i)
  have encoded : ReportFibres t S code := by
    intro x y
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ S
    · simp only [code, if_pos hi, (inj i).eq_iff, report_fibers, hi, forall_const]
    · simp [code, hi]
  obtain ⟨r,enc,compat⟩ := lift S code encoded
  obtain ⟨f,eq,agree⟩ := relabel_report s r code h compat
    (fun x y => (encoded x y).trans (fibres x y).symm)
  obtain ⟨Φ,action,cond⟩ := meas S K f (fun i j => (eq i j).trans (enc i j))
  exact ⟨f,Φ,agree,action,cond,(reported_side ξ Φ _ retained).2⟩

end Noncomputability.Sampling
end

/- Noncomputability.CommonPauli -/
section
/-! # The Pauli operators common to the three switches on a port array -/

namespace Noncomputability.Graph
open RealPauli Sharing
open scoped Matrix

variable {b : ℕ}

/-- The labels fixed by the combined displacement group are precisely
arrays of payload shifts with zero phase. -/
theorem common_payload_iff (R : Fin 3 → Mask.Flag (widths b))
    (hR : ∀ t i, Mask.retained (R t i) = switch b t i)
    (k : ℕ) (x : Mask.Label (Mask.portWidths (widths b) k)) :
    (∀ φ ∈ Mask.bundle (widths b) (fun _ : Fin k => Mask.erase (widths b) (R 0) ⊔
      Mask.erase (widths b) (R 1) ⊔ Mask.erase (widths b) (R 2)), φ x = 0) ↔
    ∃ v : Survival.Rows b k, x = Control.payloadArray b k (v,0) := by
  let d := widths b
  let K := Mask.erase d (R 0) ⊔ Mask.erase d (R 1) ⊔ Mask.erase d (R 2)
  constructor
  · intro hx
    have kept (t : Fin 3) (j : Fin k) (i : Site) : x (j,i) ∈ switch b t i := by
      have part : Mask.erase d (R t) ≤ K := by
        intro φ hφ
        exact (Mask.triple_erase d R φ).mpr fun z hz =>
          hφ z (by simpa only [Mask.keep, decide_eq_true_eq, ← Mask.mem_retained] using hz t)
      let g := fun _ : Fin k => R t
      have inc : Mask.erase (Mask.portWidths d k) (Mask.flagEquiv d k g) ≤
          Mask.bundle d (fun _ : Fin k => K) := by
        rw [← Mask.bundle_erase]
        exact Mask.bundle_mono d (fun _ => part)
      have all := (Mask.keep_iff (Mask.portWidths d k) (Mask.flagEquiv d k g) x).mpr
        (fun φ => by rw [hx φ.val (inc φ.property), sign_zero])
      have here := (Mask.port_keep d k g x).mp all j
      unfold Mask.keep at here
      rw [decide_eq_true_eq] at here
      rw [← hR]
      exact here i
    refine ⟨fun j => (x (j,.inr ())).1, ?_⟩
    funext ⟨j,i⟩
    rcases i with i | ⟨⟩
    · have hz := switch_joint i (fun t => kept t j (.inl i))
      rcases i with i | i <;> exact hz
    · exact Prod.ext rfl ((switch_payload 0 _).mp (kept 0 j (.inr ())))
  · rintro ⟨v,rfl⟩ _ ⟨f,hf,rfl⟩
    change (∑ j, f j (fun i => Control.payloadArray b k (v,0) (j,i))) = 0
    refine Finset.sum_eq_zero fun j _ => (triple_noise R hR (f j)).mp (hf j) _ ?_ rfl
    rintro (i | i) <;> rfl

variable (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b))
    (R : Fin 3 → Mask.Flag (widths b)) (hR : ∀ t i, Mask.retained (R t i) = switch b t i)
    (k : ℕ)

include hR

/-- Even the ordered multiplication sign vanishes for two common labels. -/
theorem common_cross (x y : Mask.Label (Mask.portWidths (widths b) k))
    (hx : ∀ φ ∈ Mask.bundle (widths b) (fun _ : Fin k => Mask.erase (widths b) (R 0) ⊔
      Mask.erase (widths b) (R 1) ⊔ Mask.erase (widths b) (R 2)), φ x = 0)
    (hy : ∀ φ ∈ Mask.bundle (widths b) (fun _ : Fin k => Mask.erase (widths b) (R 0) ⊔
      Mask.erase (widths b) (R 1) ⊔ Mask.erase (widths b) (R 2)), φ y = 0) :
    let e := Mask.flatEquiv (widths b) (physical L w) k
    cross (e x) (e y) = 0 := by
  obtain ⟨u,rfl⟩ := (common_payload_iff R hR k x).mp hx
  obtain ⟨v,rfl⟩ := (common_payload_iff R hR k y).mp hy
  exact (Control.payload_cross L w k (u,0) (v,0)).trans (by simp [cross, Survival.dot])

theorem common_commutes (x y : Mask.Label (Mask.portWidths (widths b) k))
    (hx : ∀ φ ∈ Mask.bundle (widths b) (fun _ : Fin k => Mask.erase (widths b) (R 0) ⊔
      Mask.erase (widths b) (R 1) ⊔ Mask.erase (widths b) (R 2)), φ x = 0)
    (hy : ∀ φ ∈ Mask.bundle (widths b) (fun _ : Fin k => Mask.erase (widths b) (R 0) ⊔
      Mask.erase (widths b) (R 1) ⊔ Mask.erase (widths b) (R 2)), φ y = 0) :
    let e := Mask.flatEquiv (widths b) (physical L w) k
    W (e x) * W (e y) = W (e y) * W (e x) := by
  intro e
  rw [W_mul, W_mul, common_cross L w R hR k x y hx hy, common_cross L w R hR k y x hy hx,
    add_comm]

theorem common_adjoint (x : Mask.Label (Mask.portWidths (widths b) k))
    (hx : ∀ φ ∈ Mask.bundle (widths b) (fun _ : Fin k => Mask.erase (widths b) (R 0) ⊔
      Mask.erase (widths b) (R 1) ⊔ Mask.erase (widths b) (R 2)), φ x = 0) :
    let e := Mask.flatEquiv (widths b) (physical L w) k
    (W (e x))ᴴ = W (e x) := by
  intro e
  rw [W_adjoint, common_cross L w R hR k x x hx hx, sign_zero, one_smul]

end Noncomputability.Graph
end

/- Noncomputability.BundleSurvivors -/
section
/-! # Which labels survive independent noise on a partition of the ports -/
namespace Noncomputability.Mask
open Finset
open scoped Classical

variable {Ω : Type} (d : Ω → ℕ) {n k m : ℕ}

theorem bundle_survives (G : Fin n → AddSubgroup (Dual d)) (x : Label (portWidths d n)) :
    (∀ φ ∈ bundle d G, φ x = 0) ↔ ∀ j, ∀ a ∈ G j, a (fun i => x (j,i)) = 0 := by
  constructor
  · intro h j a ha
    let f (t : Fin n) := if t = j then a else 0
    have mem (t) : f t ∈ G t := by
      by_cases ht : t = j
      · subst t
        simpa [f] using ha
      · simp [f, ht]
    have eq := h (portSum d n f) ⟨f,mem,rfl⟩
    change (∑ t, f t (fun i => x (t,i))) = 0 at eq
    rw [sum_eq_single j] at eq
    · simpa [f] using eq
    · intro t _ ht
      simp [f,ht]
      rfl
    · simp
  · rintro h _ ⟨f,hf,rfl⟩
    exact sum_eq_zero (s := univ) fun j _ => h j (f j) (hf j)

/-- A label survives the joint noise exactly when its two restrictions
survive the noises on their respective sets of ports. -/
theorem partition_survives (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (G : Fin n → AddSubgroup (Dual d)) (x : Label (portWidths d n)) :
    (∀ φ ∈ bundle d G, φ x = 0) ↔
    (∀ φ ∈ bundle d (fun i => G (s (.inl i))), φ (fun a => x (s (.inl a.1),a.2)) = 0) ∧
    (∀ φ ∈ bundle d (fun i => G (s (.inr i))), φ (fun a => x (s (.inr a.1),a.2)) = 0) := by
  erw [bundle_survives, bundle_survives d (fun i => G (s (.inl i)))
    (fun a => x (s (.inl a.1),a.2)), bundle_survives d (fun i => G (s (.inr i)))
    (fun a => x (s (.inr a.1),a.2))]
  constructor
  · exact fun h => ⟨fun i => h (s (.inl i)), fun i => h (s (.inr i))⟩
  · rintro ⟨l,r⟩ j
    obtain ⟨i,rfl⟩ := s.surjective j
    cases i with
    | inl i => exact l i
    | inr i => exact r i

end Noncomputability.Mask
end

/- Noncomputability.SparsePayload -/
section
/-! # Payload shifts on a selected set of ports -/

namespace Noncomputability
namespace Control
open Survival

theorem extend_parity {b n k m : ℕ} (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (v : Rows b k) (y : Rows b n) :
    parity (extendRows s v,y) = parity (v,fun i => y (s (.inl i))) := by
  unfold parity
  rw [← s.sum_comp, Fintype.sum_sum_type]
  simp [extendRows, dot]

end Control

namespace Graph
open Control

private theorem top_survives {Ω : Type} (d : Ω → ℕ) {m : ℕ}
    (x : Mask.Label (Mask.portWidths d m)) :
    (∀ φ ∈ Mask.bundle d (fun _ : Fin m => ⊤), φ x = 0) ↔ x = 0 := by
  change (∀ φ ∈ Mask.bundle d (⊤ : Fin m → AddSubgroup (Mask.Dual d)), φ x = 0) ↔ _
  rw [Mask.bundle_top]
  constructor
  · intro h
    by_contra hx
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hx
    exact one_ne_zero (hf.symm.trans (h f.toAddMonoidHom (by simp)))
  · rintro rfl φ _
    exact map_zero φ

/-- The three switch groups act on the selected ports. Full noise on
the remaining ports forces their part of a surviving label to vanish. -/
theorem sparse_payload_iff {b n k m : ℕ} (R : Fin 3 → Mask.Flag (widths b))
    (hR : ∀ t i, Mask.retained (R t i) = switch b t i) (S : Finset (Fin n))
    (s : (Fin k ⊕ Fin m) ≃ Fin n) (hl : ∀ i, s (.inl i) ∈ S) (hr : ∀ i, s (.inr i) ∉ S)
    (x : Mask.Label (Mask.portWidths (widths b) n)) :
    (∀ φ ∈ Mask.bundle (widths b) (fun j : Fin n => if j ∈ S then
      Mask.erase (widths b) (R 0) ⊔ Mask.erase (widths b) (R 1) ⊔ Mask.erase (widths b) (R 2)
      else ⊤), φ x = 0) ↔
    ∃ v : Survival.Rows b k, x = payloadArray b n (extendRows s v,0) := by
  rw [Mask.partition_survives _ s]
  simp only [hl, hr, if_true, if_false]
  erw [common_payload_iff R hR k (fun a => x (s (.inl a.1),a.2)),
    top_survives (widths b) (m := m) (fun a => x (s (.inr a.1),a.2))]
  have left (v : Survival.Rows b k) (i : Fin k) (t : Site) :
      payloadArray b n (extendRows s v,0) (s (.inl i),t) = payloadArray b k (v,0) (i,t) := by
    rcases t with ((j|a)|z) <;> simp [payloadArray, extendRows] <;> rfl
  have right (v : Survival.Rows b k) (i : Fin m) (t : Site) :
      payloadArray b n (extendRows s v,0) (s (.inr i),t) = 0 := by
    rcases t with ((j|a)|z) <;> simp [payloadArray, extendRows]
    rfl
  constructor
  · rintro ⟨⟨v,hv⟩,hz⟩
    refine ⟨v, ?_⟩
    funext ⟨j,t⟩
    obtain ⟨i,rfl⟩ := s.surjective j
    cases i with
    | inl i => exact (congrFun hv (i,t)).trans (left v i t).symm
    | inr i => exact (congrFun hz (i,t)).trans (right v i t).symm
  · rintro ⟨v,rfl⟩
    exact ⟨⟨v, funext fun i => left v i.1 i.2⟩, funext fun i => right v i.1 i.2⟩

end Graph
end Noncomputability
end

/- Noncomputability.GroupReports -/
section
/-! # Recovering reported blocks from the selected payload characters -/

namespace Noncomputability.Layout
open Control RealPauli Survival Finset

/-- The unnormalized conditional state of a reported label is fixed by
the selected character moments. The linear map can act on the entire
reference register. -/
theorem group_reports {b n k m : ℕ} {J Q : Type} [Fintype J] [Nonempty J]
    (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (E F : QIT.Ensemble (Rows b n) (PortWord b n)) (g : Rows b n → Rows b n)
    (rep : Reports E F g) (f : Rows b k × J → Rows b n)
    (compat : ∀ i x, i.1 = (fun j => x (s (.inl j))) → f i = g x)
    (L : Matrix (PortWord b n) (PortWord b n) ℂ →ₗ[ℂ] Matrix Q Q ℂ)
    (M : Rows b k × J → Matrix Q Q ℂ)
    (agree : ∀ v : Rows b k, (∑ i, sign (parity (v,i.1)) • M i) =
      L (∑ x, sign (parity (extendRows s v,x)) • ((E.probs x : ℝ) • (E.states x).matrix)))
    (z : Rows b n) :
    (∑ i, if f i = z then M i else 0) = L ((F.probs z : ℝ) • (F.states z).matrix) := by
  let r : Rows b n → Rows b k := fun x j => x (s (.inl j))
  have hl : Function.Surjective (Prod.fst : Rows b k × J → Rows b k) :=
    fun y => ⟨(y,Classical.arbitrary J),rfl⟩
  have hr : Function.Surjective r := by
    intro y
    refine ⟨extendRows s y, ?_⟩
    funext j
    simp [r, extendRows]
  refine (group_characters Prod.fst r M
    (fun x => L ((E.probs x : ℝ) • (E.states x).matrix)) ?_ f g compat hl hr z).trans ?_
  · intro v
    rw [agree, map_sum]
    simp only [map_smul, extend_parity, r]
  · rw [rep.2.2, map_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : g x = z <;> simp [h]

end Noncomputability.Layout
end

/- Noncomputability.FlaggedInformation -/
section
/-! # Information between a classical message and publicly flagged noise -/

namespace Noncomputability.ReferencePurity
open Finset

variable {B G F : Type} [Fintype B] [DecidableEq B] [AddGroup G] [Fintype G]
  [Fintype F] [DecidableEq F]
  (U : G → unitary (Matrix B B ℂ)) (H : F → AddSubgroup G) (p : F → ℝ)

/-- The entropy of the public flag cancels in the mutual information.
The block formula also covers messages of probability zero. -/
theorem flagged_information (pos : ∀ f, 0 ≤ p f) (one : ∑ f, p f = 1)
    {M : Type} [Fintype M] [DecidableEq M] (E : QIT.Ensemble M B)
    (σ : QIT.State (M × (F × B)))
    (out : ∀ i j, block σ.matrix i j = if i = j then
      flaggedNoise U H p ((E.probs i : ℝ) • (E.states i).matrix) else 0) :
    let L := fun ρ : QIT.State B => ∑ f, p f *
      (twirlState U (H f) (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann
    σ.marginalA.vonNeumann = -(∑ i, QIT.xlog2 (E.probs i : ℝ)) ∧
    σ.marginalA.vonNeumann - σ.conditionalEntropy =
      L E.averageState - ∑ i, (E.probs i : ℝ) * L (E.states i) := by
  intro L
  choose T act ent using flagged_state U H p pos one
  let D : QIT.Ensemble M (F × B) := ⟨E.probs, E.weights_sum, fun i => T (E.states i)⟩
  have term (i : M) : flaggedNoise U H p ((E.probs i : ℝ) • (E.states i).matrix) =
      (D.probs i : ℂ) • (D.states i).matrix := by
    change flaggedNoise U H p ((E.probs i : ℂ) • (E.states i).matrix) =
      (E.probs i : ℂ) • (T (E.states i)).matrix
    rw [map_smul, act]
  have eq : σ = D.cqState := by
    apply QIT.State.ext
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    change block σ.matrix i j x y = QIT.Classical.block D.cqState.matrix i j x y
    rw [out]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, term, QIT.Classical.cqState_block_self]
    · rw [if_neg h, QIT.Classical.cqState_block_ne D h]
  have avg : D.averageState = T E.averageState := by
    apply QIT.State.ext
    rw [act, QIT.Ensemble.averageState_matrix, QIT.Ensemble.averageState_matrix, map_sum]
    exact sum_congr rfl fun i _ => (term i).symm
  have prob : ∑ i, (E.probs i : ℝ) = 1 := by exact_mod_cast E.weights_sum
  rw [eq, QIT.cqState_marginalA_vonNeumann, QIT.State.conditionalEntropy_eq,
    QIT.cqState_vonNeumann, D.cqState_marginalB_eq_averageState, avg, ent]
  refine ⟨rfl, ?_⟩
  simp only [D, ent, mul_add, sum_add_distrib, ← sum_mul, prob, one_mul]
  unfold L
  ring

end Noncomputability.ReferencePurity
end

/- Noncomputability.FlaggedCoeff -/
section
/-! # Operator coefficients under a linear map of the other register -/

namespace Noncomputability.ReferencePurity
open Finset

/-- Any matrix coefficient in the original first input commutes with
the linear map on the second input, even when the output carries a flag. -/
theorem flagged_coeff {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (L : Matrix X X ℂ →ₗ[ℂ] Matrix Q Q ℂ) (ρ : QIT.State (X × X)) (Z : QIT.State (Q × X))
    (HZ : ∀ i j x y, block Z.matrix x y i j = L (block ρ.matrix i j) x y)
    (Y : Matrix X X ℂ) :
    coeff Z.matrix Y = L (coeff (ρ.reindex (Equiv.prodComm _ _)).matrix Y) := by
  have expand : coeff (ρ.reindex (Equiv.prodComm _ _)).matrix Y =
      ∑ i, ∑ j, Y j i • block ρ.matrix i j := by
    ext x y : 1
    simp only [coeff, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  rw [expand]
  simp only [map_sum, map_smul]
  ext x y : 1
  simp only [coeff, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HZ,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

end Noncomputability.ReferencePurity
end

/- Noncomputability.ReportedMarginal -/
section
/-! # Marginals of a reported measurement

Discarding part of the reference preserves the law of the readout and
traces that same part out of each unnormalized conditional block.
-/

namespace Noncomputability.Switching
open ReferencePurity Finset

theorem reported_marginal {I P Q M : Type}
    [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]
    (ρ : QIT.State (I × (P × Q))) (Φ : QIT.Channel I M) (f : I → M)
    (action : ∀ x y, block ((Φ.prod (QIT.Channel.idChannel (P × Q))).applyState ρ).matrix x y =
      if x = y then ∑ i, if f i = x then block ρ.matrix i i else 0 else 0) :
    let g := fun X : Type => (Equiv.prodCongr (Equiv.refl X) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc X Q P).symm
    let σ := (Φ.prod (QIT.Channel.idChannel (P × Q))).applyState ρ
    (σ.reindex (g M)).marginalA.marginalA = σ.marginalA ∧
      ∀ x y, block (σ.reindex (g M)).marginalA.matrix x y =
        if x = y then ∑ i, if f i = x then
          block (ρ.reindex (g I)).marginalA.matrix i i else 0 else 0 := by
  intro g σ
  constructor
  · apply QIT.State.ext
    ext x y : 1
    change (∑ q : Q, ∑ p : P, σ.matrix (x,p,q) (y,p,q)) =
      ∑ z : P × Q, σ.matrix (x,z) (y,z)
    rw [Fintype.sum_prod_type, sum_comm]
  · intro x y
    ext u v : 1
    change (∑ p : P, block σ.matrix x y (p,u) (p,v)) = _
    simp only [σ, action]
    by_cases h : x = y
    · simp only [h, if_true, Matrix.sum_apply]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : f i = y
      · simp only [if_pos hi]
        rfl
      · simp [hi]
    · simp [h]

end Noncomputability.Switching
end

/- Noncomputability.JointLocalReadout -/
section
/-! # Entropies of a report from the common selected state -/

namespace Noncomputability.Layout.Ports
open Graph Control ReferencePurity RealPauli Switching Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

/-- The traced character moments determine the label and second output
jointly. The entropy of the entire report uses the same selected state. -/
theorem joint_local_readout {b n k m : ℕ} {J T D : Type}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype T] [Fintype D] [DecidableEq D]
    (C : Ports b) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (avg : ∀ τ : QIT.State (PortWord b n),
      Mask.switchEntropy (widths b) n p C.R A τ = C.meanOutput n τ)
    (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n)) (read : C.Reads ρ E) :
    let X := PortWord b n
    let F := Fin n → Mask.SwitchFlag (widths b)
    let Q := F × X
    let d := Mask.portWidths (widths b) n
    let H := fun u : F => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))
    let q := fun u : F => ∏ j, Mask.switchWeight (widths b) p (u j)
    let I := Survival.Rows b k × J
    let g := fun Y : Type => (Equiv.prodCongr (Equiv.refl Y) (Equiv.prodComm X Q)).trans
      (Equiv.prodAssoc Y Q X).symm
    ∀ Z : QIT.State (Q × X),
      (∀ i j x y, block Z.matrix x y i j = flaggedNoise A H q (block ρ.matrix i j) x y) →
    ∀ (ξ : QIT.State (I × X × Q)) (side : QIT.State ((Fin n → D) × X × Q))
      (R : Readouts b n T D (X × Q) (Survival.Rows b n))
      (t : T) (S : Finset (Fin n)) (h : Survival.Rows b n → Survival.Rows b n)
      (f : I → Survival.Rows b n) (Φ : QIT.Channel I (Survival.Rows b n)),
      R.state t = side → Reports E (R.input t S) h →
      (∀ v : Survival.Rows b k,
        (∑ i, sign (Survival.parity (v,i.1)) • block (ξ.reindex (g I)).marginalA.matrix i i) =
          coeff Z.matrix (Noncomputability.RealPauli.W (payloadMap C.control C.helper n (extendRows s v,0)))) →
      (∀ i x, i.1 = (fun j => x (s (.inl j))) → f i = h x) →
      let σ := (Φ.prod (QIT.Channel.idChannel (X × Q))).applyState ξ
      (∀ z r, block σ.matrix z r = if z = r then
        ∑ i, if f i = z then block ξ.matrix i i else 0 else 0) →
      σ.conditionalEntropy = (readoutState side S).vonNeumann - (readoutState side ∅).vonNeumann →
      σ.marginalA.vonNeumann = R.labelEntropy t S ∧
      σ.conditionalEntropy = R.bits t S - R.loss t S ∧
      σ.marginalA.vonNeumann - (σ.reindex (g _)).marginalA.conditionalEntropy = R.info C t S := by
  intro X F Q d H q I g Z hZ ξ side R t S h f Φ same rep mom compat σ action cond
  obtain ⟨_, pos, one⟩ := Mask.switch_law (widths b) p hp hp1 n
  let L := flaggedNoise A H q
  obtain ⟨marg, blocks⟩ := reported_marginal ξ Φ f action
  let M := fun i : I => block (ξ.reindex (g I)).marginalA.matrix i i
  have grouped := group_reports s E (R.input t S) h rep f compat L M (by
    intro v
    exact (mom v).trans ((flagged_coeff L ρ Z hZ _).trans
      (congrArg L (C.read_moments ρ E read (extendRows s v)))))
  have out (i j) : block (σ.reindex (g _)).marginalA.matrix i j =
      if i = j then L (((R.input t S).probs i : ℝ) • ((R.input t S).states i).matrix) else 0 :=
    (blocks i j).trans (by split <;> [exact grouped i; rfl])
  obtain ⟨label, info⟩ := flagged_information A H q pos one (R.input t S)
    (σ.reindex (g _)).marginalA out
  rw [marg] at label info
  refine ⟨label, ?_, info.trans ?_⟩
  · unfold Readouts.bits Readouts.loss readoutDeficit
    rw [same, sub_sub_cancel]
    exact cond
  · let E' := R.input t S
    change Mask.switchEntropy (widths b) n p C.R A E'.averageState -
      ∑ i, (E'.probs i : ℝ) * Mask.switchEntropy (widths b) n p C.R A (E'.states i) = _
    simp only [avg]
    rfl

end Noncomputability.Layout.Ports
end

/- Noncomputability.AssignmentLocalReadout -/
section
/-! # The local readout conditions for the preassigned side states -/

namespace Noncomputability.Layout.Ports
open Graph Control ReferencePurity RealPauli Switching Sharing Finset Sampling
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

/-- Once the common state for each assignment is fixed, the local
readout conditions hold for every admissible choice of report names. -/
theorem assignment_local_readout {b n : ℕ} (C : Ports b) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (avg : ∀ τ : QIT.State (PortWord b n),
      Mask.switchEntropy (widths b) n p C.R A τ = C.meanOutput n τ)
    (ρ : QIT.State (PortWord b n × PortWord b n)) :
    let X := PortWord b n
    let F := Fin n → Mask.SwitchFlag (widths b)
    let Q := F × X
    let d := Mask.portWidths (widths b) n
    let H := fun u : F => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))
    let q := fun u : F => ∏ j, Mask.switchWeight (widths b) p (u j)
    ∀ Z : QIT.State (Q × X),
      (∀ i j x y, block Z.matrix x y i j = flaggedNoise A H q (block ρ.matrix i j) x y) →
      (∀ U V : Finset (Fin n × Site), Disjoint U V →
        let N := fun S => twirlState A (Mask.forget d S) Z
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        (N U).vonNeumann + (N V).vonNeumann - (N (U ∪ V)).vonNeumann - (N ∅).vonNeumann =
          f U + f V - f (U ∪ V) - f ∅) →
    ∀ side : Assignment b n → QIT.State ((Fin n → Word b) × X × Q),
      (∀ t, AssignmentReadout C.control C.helper t A Z (side t)) →
    ∀ (E : QIT.Ensemble (Survival.Rows b n) X)
      (R : Readouts b n (Assignment b n) (Word b) (X × Q) (Survival.Rows b n)),
      C.Reads ρ E → R.state = side →
      (∀ t S, ∃ h, Reports E (R.input t S) h ∧ ReportFibres t S h) →
      R.LocalReadout C (Mask.switchProfile (widths b) n p C.R A ρ) := by
  intro X F Q d H q Z hZ gap side selected E R read same reports t S
  let T := assigned true t ∪ assigned false t
  let U := t.1 ∪ (t.2.1 ×ˢ (univ : Finset Site))
  let V := T ×ˢ (univ : Finset Site)
  have disj : Disjoint U V := provisional_disjoint t
  obtain ⟨s,J,fJ,dJ,nJ,ξ,_,_,cmi,_,_,mom,lift⟩ := selected t
  obtain ⟨h,rep,fibres⟩ := reports t S
  obtain ⟨f,Φ,compat,action,cond,_⟩ := lift S (Survival.Rows b n) h fibres
  refine ⟨U,V,disj,Survival.Rows b T.card × J,X,Q,Survival.Rows b n,
    inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,ξ,Φ,?_⟩
  exact ⟨cmi.trans (gap U V disj),
    C.joint_local_readout p hp hp1 A avg s ρ E read Z hZ ξ (side t) R t S h f Φ
      (congrFun same t) rep mom compat action cond⟩

end Noncomputability.Layout.Ports
end

/- Noncomputability.GroupRetained -/
section
/-! # Recovering reported operator blocks from the selected characters -/

namespace Noncomputability.Control
open Survival RealPauli Finset

/-- A report can forget or hash the selected words. Its operator block is
obtained by applying one linear map to the sum of the corresponding effects.
No positivity of the individual images of the effects is assumed. -/
theorem group_retained {b n k m : ℕ} {J D Q R : Type} [Fintype J] [Nonempty J] [DecidableEq R]
    (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (W : Rows b n → Matrix D D ℂ)
    (L : Matrix D D ℂ →ₗ[ℂ] Matrix Q Q ℂ)
    (M : Rows b k × J → Matrix Q Q ℂ)
    (f : Rows b k × J → R) (g : Rows b n → R)
    (compat : ∀ i x, i.1 = (fun j => x (s (.inl j))) → f i = g x)
    (agree : ∀ v : Rows b k, (∑ i, sign (parity (v,i.1)) • M i) =
      L (W (fun j => Sum.elim v (fun _ => 0) (s.symm j)))) (z : R) :
    let P := fun x : Rows b n => (Fintype.card (Rows b n) : ℂ)⁻¹ •
      ∑ w, sign (parity (w,x)) • W w
    (∑ i, if f i = z then M i else 0) = L (∑ x, if g x = z then P x else 0) := by
  intro P
  have symm (u v : Rows b n) : parity (u,v) = parity (v,u) := by
    simp only [parity, dot, mul_comm]
  have inv (v : Rows b n) : (∑ x, sign (parity (v,x)) • P x) = W v := by
    have eq := character_fiber id W v
    simp only [id_eq, Fintype.sum_ite_eq'] at eq
    have nz : (Fintype.card (Rows b n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    calc
      _ = (Fintype.card (Rows b n) : ℂ)⁻¹ •
          ∑ x, sign (parity (x,v)) • ∑ w, sign (parity (x,w)) • W w := by
        rw [smul_sum]
        refine sum_congr rfl fun x _ => ?_
        unfold P
        have eqx : (∑ w, sign (parity (w,x)) • W w) = ∑ w, sign (parity (x,w)) • W w :=
          sum_congr rfl fun w _ => by rw [symm w x]
        rw [eqx, symm v x, smul_comm]
      _ = W v := by rw [eq, inv_smul_smul₀ nz]
  let r := fun x : Rows b n => fun j => x (s (.inl j))
  let extn := fun v : Rows b k => fun j => Sum.elim v (fun _ => 0) (s.symm j)
  have restrict (v : Rows b k) (x : Rows b n) : parity (extn v,x) = parity (v,r x) := by
    unfold parity
    rw [← s.sum_comp, Fintype.sum_sum_type]
    simp [extn, r, dot]
  have hl : Function.Surjective (Prod.fst : Rows b k × J → Rows b k) :=
    fun y => ⟨(y,Classical.arbitrary J),rfl⟩
  have hr : Function.Surjective r := by
    intro y
    refine ⟨extn y,?_⟩
    funext j
    simp [r, extn]
  refine (group_characters Prod.fst r M (fun x => L (P x)) ?_ f g compat hl hr z).trans ?_
  · intro v
    rw [agree]
    change L (W (extn v)) = _
    rw [← inv, map_sum]
    simp only [restrict, map_smul]
  · rw [map_sum]
    exact sum_congr rfl fun x _ => by by_cases h : g x = z <;> simp [h]

end Noncomputability.Control
end

/- Noncomputability.JointReportBlocks -/
section
/-! # From character moments to the flagged report matrices -/

namespace Noncomputability.Sampling
open Finset Survival ReferencePurity RealPauli
open scoped Matrix
set_option maxHeartbeats 1300000

/-- The flags come from applying H to the second input. The moment
equations retain the entire first output and both reference indices.
The conclusion supplies the flag and readout hypotheses of joint_branch_cost. -/
theorem joint_report_blocks {b n k m : ℕ} {J X F K : Type}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype X] [DecidableEq X]
    [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
    (s : (Fin k ⊕ Fin m) ≃ Fin n)
    (W : Rows b n → QIT.CMatrix X) (p : F → ℝ)
    (N : QIT.CMatrix X →ₗ[ℂ] QIT.CMatrix X)
    (H : F → QIT.CMatrix X →ₗ[ℂ] QIT.CMatrix X)
    (ρ : QIT.State (X × X)) (Z : QIT.State ((F × X) × X))
    (flags : ∀ i j (u v : F) r t, block Z.matrix (u,r) (v,t) i j =
      if u = v then (p u : ℂ) * H u (block ρ.matrix i j) r t else 0)
    (ξ : QIT.State ((Rows b k × J) × X × F × X))
    (moments : ∀ (v : Rows b k) (q r : F × X),
      (∑ i, sign (parity (v,i.1)) • (Matrix.of fun x y : X =>
        ξ.matrix (i,x,q) (i,y,r))) =
      N (block Z.matrix q r * W (fun j => Sum.elim v (fun _ => 0) (s.symm j))))
    (f : Rows b k × J → K) (g : Rows b n → K)
    (compat : ∀ i w, i.1 = (fun j => w (s (.inl j))) → f i = g w)
    (σ : QIT.State (K × X × F × X))
    (report : ∀ z t, block σ.matrix z t = if z = t then
      ∑ i, if f i = z then block ξ.matrix i i else 0 else 0) :
    let P := fun w : Rows b n => (Fintype.card (Rows b n) : ℂ)⁻¹ •
      ∑ v, sign (parity (v,w)) • W v
    ∃ (e : (K × X × F × X) ≃ (((K × X) × X) × F))
      (M : F → QIT.CMatrix ((K × X) × X)),
      (σ.reindex e).matrix = Matrix.blockDiagonal M ∧
      ∀ u z t x y r l,
        let B := Matrix.of fun i j => H u (Matrix.of fun c d => ρ.matrix (i,c) (j,d)) r l
        let E := ∑ w, if g w = z then P w else 0
        M u ((z,x),r) ((t,y),l) = (p u : ℂ) * (if z = t then N (B * E) x y else 0) := by
  intro P
  let E (z : K) := ∑ w, if g w = z then P w else 0
  have entry (z t : K) (x y : X) (q r : F × X) :
      σ.matrix (z,x,q) (t,y,r) =
        if z = t then N (block Z.matrix q r * E z) x y else 0 := by
    change block σ.matrix z t (x,q) (y,r) = _
    rw [report]
    by_cases h : z = t
    · rw [if_pos h, if_pos h]
      let L : QIT.CMatrix X →ₗ[ℂ] QIT.CMatrix X :=
        { toFun := fun Y => N (block Z.matrix q r * Y)
          map_add' := fun Y T => by rw [Matrix.mul_add, map_add]
          map_smul' := fun c Y => by rw [Matrix.mul_smul, map_smul]; rfl }
      let D := fun i : Rows b k × J => Matrix.of fun a c : X => ξ.matrix (i,a,q) (i,c,r)
      have group := Control.group_retained s W L D f g compat (fun v => moments v q r) z
      change _ = L (E z) x y
      change (∑ i, if f i = z then D i else 0) = L (E z) at group
      rw [← group]
      simp only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply, block, D, Matrix.of_apply]
    · rw [if_neg h, if_neg h, Matrix.zero_apply]
  let e : (K × X × F × X) ≃ (((K × X) × X) × F) :=
    ⟨fun a => (((a.1,a.2.1),a.2.2.2),a.2.2.1),
      fun a => (a.1.1.1,a.1.1.2,a.2,a.1.2),fun _ => rfl,fun _ => rfl⟩
  let M (u : F) : QIT.CMatrix ((K × X) × X) :=
    Matrix.of fun i j => σ.matrix (i.1.1,i.1.2,u,i.2) (j.1.1,j.1.2,u,j.2)
  refine ⟨e,M,?_,?_⟩
  · ext ⟨⟨⟨z,x⟩,r⟩,u⟩ ⟨⟨⟨t,y⟩,l⟩,v⟩ : 1
    rw [Matrix.blockDiagonal_apply']
    by_cases h : u = v
    · subst v
      rw [if_pos rfl]
      rfl
    · rw [if_neg h]
      have vanish : block Z.matrix (u,r) (v,l) = 0 := by
        ext i j : 1
        rw [flags, if_neg h, Matrix.zero_apply]
      change σ.matrix (z,x,u,r) (t,y,v,l) = 0
      rw [entry, vanish, Matrix.zero_mul, map_zero, Matrix.zero_apply, ite_self]
  · intro u z t x y r l B T
    have diag : block Z.matrix (u,r) (u,l) = (p u : ℂ) • B := by
      ext i j : 1
      rw [flags, if_pos rfl]
      rfl
    change σ.matrix (z,x,u,r) (t,y,u,l) = (p u : ℂ) * (if z = t then N (B * E z) x y else 0)
    rw [entry, diag, Matrix.smul_mul, map_smul, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

end Noncomputability.Sampling
end

/- Noncomputability.AssignmentBlocks -/
section
/-! # Report blocks at one assignment and activation -/

namespace Noncomputability.Sampling
open Control Switching Graph Layout RealPauli ReferencePurity Finset Sharing
open scoped Matrix Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3700000

/-- The report state retains both masked outputs. Its conditional
entropy is the readout gain of the preassigned side state. Its blocks
are indexed by the actual report, with no normalization by flag mass. -/
theorem assignment_blocks {b n : ℕ} (C : Ports b) (t : Assignment b n)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    {F : Type} [Fintype F] [DecidableEq F]
    (G : F → AddSubgroup (Mask.Dual (Mask.portWidths (widths b) n))) (q : F → ℝ)
    (ρ : QIT.State (PortWord b n × PortWord b n))
    (Z : QIT.State ((F × PortWord b n) × PortWord b n))
    (flags : ∀ i j x y, block Z.matrix x y i j = flaggedNoise A G q (block ρ.matrix i j) x y)
    (side : QIT.State ((Fin n → Word b) × PortWord b n × F × PortWord b n))
    (read : AssignmentReadout C.control C.helper t A Z side)
    (S : Finset (Fin n)) {K : Type} [Fintype K] [DecidableEq K]
    (h : Survival.Rows b n → K) (fibres : ReportFibres t S h) :
    let X := PortWord b n
    let U := t.1 ∪ (t.2.1 ×ˢ (univ : Finset Site))
    let D := Mask.forget (Mask.portWidths (widths b) n) U
    ∃ σ : QIT.State (K × X × F × X),
      σ.marginalB.vonNeumann = (twirlState A D Z).vonNeumann ∧
      σ.conditionalEntropy =
        (readoutState side S).vonNeumann - (readoutState side ∅).vonNeumann ∧
      ∃ (e : (K × X × F × X) ≃ (((K × X) × X) × F))
        (M : F → QIT.CMatrix ((K × X) × X)),
        (σ.reindex e).matrix = Matrix.blockDiagonal M ∧
        ∀ u z v x y a c,
          let B := Matrix.of fun i j => noiseMap A (G u)
            (Matrix.of fun l r => ρ.matrix (i,l) (j,r)) a c
          let E := ∑ w, if h w = z then C.arrayProjector w else 0
          M u ((z,x),a) ((v,y),c) = (q u : ℂ) *
            (if z = v then noiseMap A D (B * E) x y else 0) := by
  intro X U D
  obtain ⟨s,J,fJ,dJ,nJ,ξ,_,_,_,_,mom,_,reports⟩ := read
  obtain ⟨f,Φ,compat,action,cond,marg⟩ := reports S K h fibres
  let σ := (Φ.prod (QIT.Channel.idChannel (X × F × X))).applyState ξ
  refine ⟨σ,marg,cond,?_⟩
  exact joint_report_blocks s (fun v => Noncomputability.RealPauli.W (payloadMap C.control C.helper n (v,0)))
    q (noiseMap A D) (fun u => noiseMap A (G u)) ρ Z
    (fun i j u v a c => flags i j (u,a) (v,c)) ξ mom f h compat σ action

end Noncomputability.Sampling
end

/- Noncomputability.WeightedOutcomes -/
section
/-! # Reading weighted sums of conditional states without division by mass -/

namespace Noncomputability.Layout.Ports
open Graph RealPauli Survival Finset

variable {b n : ℕ} (C : Ports b)

private noncomputable def readoutLinear (y : Rows b n) :
    Register (Graph.total b*n) 1 →ₗ[ℝ] ℝ where
  toFun M := ((∑ v, sign (parity (v,y)) *
    (M * Noncomputability.RealPauli.W (Control.payloadMap C.control C.helper n (v,0))).trace) /
    (Fintype.card (Rows b n) : ℂ)).re
  map_add' X Y := by
    simp only [Matrix.add_mul, Matrix.trace_add, mul_add, sum_add_distrib, add_div, Complex.add_re]
  map_smul' r X := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_left_comm _ (r : ℂ),
      ← mul_sum, mul_div_assoc, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]

variable {X : Type} [Fintype X] (ρ : X → QIT.State (Rows (Graph.total b*n) 1))
    (σ : QIT.State (Rows (Graph.total b*n) 1)) (q : X → ℝ) (r : ℝ)
    (h : r • σ.matrix = ∑ x, q x • (ρ x).matrix)

include h

/-- Linearity applies to unnormalized branches, including branches of mass zero. -/
theorem outcomes_weighted (y : Rows b n) :
    r * C.outcomes σ y = ∑ x, q x * C.outcomes (ρ x) y := by
  have eq := congrArg (C.readoutLinear y) h
  simp only [map_smul, map_sum, smul_eq_mul] at eq
  exact eq

/-- Coarse-graining the input labels commutes with restricting the output array. -/
theorem restricted_weighted (S : Finset (Fin n)) (y : Rows b S.card) :
    r * C.restricted σ S y = ∑ x, q x * C.restricted (ρ x) S y := by
  unfold restricted
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  split
  · exact C.outcomes_weighted ρ σ q r h z
  · simp

end Noncomputability.Layout.Ports
end


