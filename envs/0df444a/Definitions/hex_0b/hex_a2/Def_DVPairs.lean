-- Prove2me | Definitions.hex_0b.hex_a2.Def_DVPairs
-- name    : DVPairs
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:12:42.130801+00:00
-- url     : https://prove2.me/theorems/0ba22bf6-7023-5dc7-afed-fc55fd2ea4b6
-- title:
--   A rational pair of channels with simultaneous certificates
-- statement:
--   The Fourier control and a change of coordinates give rational Choi entries for the selected channels. Rank, entropy and size estimates yield the buffered pair tests after allocating the branch dimensions.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.FourierBasis, Delayed.Proof.LabelRetraction, Delayed.Proof.FourierLabels, Delayed.Proof.PhaseSum.

import Definitions.hex_f5.hex_6d.Def_DVFactors
import Definitions.hex_7b.hex_e2.Def_DVTests
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Matrix.Basis

section

/- Delayed.Proof.FourierBasis -/
/-!
# Fourier measurement on a prime-dimensional register

Row `r` of the measurement unitary is the adjoint of the Fourier vector
with phase `r*z`. The product of entries at columns `z` and `w` therefore
has phase `r*(w-z)`, as required for the transposed measurement projector.
-/

open Nonadditivity

namespace Delayed.Proof

private noncomputable def fourierMatrix (p : ℕ) [Fact p.Prime] :
    Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun r z => (Real.sqrt p : ℂ)⁻¹ * ZMod.stdAddChar (-(r*z))

private theorem fourierMatrix_pair (p : ℕ) [Fact p.Prime] (r z w : ZMod p) :
    fourierMatrix p r z * star (fourierMatrix p r w) =
      (p : ℂ)⁻¹ * ZMod.stdAddChar (r * (w - z)) := by
  have hs : (Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow, pow_two, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hc : star ((Real.sqrt p : ℂ)⁻¹) = (Real.sqrt p : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [fourierMatrix, Matrix.of_apply, Matrix.of_apply, star_mul, Weyl.char_star,
    neg_neg, hc, mul_comm (ZMod.stdAddChar (r*w)), mul_mul_mul_comm, hs,
    ← AddChar.map_add_eq_mul, add_comm, ← sub_eq_add_neg, ← mul_sub]

/-- The unitary taking the Fourier measurement basis to the computational basis. -/
noncomputable def fourierBasis (p : ℕ) [Fact p.Prime] :
    unitary (Matrix (ZMod p) (ZMod p) ℂ) := by
  refine ⟨fourierMatrix p, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  ext z w : 1
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have h (r : ZMod p) : star (fourierMatrix p r z) * fourierMatrix p r w =
      (p : ℂ)⁻¹ * ZMod.stdAddChar (r * (z - w)) :=
    (mul_comm _ _).trans (fourierMatrix_pair p r w z)
  simp only [Matrix.conjTranspose_apply, h, ← Finset.mul_sum, Weyl.character_orthogonality]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [sub_eq_zero, mul_ite, inv_mul_cancel₀ hp, mul_zero]

theorem fourierBasis_apply (p : ℕ) [Fact p.Prime] (r z : ZMod p) :
    (fourierBasis p : Matrix _ _ ℂ) r z =
      (Real.sqrt p : ℂ)⁻¹ * ZMod.stdAddChar (-(r*z)) := rfl

theorem fourierBasis_pair (p : ℕ) [Fact p.Prime] (r z w : ZMod p) :
    (fourierBasis p : Matrix _ _ ℂ) r z * star ((fourierBasis p : Matrix _ _ ℂ) r w) =
      (p : ℂ)⁻¹ * ZMod.stdAddChar (r * (w - z)) :=
  fourierMatrix_pair p r z w

end Delayed.Proof

end

section

/- Delayed.Proof.LabelRetraction -/
/-!
# A label register with one unused outcome

Keep the entire block of valid labels and replace the remaining label
by a uniform one. Embedding into the valid block gives a channel right
inverse, including on off-diagonal entries. The final control measurement
uses only the diagonal of the resulting register.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped Matrix

namespace Delayed.Proof

variable {D R : Type} [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Nonempty R]

theorem label_retraction (e : R ⊕ Unit ≃ D) :
    ∃ (A : KrausChannel D R (Unit ⊕ Unit × R)) (I : KrausChannel R D Unit),
      (∀ X, A.map (I.map X) = X) ∧
      ∀ (X : Matrix D D ℂ) (r : R),
        A.map X r r = X (e (.inl r)) (e (.inl r)) +
          X (e (.inr ())) (e (.inr ())) * (Fintype.card R : ℂ)⁻¹ := by
  obtain ⟨S, hS⟩ := exists_reset_channel Unit (maximallyMixed R)
  let T := sumChannel (identity : KrausChannel R R Unit) S
  let A := T.reindex e (Equiv.refl R)
  let J := (1 : Matrix D D ℂ).submatrix id (e ∘ Sum.inl)
  let K := (1 : Matrix D D ℂ).submatrix id (e ∘ Sum.inr)
  obtain ⟨hj, _, ho, _⟩ := complement_coordinates e
  have hJ : Jᴴ * J = 1 := hj
  have hz : Kᴴ * J = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose ho
  have hA (X : Matrix D D ℂ) :
      A.map X = X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) +
        S.map (X.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
    have hr : A.map X = T.map (Matrix.reindex e.symm e.symm X) := by
      have h := T.reindex_map e (Equiv.refl R) (Matrix.reindex e.symm e.symm X)
      rw [show Matrix.reindex e e (Matrix.reindex e.symm e.symm X) = X from
        (Matrix.reindex e e).apply_symm_apply X] at h
      exact h
    rw [hr]
    unfold T
    rw [sumChannel_map, identity_map]
    rfl
  refine ⟨A, isometryChannel J hJ, fun X => ?_, fun X r => ?_⟩
  · have hi : (isometryChannel J hJ).map X = J * X * Jᴴ := by
      simp [isometryChannel, KrausChannel.map]
    rw [hi, hA, ← compress_matrix (e ∘ Sum.inl), ← compress_matrix (e ∘ Sum.inr)]
    change Jᴴ * (J * X * Jᴴ) * J + S.map (Kᴴ * (J * X * Jᴴ) * K) = X
    rw [← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul,
      Matrix.mul_assoc, hJ, Matrix.mul_one, ← Matrix.mul_assoc Kᴴ, ← Matrix.mul_assoc Kᴴ,
      hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, S.map_zero, add_zero]
  · rw [hA, hS]
    simp [Matrix.trace, maximallyMixed]

/-- Identify the nonzero elements with units in the prime field. -/
def splitZero (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ ⊕ Unit ≃ ZMod p where
  toFun := Sum.elim (fun r => r.val) (fun _ => 0)
  invFun x := if hx : x = 0 then .inr () else .inl (Units.mk0 x hx)
  left_inv := by
    rintro (r|⟨⟩)
    · simp [r.ne_zero]
    · simp
  right_inv := by
    intro x
    by_cases h : x = 0 <;> simp [h]

end Delayed.Proof

end

section

/- Delayed.Proof.FourierLabels -/
/-!
# Selecting any nonzero Fourier frequency

Apply the Fourier transform, keeping nonzero labels and spreading
zero uniformly over them. The diagonal formula is the sole information
needed to compute the Choi entries after the control measurement.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped Matrix

namespace Delayed.Proof

private theorem undo_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    (unitaryChannel U).map ((unitaryChannel (star U)).map X) = X := by
  let M : Matrix ι ι ℂ := U
  have hu : M * Mᴴ = 1 := Unitary.coe_mul_star_self U
  rw [unitaryChannel_map, unitaryChannel_map]
  change M * (Mᴴ * X * (Mᴴ)ᴴ) * Mᴴ = X
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc M, ← Matrix.mul_assoc M,
    hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

private theorem fourier_diagonal (p : ℕ) [Fact p.Prime] (z w r : ZMod p) :
    (unitaryChannel (fourierBasis p)).map (Matrix.single z w 1) r r =
      (p : ℂ)⁻¹ * ZMod.stdAddChar (r * (w - z)) := by
  rw [unitaryChannel_map, ← fourierBasis_pair]
  simp [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, ite_and]

theorem fourier_retraction (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (A : KrausChannel (ZMod p) (ZMod p)ˣ (Fin n))
      (I : KrausChannel (ZMod p)ˣ (ZMod p) (Unit × Unit)),
      (∀ X, A.map (I.map X) = X) ∧
      ∀ (z w : ZMod p) (r : (ZMod p)ˣ), A.map (Matrix.single z w 1) r r =
        (p : ℂ)⁻¹ * (ZMod.stdAddChar ((r:ZMod p)*(w-z)) +
          (Fintype.card (ZMod p)ˣ : ℂ)⁻¹) := by
  obtain ⟨S, J, hi, hs⟩ := label_retraction (splitZero p)
  let U := fourierBasis p
  let A := S.comp (unitaryChannel U)
  refine ⟨_, A.reindexKraus (Fintype.equivFin _), (unitaryChannel (star U)).comp J,
    fun X => ?_, fun z w r => ?_⟩
  · rw [reindexKraus_map]
    unfold A
    rw [KrausChannel.comp_map, KrausChannel.comp_map, undo_unitary, hi]
  · rw [reindexKraus_map]
    unfold A U
    rw [KrausChannel.comp_map, hs, fourier_diagonal, fourier_diagonal]
    simp [splitZero, mul_add]

end Delayed.Proof

end

section

/- Delayed.Proof.PhaseSum -/
/-!
# Rationality of the Fourier-controlled average

The zero outcome is redistributed uniformly over nonzero labels. Each
Fourier mode of a Choi entry then contributes two complete sums over
the nonzero elements of the prime field.
-/

namespace Delayed.Proof

variable {p : ℕ} [Fact p.Prime]

theorem sum_unit_character (c : ZMod p) :
    (∑ r : (ZMod p)ˣ, ZMod.stdAddChar ((r : ZMod p) * c)) =
      if c = 0 then (p : ℂ) - 1 else -1 := by
  have hu : (∑ r : (ZMod p)ˣ, ZMod.stdAddChar ((r : ZMod p) * c)) =
      ∑ r : {r : ZMod p // r ≠ 0}, ZMod.stdAddChar (r.val * c) :=
    unitsEquivNeZero.sum_comp (fun r : {r : ZMod p // r ≠ 0} => ZMod.stdAddChar (r.val * c))
  have h := Fintype.sum_eq_add_sum_subtype_ne (fun r : ZMod p => ZMod.stdAddChar (r * c)) 0
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, zero_mul,
    AddChar.map_zero_eq_one, ← hu] at h
  rw [eq_sub_of_add_eq' h.symm]
  split <;> simp

theorem phase_average_rational (T : (ZMod p)ˣ → ℂ)
    (h : ∃ a : ZMod p → ℂ, (∀ k, a k ∈ rationalEntries) ∧
      ∀ r, T r = ∑ k, a k * ZMod.stdAddChar ((r : ZMod p) * k)) (d : ZMod p) :
    (p : ℂ)⁻¹ * ∑ r : (ZMod p)ˣ,
      (ZMod.stdAddChar ((r : ZMod p) * d) + (Fintype.card (ZMod p)ˣ : ℂ)⁻¹) * T r ∈
        rationalEntries := by
  obtain ⟨a, ha, hT⟩ := h
  have hinv (n : ℕ) : (n : ℂ)⁻¹ ∈ rationalEntries := by
    simpa using! rationalEntries.algebraMap_mem (n : ℚ)⁻¹
  have hs (c : ZMod p) :
      (∑ r : (ZMod p)ˣ, ZMod.stdAddChar ((r : ZMod p) * c)) ∈ rationalEntries := by
    rw [sum_unit_character]
    split
    · exact rationalEntries.sub_mem (rationalEntries.natCast_mem _) rationalEntries.one_mem
    · exact rationalEntries.neg_mem rationalEntries.one_mem
  apply rationalEntries.mul_mem (hinv p)
  simp_rw [hT, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply rationalEntries.sum_mem
  intro k _
  have shift (r : (ZMod p)ˣ) :
      (ZMod.stdAddChar ((r : ZMod p) * d) + (Fintype.card (ZMod p)ˣ : ℂ)⁻¹) *
          (a k * ZMod.stdAddChar ((r : ZMod p) * k)) =
        a k * (ZMod.stdAddChar ((r : ZMod p) * (d + k)) +
          (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ * ZMod.stdAddChar ((r : ZMod p) * k)) := by
    rw [mul_add (r : ZMod p) d k, AddChar.map_add_eq_mul]
    ring
  simp_rw [shift]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact rationalEntries.mul_mem (ha k)
    (rationalEntries.add_mem (hs _) (rationalEntries.mul_mem (hinv _) (hs k)))

end Delayed.Proof

end

section

/- Delayed.Proof.Preprocess -/
/-!
# Preprocessing the inputs of parallel channels

The composition rule holds on every joint matrix. A lower bound over
all joint states therefore persists under local preprocessing.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ A K μ ν η B L : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]
  [Fintype A] [DecidableEq A] [Fintype K]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]
  [Fintype B] [DecidableEq B] [Fintype L]

private theorem preprocess_of_map {ξ ζ : Type} [Fintype ξ] [Fintype ζ]
    (E : KrausChannel ι ο κ) (I : KrausChannel A ι K)
    (F : KrausChannel μ ν η) (J : KrausChannel B μ L)
    (R : KrausChannel A ο ξ) (G : KrausChannel B ν ζ)
    (hR : ∀ X, R.map X = E.map (I.map X)) (hG : ∀ Y, G.map Y = F.map (J.map Y))
    (X : Matrix (A × B) (A × B) ℂ) :
    (R.tensor G).map X = (E.tensor F).map ((I.tensor J).map X) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [KrausChannel.map_add, hx, hy]
  | h_std_basis i j c =>
    obtain ⟨a, u⟩ := i
    obtain ⟨b, v⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single, tensor_map, tensor_map, tensor_map,
      hR, hG]

theorem preprocess_tensor_map (E : KrausChannel ι ο κ) (I : KrausChannel A ι K)
    (F : KrausChannel μ ν η) (J : KrausChannel B μ L)
    (X : Matrix (A × B) (A × B) ℂ) :
    ((E.comp I).tensor (F.comp J)).map X = (E.tensor F).map ((I.tensor J).map X) :=
  preprocess_of_map E I F J (E.comp I) (F.comp J) (E.comp_map I) (F.comp_map J) X

theorem preprocess_map (E : KrausChannel ι ο κ) (I : KrausChannel A ι K)
    (H : KrausChannel μ ν η) (X : Matrix (A × μ) (A × μ) ℂ) :
    ((E.comp I).tensor H).map X =
      (E.tensor H).map ((I.tensor (identity : KrausChannel μ μ Unit)).map X) :=
  preprocess_of_map E I H identity (E.comp I) H (E.comp_map I) (fun Y => by rw [identity_map]) X

theorem preprocess_bound [DecidableEq ο] [DecidableEq ν]
    (E : KrausChannel ι ο κ) (I : KrausChannel A ι K)
    (H : KrausChannel μ ν η) (α : ℝ≥0) (s : ℝ)
    (h : ∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) (ρ : DensityMatrix (A × μ)) :
    s ≤ renyiBits α (((E.comp I).tensor H).output ρ) := by
  let σ := (I.tensor (identity : KrausChannel μ μ Unit)).output ρ
  have he : ((E.comp I).tensor H).output ρ = (E.tensor H).output σ :=
    DensityMatrix.ext (preprocess_map E I H ρ.matrix)
  rw [he]
  exact h σ

/-- A channel right inverse recovers every joint input, including entangled states. -/
theorem preprocess_iff [DecidableEq ο] [DecidableEq ν]
    (E : KrausChannel ι ο κ) (I : KrausChannel A ι K) (J : KrausChannel ι A L)
    (hJ : ∀ X, I.map (J.map X) = X) (H : KrausChannel μ ν η) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((E.comp I).tensor H).output ρ)) ↔
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) := by
  refine ⟨?_, preprocess_bound E I H α s⟩
  intro h ρ
  let σ := (J.tensor (identity : KrausChannel μ μ Unit)).output ρ
  have he : (E.tensor H).output ρ = ((E.comp I).tensor H).output σ :=
    DensityMatrix.ext (preprocess_of_map (E.comp I) J H identity E H
      (fun X => by rw [KrausChannel.comp_map, hJ]) (fun Y => by rw [identity_map]) ρ.matrix)
  rw [he]
  exact h σ

end Delayed.Proof

end

section

/- Delayed.Proof.FourierControl -/
/-!
# Fourier control of a family of channel maps

The common label preprocessing admits a channel right inverse. Thus the
sender can realize every original choice. The sum over nonzero labels
preserves rationality whenever each Choi entry is a rational linear
combination of the corresponding additive characters.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped Kronecker NNReal

namespace Delayed.Proof

variable {ι ο κ D R τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] [Fintype τ]

theorem tensor_identity_retract {η : Type} [Fintype η]
    (A : KrausChannel D R τ) (J : KrausChannel R D η)
    (h : ∀ X, A.map (J.map X) = X) (X : Matrix (R × ι) (R × ι) ℂ) :
    (A.tensor (identity : KrausChannel ι ι Unit)).map
      ((J.tensor (identity : KrausChannel ι ι Unit)).map X) = X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [KrausChannel.map_add, hx, hy]
  | h_std_basis i j c =>
    obtain ⟨x, i⟩ := i
    obtain ⟨y, j⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single, tensor_map, tensor_map, h,
      identity_map, identity_map]

omit [DecidableEq ο] in
theorem control_choi_entry (T : R → KrausChannel ι ο κ) (A : KrausChannel D R τ)
    (z w : D) (i j : ι) (a b : ο) :
    ((controlled T).comp (A.tensor (identity : KrausChannel ι ι Unit))).map
        (Matrix.single (z, i) (w, j) 1) a b =
      ∑ r, A.map (Matrix.single z w 1) r r * (T r).map (Matrix.single i j 1) a b := by
  have hu : Matrix.single (z, i) (w, j) (1:ℂ) =
      Matrix.single z w (1:ℂ) ⊗ₖ Matrix.single i j (1:ℂ) := by
    rw [Matrix.single_kronecker_single, one_mul]
  rw [hu, KrausChannel.comp_map, tensor_map, identity_map, controlled_map, Matrix.sum_apply]
  simp only [selector_tensor, KrausChannel.map_smul, Matrix.smul_apply, smul_eq_mul]

variable {p : ℕ} [Fact p.Prime]

/-- Measuring a nonzero Fourier label, with zero redistributed uniformly. -/
def FourierEntries {η : Type} [Fintype η]
    (P : KrausChannel (ZMod p × ι) ο η) (T : (ZMod p)ˣ → KrausChannel ι ο κ) : Prop :=
  ∀ z w i j a b, P.map (Matrix.single (z,i) (w,j) 1) a b =
    ∑ r : (ZMod p)ˣ, ((p : ℂ)⁻¹ * (ZMod.stdAddChar ((r : ZMod p)*(w-z)) +
      (Fintype.card (ZMod p)ˣ : ℂ)⁻¹)) * (T r).map (Matrix.single i j 1) a b

theorem fourier_control (T : (ZMod p)ˣ → KrausChannel ι ο κ)
    (ht : ∀ i j a b, ∃ c : ZMod p → ℂ, (∀ k, c k ∈ rationalEntries) ∧
      ∀ r, (T r).map (Matrix.single i j 1) a b =
        ∑ k, c k * ZMod.stdAddChar ((r : ZMod p)*k)) :
    ∃ (n : ℕ) (P : KrausChannel (ZMod p × ι) ο (Fin n)),
      (∀ i j a b, P.map (Matrix.single i j 1) a b ∈ rationalEntries) ∧
      FourierEntries P T ∧
      ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
        [Fintype Z] (H : KrausChannel X Y Z) (α : ℝ≥0) (s : ℝ),
        (∀ ρ, s ≤ renyiBits α ((P.tensor H).output ρ)) ↔
        (∀ ρ, s ≤ renyiBits α (((controlled T).tensor H).output ρ)) := by
  obtain ⟨m, A, J, hJ, ha⟩ := fourier_retraction p
  let I := (identity : KrausChannel ι ι Unit)
  let E := (controlled T).comp (A.tensor I)
  let u := Fintype.equivFin ((Fin m × Unit) × (ZMod p)ˣ × κ)
  have hE : FourierEntries (E.reindexKraus u) T := by
    intro z w i j a b
    rw [reindexKraus_map]
    unfold E I
    rw [control_choi_entry]
    simp only [ha]
  refine ⟨_, E.reindexKraus u, ?_, hE, ?_⟩
  · rintro ⟨z, i⟩ ⟨w, j⟩ a b
    rw [hE]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact phase_average_rational (fun r => (T r).map (Matrix.single i j 1) a b)
      (ht i j a b) (w-z)
  · intro X Y Z _ _ _ _ _ H α s
    have he (ρ) : ((E.reindexKraus u).tensor H).output ρ = (E.tensor H).output ρ :=
      DensityMatrix.ext (map_eq_of_kraus_equiv (E.tensor H) ((E.reindexKraus u).tensor H)
        (u.prodCongr (Equiv.refl Z)) (fun _ => rfl) ρ.matrix)
    simp only [he]
    exact preprocess_iff (controlled T) (A.tensor I) (J.tensor I)
      (tensor_identity_retract A J hJ) H α s

end Delayed.Proof

end

section

/- Delayed.Proof.FrequencySelect -/
/-!
# Selecting a prescribed pair of Fourier labels

The Choi formula identifies each channel with Fourier measurement
followed by classical control. Placing a nonzero Fourier label beside
each data register therefore selects the corresponding pair of channels
even when the data registers are entangled.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped Kronecker Matrix

namespace Delayed.Proof

variable {p : ℕ} [Fact p.Prime]

private noncomputable def frequencyMatrix (r : (ZMod p)ˣ) : Matrix (ZMod p) (ZMod p) ℂ :=
  (unitaryChannel (star (fourierBasis p))).map (Matrix.single (r : ZMod p) (r : ZMod p) 1)

private theorem frequency_entry (r : (ZMod p)ˣ) (z w : ZMod p) :
    frequencyMatrix r z w = (p : ℂ)⁻¹ * ZMod.stdAddChar ((r : ZMod p) * (z - w)) := by
  rw [frequencyMatrix, unitaryChannel_map, ← fourierBasis_pair]
  let U : Matrix (ZMod p) (ZMod p) ℂ := fourierBasis p
  change (Uᴴ * Matrix.single (r : ZMod p) (r : ZMod p) (1 : ℂ) * (Uᴴ)ᴴ) z w =
    U r w * star (U r z)
  rw [Matrix.conjTranspose_conjTranspose, mul_comm (U r w)]
  simp [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, ite_and]

private theorem frequency_read (r : (ZMod p)ˣ) :
    (unitaryChannel (fourierBasis p)).map (frequencyMatrix r) =
      Matrix.single (r : ZMod p) (r : ZMod p) 1 := by
  let U : Matrix (ZMod p) (ZMod p) ℂ := fourierBasis p
  let X := Matrix.single (r : ZMod p) (r : ZMod p) (1 : ℂ)
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self (fourierBasis p)
  rw [frequencyMatrix, unitaryChannel_map, unitaryChannel_map]
  change U * (Uᴴ * X * (Uᴴ)ᴴ) * Uᴴ = X
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,
    hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

variable {d o κ η : Type} [Fintype d] [DecidableEq d] [Fintype o] [Fintype κ] [Fintype η]

private theorem select_one (P : KrausChannel (ZMod p × d) o κ)
    (T : (ZMod p)ˣ → KrausChannel d o η)
    (hP : ∀ z z' i i' a b, P.map (Matrix.single (z,i) (z',i') 1) a b =
      ∑ s : (ZMod p)ˣ, ((p : ℂ)⁻¹ * (ZMod.stdAddChar ((s : ZMod p)*(z'-z)) +
        (Fintype.card (ZMod p)ˣ : ℂ)⁻¹)) * (T s).map (Matrix.single i i' 1) a b)
    (r : (ZMod p)ˣ) (X : Matrix d d ℂ) :
    P.map (frequencyMatrix r ⊗ₖ X) = (T r).map X := by
  obtain ⟨S, _, _, hs⟩ := label_retraction (splitZero p)
  let F := unitaryChannel (fourierBasis p)
  let A := S.comp F
  let I := (identity : KrausChannel d d Unit)
  have phase (z w t : ZMod p) : F.map (Matrix.single z w 1) t t =
      (p : ℂ)⁻¹ * ZMod.stdAddChar (t*(w-z)) := by
    rw [show F = unitaryChannel (fourierBasis p) from rfl, unitaryChannel_map, ← fourierBasis_pair]
    simp [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, ite_and]
  have diag (z w : ZMod p) (s : (ZMod p)ˣ) :
      A.map (Matrix.single z w 1) s s =
        (p : ℂ)⁻¹ * (ZMod.stdAddChar ((s : ZMod p)*(w-z)) + (Fintype.card (ZMod p)ˣ : ℂ)⁻¹) := by
    unfold A
    rw [KrausChannel.comp_map, hs, phase, phase]
    simp [splitZero, mul_add]
  have chosen (s : (ZMod p)ˣ) :
      A.map (frequencyMatrix r) s s = if s = r then 1 else 0 := by
    unfold A F
    rw [KrausChannel.comp_map, frequency_read, hs]
    simp [splitZero, Matrix.single, r.ne_zero, Units.val_inj, eq_comm]
  have hh : P.map = ((controlled T).comp (A.tensor I)).map := by
    apply map_eq_of_matrix_units
    rintro ⟨z,i⟩ ⟨w,j⟩
    ext a b : 1
    unfold I
    rw [hP, control_choi_entry]
    simp only [diag]
  rw [hh, KrausChannel.comp_map, tensor_map, controlled_map]
  simp only [selector_tensor, chosen, KrausChannel.map_smul]
  simp [I]

variable {u ν θ : Type} [Fintype u] [Fintype ν] [Fintype θ]

private theorem select_tensor (P : KrausChannel (ZMod p × d) o κ)
    (Q : KrausChannel (ZMod p × d) u ν) (T : KrausChannel d o η) (S : KrausChannel d u θ)
    (B : Matrix (ZMod p) (ZMod p) ℂ)
    (hP : ∀ X, P.map (B ⊗ₖ X) = T.map X) (hQ : ∀ X, Q.map (B ⊗ₖ X) = S.map X)
    (X : Matrix (d × d) (d × d) ℂ) :
    (P.tensor Q).map (Matrix.of fun i j =>
      B i.1.1 j.1.1 * B i.2.1 j.2.1 * X (i.1.2,i.2.2) (j.1.2,j.2.2)) =
      (T.tensor S).map X := by
  let pack (Y : Matrix (d × d) (d × d) ℂ) :
      Matrix ((ZMod p × d) × (ZMod p × d)) ((ZMod p × d) × (ZMod p × d)) ℂ :=
    Matrix.of fun i j => B i.1.1 j.1.1 * B i.2.1 j.2.1 * Y (i.1.2,i.2.2) (j.1.2,j.2.2)
  change (P.tensor Q).map (pack X) = (T.tensor S).map X
  have pair (Y Z : Matrix d d ℂ) :
      pack (Y ⊗ₖ Z) = (B ⊗ₖ Y) ⊗ₖ (B ⊗ₖ Z) := by
    ext ⟨⟨z,i⟩,⟨w,j⟩⟩ ⟨⟨z',i'⟩,⟨w',j'⟩⟩ : 1
    simp only [pack, Matrix.of_apply, Matrix.kronecker_apply]
    exact mul_mul_mul_comm _ _ _ _
  induction X using Matrix.induction_on' with
  | h_zero =>
    have hz : pack 0 = 0 := by ext; simp [pack]
    rw [hz, KrausChannel.map_zero, KrausChannel.map_zero]
  | h_add X Y hx hy =>
    have h : pack (X + Y) = pack X + pack Y := by ext; simp [pack, mul_add]
    rw [h, KrausChannel.map_add, KrausChannel.map_add, hx, hy]
  | h_std_basis i j c =>
    obtain ⟨x,y⟩ := i
    obtain ⟨x',y'⟩ := j
    rw [← mul_one c, ← Matrix.single_kronecker_single, pair, tensor_map, tensor_map, hP, hQ]

theorem frequency_select [DecidableEq o] [DecidableEq u]
    (P : KrausChannel (ZMod p × d) o κ) (Q : KrausChannel (ZMod p × d) u ν)
    (T : (ZMod p)ˣ → KrausChannel d o η) (S : (ZMod p)ˣ → KrausChannel d u θ)
    (hP : ∀ z z' i i' a b, P.map (Matrix.single (z,i) (z',i') 1) a b =
      ∑ s : (ZMod p)ˣ, ((p : ℂ)⁻¹ * (ZMod.stdAddChar ((s : ZMod p)*(z'-z)) +
        (Fintype.card (ZMod p)ˣ : ℂ)⁻¹)) * (T s).map (Matrix.single i i' 1) a b)
    (hQ : ∀ w w' j j' a b, Q.map (Matrix.single (w,j) (w',j') 1) a b =
      ∑ s : (ZMod p)ˣ, ((p : ℂ)⁻¹ * (ZMod.stdAddChar ((s : ZMod p)*(w'-w)) +
        (Fintype.card (ZMod p)ˣ : ℂ)⁻¹)) * (S s).map (Matrix.single j j' 1) a b)
    (r : (ZMod p)ˣ) (τ : DensityMatrix (d × d))
    (ρ : DensityMatrix ((ZMod p × d) × (ZMod p × d)))
    (hρ : ∀ z w z' w' i j i' j', ρ.matrix ((z,i),(w,j)) ((z',i'),(w',j')) =
      ((p : ℂ)⁻¹ * ZMod.stdAddChar ((r : ZMod p)*(z-z'))) *
      ((p : ℂ)⁻¹ * ZMod.stdAddChar ((r : ZMod p)*(w-w'))) * τ.matrix (i,j) (i',j')) :
    (P.tensor Q).output ρ = ((T r).tensor (S r)).output τ := by
  apply DensityMatrix.ext
  rw [KrausChannel.output_matrix, KrausChannel.output_matrix,
    ← select_tensor P Q (T r) (S r) (frequencyMatrix r) (select_one P T hP r)
      (select_one Q S hQ r)]
  apply congrArg (P.tensor Q).map
  ext ⟨⟨z,i⟩,⟨w,j⟩⟩ ⟨⟨z',i'⟩,⟨w',j'⟩⟩ : 1
  rw [hρ, Matrix.of_apply, frequency_entry, frequency_entry]

end Delayed.Proof

end

section

/- Delayed.Proof.PairBuffer -/
/-!
# Passing the finite tests with strict margins

The two signed targets are reduced by one bit. Running the construction
with gain g+c+1 pays for that change and for a loss of c bits in the
rank test. The resulting size bound remains uniform in the request.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal
namespace Delayed.Proof

variable {ι ο κ μ ν η : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem pair_buffer (P : KrausChannel ι ο κ) (Q : KrausChannel μ ν η)
    (C K N g Δ m p e c : ℕ) (U V : ℝ) (β : ℝ≥0)
    (hN : 0 < N) (hg : 0 < g) (hΔ : 0 < Δ) (hp : 0 < p) (h₂ : β ≤ 2)
    (hw : 16*(p:ℝ)*(((g+c+1:ℕ):ℝ)+(e:ℝ))*((N:ℝ)+Δ)/Δ ≤ (m:ℝ))
    (hK : m*Δ ≤ K*(g+c+1)*(N+Δ))
    (hι : Fintype.card ι ≤ 2^(C*m)) (hμ : Fintype.card μ ≤ 2^(C*m))
    (hο : Fintype.card ο ≤ 2^(C*m)) (hν : Fintype.card ν ≤ 2^(C*m))
    (hU : |U| ≤ (C : ℝ)*m) (hV : |V| ≤ (C : ℝ)*m)
    (hP : ∀ i j x y, P.map (Matrix.single i j 1) x y ∈ rationalEntries)
    (hQ : ∀ i j x y, Q.map (Matrix.single i j 1) x y ∈ rationalEntries)
    (hpure : ∀ n : ℕ, 0 < n → ∀ ρ,
      n * (U + (m:ℝ) / (2*p)) ≤ renyiBits β ((tensorChain (fun _ => P) n).output ρ))
    (hmixed : ∀ i j : ℕ, 0 < i+j → ∀ ρ, i*U + j*V - ((i : ℝ) + j)*e ≤
      renyiBits 2 (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) j)).output ρ))
    (hrank : ∃ ρ : DensityMatrix (ι × μ), (∀ i j, ρ.matrix i j ∈ rationalEntries) ∧
      renyiBits 0 ((P.tensor Q).output ρ) ≤ U+V+c) :
    ∃ d t a b : ℕ, (5*d+4)*Δ ≤ ((25*(C+1)+54)*K*(c+2))*g*(N+Δ)^2 ∧
      PairTests P Q β N g (N+Δ-1) d t a b := by
  let L := N+Δ-1
  have hL : N+Δ = L+1 := by unfold L; omega
  have hpos : 0 < L := by omega
  have hgm := g_le_width p e (g+c+1) N Δ m hp hΔ hw
  have hm : 0 < m := by omega
  let X := branchX U m p
  let Y := branchY U V L (g+c+1) X
  let t := (max (X-1) (Y-1)).toNat
  let a := ((t:ℤ) - (X-1)).toNat
  let b := ((t:ℤ) - (Y-1)).toNat
  let d := (C+1)*m*L + max t (max a b) + 2
  obtain ⟨ha, hb, hpad⟩ := branch_padding (X-1) (Y-1)
  change (t:ℝ)-a = ((X-1:ℤ):ℝ) at ha
  change (t:ℝ)-b = ((Y-1:ℤ):ℝ) at hb
  have hdim : 2^(C*m) ≤ (2:ℕ)^((C+1)*m) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨hi, ht, hv, hw'⟩ := branch_size ((C+1)*m) L t a b _ _ _ _ hpos
    (hι.trans hdim) (hμ.trans hdim) (hο.trans hdim) (hν.trans hdim)
  refine ⟨d,t,a,b,?_,hi,ht,hv,hw',hP,hQ,?_,?_⟩
  · have pad : max t (max a b) ≤ (4*(C+1)+8)*m*(L+1) :=
      (hpad.trans (buffered_target_size U V L g c m p C hp hm hgm hU hV)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have cost := total_size (C+1) K m N (g+c+1) Δ L t a b 0 (5*d+4)
      hN (by omega) hΔ hm hL hK pad (by simp [d])
    rw [Nat.mul_zero, Nat.zero_add] at cost
    refine cost.trans ?_
    rw [Nat.mul_assoc ((25*(C+1)+54)*K) (c+2) g]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (by rw [Nat.add_mul]
          have := Nat.le_mul_of_pos_right c hg
          omega))
  · intro i j hij pos
    have hlen : (N:ℝ)+Δ = (L:ℝ)+1 := by exact_mod_cast hL
    rw [hlen] at hw
    rw [ha, hb, Int.cast_sub, Int.cast_sub, Int.cast_one]
    exact buffered_short_counts P Q U V (c := c) (Nat.cast_pos.mpr hp)
      (Nat.cast_nonneg _) hg hΔ hpos hw h₂ hpure hmixed (by omega) pos
  · obtain ⟨ρ, hr, hrank'⟩ := hrank
    refine ⟨ρ, hr, ?_⟩
    rw [ha, hb, Int.cast_sub, Int.cast_sub, Int.cast_one]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hrank' (Nat.cast_nonneg L)) _).trans
      (buffered_long_bound U V X g c L)

end Delayed.Proof

end

section

/- Delayed.Proof.PairRelabel -/
/-!
# Numbering the input and output registers of a tested pair

The short test pulls arbitrary joint states back along the input
equivalence. The long test pushes its rational witness forward.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

def chainRelabel {ι ι' : Type} (e : ι ≃ ι') : (n : ℕ) →
    TensorChainIndex ι n ≃ TensorChainIndex ι' n
  | 0 => Equiv.refl PUnit
  | n + 1 => (chainRelabel e n).prodCongr e

variable {ι ο κ ι' ο' : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype ο']

theorem chain_relabel [DecidableEq ο] [DecidableEq ο']
    (P : KrausChannel ι ο κ) (ei : ι ≃ ι') (eo : ο ≃ ο') (n : ℕ) :
    tensorChain (fun _ => P.reindex ei eo) n =
      (tensorChain (fun _ => P) n).reindex (chainRelabel ei n) (chainRelabel eo n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tensorChain, ih]
    exact reindex_tensor_eq _ _ (chainRelabel ei n) (chainRelabel eo n) ei eo

theorem rational_reindex (P : KrausChannel ι ο κ) (ei : ι ≃ ι') (eo : ο ≃ ο')
    (h : ∀ i j u v, P.map (Matrix.single i j 1) u v ∈ rationalEntries)
    (i j : ι') (u v : ο') :
    (P.reindex ei eo).map (Matrix.single i j 1) u v ∈ rationalEntries := by
  have hu : Matrix.reindex ei ei (Matrix.single (ei.symm i) (ei.symm j) (1 : ℂ)) =
      Matrix.single i j 1 := by simp [Matrix.reindex_apply]
  rw [← hu, reindex_map]
  exact h _ _ _ _

variable [DecidableEq ο] [DecidableEq ο']

private theorem pullback_entropy (P : KrausChannel ι ο κ) (ei : ι ≃ ι') (eo : ο ≃ ο')
    (β : ℝ≥0) (ρ : DensityMatrix ι') :
    renyiBits β ((P.reindex ei eo).output ρ) =
      renyiBits β (P.output (ρ.reindex ei.symm)) := by
  have back : (ρ.reindex ei.symm).reindex ei = ρ :=
    DensityMatrix.ext ((Matrix.reindex ei ei).apply_symm_apply ρ.matrix)
  have out := reindex_output_eq P ei eo (ρ.reindex ei.symm)
  rw [back] at out
  rw [out, renyiBits_reindex]

variable {μ ν η μ' ν' : Type}
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype μ'] [DecidableEq μ'] [Fintype ν'] [DecidableEq ν']
  {β : ℝ≥0} {N g L d t a b : ℕ}

theorem PairTests.reindex {P : KrausChannel ι ο κ} {Q : KrausChannel μ ν η}
    (h : PairTests P Q β N g L d t a b)
    (ei : ι ≃ ι') (eo : ο ≃ ο') (em : μ ≃ μ') (en : ν ≃ ν') :
    PairTests (P.reindex ei eo) (Q.reindex em en) β N g L d t a b := by
  refine ⟨?_, h.reset, ?_, ?_, rational_reindex P ei eo h.first,
    rational_reindex Q em en h.second, ?_, ?_⟩
  · simpa only [Fintype.card_congr ei, Fintype.card_congr em] using! h.input
  · simpa only [Fintype.card_congr eo] using! h.left
  · simpa only [Fintype.card_congr en] using! h.right
  · intro i j hij hpos ρ
    rw [chain_relabel, chain_relabel, reindex_tensor_eq, pullback_entropy]
    exact h.short i j hij hpos _
  · obtain ⟨ρ, hr, hc⟩ := h.long
    refine ⟨ρ.reindex (ei.prodCongr em), fun i j => hr _ _, ?_⟩
    rw [reindex_tensor_eq, reindex_output_eq, renyiBits_reindex]
    exact hc

theorem pairTests_fin [Nonempty ι] [Nonempty μ] {v w : ℕ}
    (P : KrausChannel ι ο (Fin v)) (Q : KrausChannel μ ν (Fin w))
    (h : PairTests P Q β N g L d t a b) :
    ∃ k l o u v w : ℕ, 0 < k ∧ 0 < l ∧
      ∃ P' : KrausChannel (Fin k) (Fin o) (Fin v),
      ∃ Q' : KrausChannel (Fin l) (Fin u) (Fin w), PairTests P' Q' β N g L d t a b := by
  exact ⟨Fintype.card ι, Fintype.card μ, Fintype.card ο, Fintype.card ν, v, w,
    Fintype.card_pos, Fintype.card_pos, _, _, h.reindex (Fintype.equivFin ι)
      (Fintype.equivFin ο) (Fintype.equivFin μ) (Fintype.equivFin ν)⟩

end Delayed.Proof

end

section

/- Delayed.Proof.RankMixture -/
/-!
# A rational witness obtained by averaging inputs

The output of the averaged input has rank at most the sum of the
individual output ranks. Only the entries of the average need to be
Gaussian rational.
-/

namespace Delayed.Proof

open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy Finset

variable {R d e κ : Type} [Fintype e]

private theorem rank_smul_add_le (c : ℂ) (A B : Matrix e e ℂ) :
    (c • A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (c • A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ c ⟨x, rfl⟩) ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_weighted_sum (A : R → Matrix e e ℂ) (c : R → ℂ) (s : Finset R) :
    (∑ r ∈ s, c r • A r).rank ≤ ∑ r ∈ s, (A r).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [sum_insert hr, sum_insert hr]
    exact (rank_smul_add_le _ _ _).trans (Nat.add_le_add_left ih _)

variable [Fintype R] [Nonempty R] [Fintype d] [DecidableEq d] [DecidableEq e] [Fintype κ]

theorem rank_mixture (T : KrausChannel d e κ) (ρ : R → DensityMatrix d) {B : ℝ}
    (hb : ∀ r, renyiBits 0 (T.output (ρ r)) ≤ B)
    (hq : ∀ i j, (∑ r : R, (Fintype.card R : ℂ)⁻¹ • (ρ r).matrix) i j ∈ rationalEntries) :
    ∃ σ : DensityMatrix d, (∀ i j, σ.matrix i j ∈ rationalEntries) ∧
      renyiBits 0 (T.output σ) ≤ B + Scalar.log2 (Fintype.card R) := by
  have hr : (0:ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  let w := fun _ : R => (Fintype.card R : ℝ)⁻¹
  have hs : ∑ r, w r = 1 := by simp [w, hr.ne']
  let σ := DensityMatrix.mixture w (fun _ => (inv_pos.mpr hr).le) hs ρ
  refine ⟨σ, ?_, ?_⟩
  · simpa only [σ, DensityMatrix.mixture_matrix, w, Complex.ofReal_inv, Complex.ofReal_natCast]
      using hq
  let A := fun r => (T.output (ρ r)).matrix
  have hm : (T.output σ).matrix = ∑ r, (w r : ℂ) • A r := by
    change T.linearMap (∑ r, (w r : ℂ) • (ρ r).matrix) =
      ∑ r, (w r : ℂ) • T.linearMap (ρ r).matrix
    simp only [map_sum, map_smul]
  obtain ⟨r, _, hmax⟩ := exists_max_image univ (fun r => (A r).rank) univ_nonempty
  have hdim : (T.output σ).matrix.rank ≤ (A r).rank * Fintype.card R := by
    rw [hm]
    refine (rank_weighted_sum A (fun r => (w r : ℂ)) univ).trans ?_
    exact (sum_le_sum hmax).trans_eq (by simp [Nat.mul_comm])
  have hσ : (0:ℝ) < (T.output σ).matrix.rank := Nat.cast_pos.mpr (density_rank_pos _)
  have ha : (0:ℝ) < (A r).rank := Nat.cast_pos.mpr (density_rank_pos (T.output (ρ r)))
  have hlog := Real.log_le_log hσ (Nat.cast_le.mpr hdim)
  rw [Nat.cast_mul, Real.log_mul ha.ne' hr.ne'] at hlog
  have hl := div_le_div_of_nonneg_right hlog Scalar.log_two_pos.le
  rw [add_div] at hl
  rw [renyiBits_zero]
  apply hl.trans
  exact add_le_add_left (by simpa only [renyiBits_zero, Scalar.log2, A] using! hb r) _

end Delayed.Proof

end

section

/- Delayed.Proof.RationalBell -/
/-!
# Bell inputs with a common Fourier label

Both control registers carry the same nonzero frequency. Averaging
over that frequency gives a complete character sum in each matrix
entry, so the average has rational entries.
-/

open Nonadditivity Nonadditivity.Entropy

namespace Delayed.Proof

variable (p : ℕ) [Fact p.Prime]

private noncomputable def fourierInput (r : ZMod p) : DensityMatrix (ZMod p) :=
  Channels.pureState (fun z => star ((fourierBasis p).val r z))
    (EntropyMixtures.unitaryWeights_col_sum (star (fourierBasis p)) r)

private theorem fourierInput_entry (r z w : ZMod p) :
    (fourierInput p r).matrix z w = (p : ℂ)⁻¹ * ZMod.stdAddChar (r * (z - w)) := by
  change star ((fourierBasis p).val r z) * star (star ((fourierBasis p).val r w)) = _
  rw [star_star, mul_comm, fourierBasis_pair]

variable (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]

/-- Insert the two control registers in front of their respective data registers. -/
noncomputable def fourierBell (r : (ZMod p)ˣ) :
    DensityMatrix ((ZMod p × d) × (ZMod p × d)) :=
  (((fourierInput p r).tensor (fourierInput p r)).tensor BellOutput.bellState).reindex
    (Equiv.prodProdProdComm (ZMod p) (ZMod p) d d)

theorem fourierBell_entry (r : (ZMod p)ˣ) (z w z' w' : ZMod p) (i j i' j' : d) :
    (fourierBell p d r).matrix ((z,i),(w,j)) ((z',i'),(w',j')) =
      ((p : ℂ)⁻¹ * ZMod.stdAddChar ((r : ZMod p) * (z - z'))) *
      ((p : ℂ)⁻¹ * ZMod.stdAddChar ((r : ZMod p) * (w - w'))) *
      BellOutput.bellState.matrix (i,j) (i',j') := by
  change (fourierInput p r).matrix z z' * (fourierInput p r).matrix w w' *
    BellOutput.bellState.matrix (i,j) (i',j') = _
  rw [fourierInput_entry, fourierInput_entry]

private theorem rational_card_inv (n : ℕ) : (n : ℂ)⁻¹ ∈ rationalEntries := by
  simpa using! rationalEntries.algebraMap_mem (n : ℚ)⁻¹

private theorem bell_entry_mem (i j i' j' : d) :
    BellOutput.bellState.matrix (i,j) (i',j') ∈ rationalEntries := by
  have h : (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ) *
      (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ) ∈ rationalEntries := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simpa using! rational_card_inv (Fintype.card d)
  simp only [BellOutput.bellState_matrix, Matrix.vecMulVec_apply, Pi.star_apply,
    BellOutput.normalizedBellVector, Pi.smul_apply, smul_eq_mul, bellVector]
  split_ifs <;> simp only [mul_one, mul_zero, star_zero, zero_mul, Complex.star_def,
    Complex.conj_ofReal] <;> first | exact h | exact rationalEntries.zero_mem

theorem rationalBell_entry (x y : (ZMod p × d) × (ZMod p × d)) :
    (∑ r : (ZMod p)ˣ, (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ • (fourierBell p d r).matrix) x y ∈
      rationalEntries := by
  rcases x with ⟨⟨z,i⟩,w,j⟩
  rcases y with ⟨⟨z',i'⟩,w',j'⟩
  let c := (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ * (p : ℂ)⁻¹ * (p : ℂ)⁻¹ *
    BellOutput.bellState.matrix (i,j) (i',j')
  have hc : c ∈ rationalEntries :=
    rationalEntries.mul_mem (rationalEntries.mul_mem
      (rationalEntries.mul_mem (rational_card_inv _) (rational_card_inv _))
      (rational_card_inv _)) (bell_entry_mem d i j i' j')
  have term (r : (ZMod p)ˣ) :
      (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ * (fourierBell p d r).matrix ((z,i),(w,j)) ((z',i'),(w',j')) =
        c * ZMod.stdAddChar ((r : ZMod p) * ((z - z') + (w - w'))) := by
    rw [fourierBell_entry, mul_add (r : ZMod p), AddChar.map_add_eq_mul]
    unfold c
    ring
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, term, ← Finset.mul_sum, sum_unit_character]
  apply rationalEntries.mul_mem hc
  split
  · exact rationalEntries.sub_mem (rationalEntries.natCast_mem _) rationalEntries.one_mem
  · exact rationalEntries.neg_mem rationalEntries.one_mem

end Delayed.Proof

end

section

/- Delayed.Proof.WordTests -/
/-!
# Passing entropy tests from label words to channels

A sender can select a prescribed pair of labels. To compare ranks it
suffices to apply the two single-use tests at the actual minimum of
the extended pair.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {ζ ι ο κ A ξ : Type}
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ξ]
  (E : KrausChannel A ο ξ) (T : ζ → KrausChannel ι ο κ)
  (he : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) (α : ℝ≥0) (s : ℝ),
    (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) ↔
      ∀ z ρ, s ≤ renyiBits α (((T z).tensor H).output ρ))

include he

theorem word_test (i : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((tensorChain (fun _ => E) i).output ρ)) ↔
      ∀ f ρ, s ≤ renyiBits α ((wordChannel T i f).output ρ) := by
  simpa only [tensor_bound_one] using!
    word_bound E T α s (fun H => he H α s) i (identity : KrausChannel Unit Unit Unit)

variable {ω μ ν η B ψ : Type}
  [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype ψ]
  (F : KrausChannel B ν ψ) (S : ω → KrausChannel μ ν η)
  (hf : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) (α : ℝ≥0) (s : ℝ),
    (∀ ρ, s ≤ renyiBits α ((F.tensor H).output ρ)) ↔
      ∀ z ρ, s ≤ renyiBits α (((S z).tensor H).output ρ))

include hf

theorem word_pair_test (i j : ℕ) (α : ℝ≥0) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => E) i).tensor
      (tensorChain (fun _ => F) j)).output ρ)) ↔
      ∀ f g ρ, s ≤ renyiBits α (((wordChannel T i f).tensor (wordChannel S j g)).output ρ) := by
  refine (word_bound E T α s (fun H => he H α s) i _).trans ?_
  apply forall_congr'
  intro f
  refine (tensor_bound_comm _ _ α s).trans ?_
  refine (word_bound F S α s (fun H => hf H α s) j _).trans ?_
  exact forall_congr' fun g => tensor_bound_comm (wordChannel S j g) (wordChannel T i f) α s

omit [Nonempty μ] in
theorem selected_rank (z : ζ) (w : ω) (ρ : DensityMatrix (ι × μ)) :
    ∃ σ, renyiBits 0 ((E.tensor F).output σ) ≤ renyiBits 0 (((T z).tensor (S w)).output ρ) := by
  obtain ⟨σ, hσ⟩ := least_rank_output (E.tensor F)
  let s := renyiBits 0 ((E.tensor F).output σ)
  have hz := (he F 0 s).mp hσ z
  have hw := (hf (T z) 0 s).mp ((tensor_bound_comm (T z) F 0 s).mp hz) w
  exact ⟨σ, (tensor_bound_comm (S w) (T z) 0 s).mp hw ρ⟩

end Delayed.Proof

end

section

/- Delayed.Proof.RationalPair -/
/-!
# Rational channels from families of phase rotations

A lower bound must hold for every word of rotations. A rank upper
bound needs just one pair of labels. Each input dimension grows by p
and the output dimensions stay fixed.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {p : ℕ} [Fact p.Prime] {ι ο κ μ ν η : Type}
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem rational_pair (T : (ZMod p)ˣ → KrausChannel ι ο κ)
    (S : (ZMod p)ˣ → KrausChannel μ ν η)
    (ht : ∀ i j a b, ∃ c : ZMod p → ℂ, (∀ k, c k ∈ rationalEntries) ∧
      ∀ r, (T r).map (Matrix.single i j 1) a b =
        ∑ k, c k * ZMod.stdAddChar ((r : ZMod p)*k))
    (hs : ∀ i j a b, ∃ c : ZMod p → ℂ, (∀ k, c k ∈ rationalEntries) ∧
      ∀ r, (S r).map (Matrix.single i j 1) a b =
        ∑ k, c k * ZMod.stdAddChar ((r : ZMod p)*k)) :
    ∃ (n m : ℕ) (P : KrausChannel (ZMod p × ι) ο (Fin n))
      (Q : KrausChannel (ZMod p × μ) ν (Fin m)),
      (∀ i j a b, P.map (Matrix.single i j 1) a b ∈ rationalEntries) ∧
      (∀ i j a b, Q.map (Matrix.single i j 1) a b ∈ rationalEntries) ∧
      FourierEntries P T ∧ FourierEntries Q S ∧
      (∀ (i : ℕ) (α : ℝ≥0) (s : ℝ),
        (∀ ρ, s ≤ renyiBits α ((tensorChain (fun _ => P) i).output ρ)) ↔
        ∀ f ρ, s ≤ renyiBits α ((wordChannel T i f).output ρ)) ∧
      (∀ (i j : ℕ) (α : ℝ≥0) (s : ℝ),
        (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => P) i).tensor
          (tensorChain (fun _ => Q) j)).output ρ)) ↔
        ∀ f g ρ, s ≤ renyiBits α (((wordChannel T i f).tensor (wordChannel S j g)).output ρ)) ∧
      ∀ z w ρ, ∃ σ, renyiBits 0 ((P.tensor Q).output σ) ≤
        renyiBits 0 (((T z).tensor (S w)).output ρ) := by
  obtain ⟨n, P, hp, cp, hP⟩ := fourier_control T ht
  obtain ⟨m, Q, hq, cq, hQ⟩ := fourier_control S hs
  have eP {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) (α : ℝ≥0) (s : ℝ) :
      (∀ ρ, s ≤ renyiBits α ((P.tensor H).output ρ)) ↔
      ∀ z ρ, s ≤ renyiBits α (((T z).tensor H).output ρ) :=
    (hP H α s).trans (controlled_side_bound T H α s)
  have eQ {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) (α : ℝ≥0) (s : ℝ) :
      (∀ ρ, s ≤ renyiBits α ((Q.tensor H).output ρ)) ↔
      ∀ z ρ, s ≤ renyiBits α (((S z).tensor H).output ρ) :=
    (hQ H α s).trans (controlled_side_bound S H α s)
  exact ⟨n, m, P, Q, hp, hq, cp, cq, word_test P T eP, word_pair_test P T eP Q S eQ,
    selected_rank P T eP Q S eQ⟩

end Delayed.Proof

end

section

/- Delayed.Proof.WeylPair -/
/-!
# Rational realization of the two flagged Weyl families

The construction uses one splitting for all scalar multiples of the
form. All entropy lower bounds reduce to words of displacements for
these forms. For the paired upper bound a single choice of labels
and the Bell input suffice. Averaging correlated Fourier labels also
supplies a rational input at a fixed additive cost in log rank.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy Nonadditivity.CoreTensor
open scoped NNReal

namespace Delayed.Proof

variable {p m : ℕ} [Fact p.Prime]

theorem weyl_pair (a b q : ℕ) (ha : 0 < a) (hq : 0 < q) (A : ℝ)
    (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (halt : B.IsAlt)
    (hn : B.Nondegenerate) (h₂ : (2 : ZMod p) ≠ 0) :
    ∃ (X : ∀ r : (ZMod p)ˣ, CoreTensor.Representation ((r : ZMod p) • B) (Fin (p ^ (m / 2))))
      (k l : ℕ)
      (P : KrausChannel (ZMod p × (Fin (p ^ (m / 2))))
        ((Fin m → Fin (a*p) ⊕ Fin (b*q)) × (Fin (p ^ (m / 2)))) (Fin k))
      (Q : KrausChannel (ZMod p × (Fin (p ^ (m / 2))))
        ((Fin m → (ZMod p)ˣ) × (Fin (p ^ (m / 2)))) (Fin l)),
      let U := scaledPhase B halt hn X
      let S := fun r => splitMask p a b q ha hq (U r)
      let T := fun r => Dilation.partner hq (U r)
      letI : DecidableEq (Fin m → Fin (a*p) ⊕ Fin (b*q)) := inferInstance
      letI : DecidableEq (Fin m → (ZMod p)ˣ) := inferInstance
      (∀ i j x y, P.map (Matrix.single i j 1) x y ∈ rationalEntries) ∧
      (∀ i j x y, Q.map (Matrix.single i j 1) x y ∈ rationalEntries) ∧
      (∀ (i : ℕ) (α : ℝ≥0) (s : ℝ),
        (∀ ρ, s ≤ renyiBits α ((tensorChain (fun _ => P) i).output ρ)) ↔
        ∀ f ρ, s ≤ renyiBits α ((wordChannel S i f).output ρ)) ∧
      (∀ (i j : ℕ) (α : ℝ≥0) (s : ℝ),
        (∀ ρ, s ≤ renyiBits α (((tensorChain (fun _ => P) i).tensor
          (tensorChain (fun _ => Q) j)).output ρ)) ↔
        ∀ f g ρ, s ≤ renyiBits α (((wordChannel S i f).tensor (wordChannel T j g)).output ρ)) ∧
      (∃ σ : DensityMatrix ((ZMod p × Fin (p^(m/2))) × (ZMod p × Fin (p^(m/2)))),
        (∀ i j, σ.matrix i j ∈ rationalEntries) ∧
        renyiBits 0 ((P.tensor Q).output σ) ≤ m * maskTarget p a b q A +
          m * partnerTarget p A + Scalar.log2 (Fintype.card (ZMod p)ˣ)) ∧
      ∃ ρ, renyiBits 0 ((P.tensor Q).output ρ) ≤
        m * maskTarget p a b q A + m * partnerTarget p A := by
  obtain ⟨X, φ, active, h⟩ := exists_scaled_phase B halt hn h₂
  let U := scaledPhase B halt hn X
  obtain ⟨k, l, P, Q, hP, hQ, cp, cq, hs, ht, _⟩ := rational_pair
    (fun r => splitMask p a b q ha hq (U r)) (fun r => Dilation.partner hq (U r))
    (split_phase_expansion a b q ha hq U φ active h)
    (partner_phase_expansion hq U φ active h)
  let d := Fin (p ^ (m / 2))
  have rank (r : (ZMod p)ˣ) : renyiBits 0 ((P.tensor Q).output (fourierBell p d r)) ≤
      m * maskTarget p a b q A + m * partnerTarget p A := by
    rw [frequency_select P Q _ _ cp cq r BellOutput.bellState _ (fourierBell_entry p d r)]
    have hz : (U r 0 : Matrix d d ℂ) = 1 := by
      unfold U
      rw [scaledPhase_zero]
      rfl
    exact mask_rank a b q ha hq A (U r)
      (fun y z => ZMod.stdAddChar (((r : ZMod p) • B)
        (-DualMask.dual B hn y) (-DualMask.dual B hn z) / 2))
      hz (scaledPhase_mul B halt hn X r) (scaledPhase_adjoint B halt hn X r)
  exact ⟨X, k, l, P, Q, hP, hQ, hs, ht,
    rank_mixture (P.tensor Q) (fourierBell p d) rank (rationalBell_entry p d),
    _, rank 1⟩

end Delayed.Proof

end


