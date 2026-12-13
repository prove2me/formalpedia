-- Prove2me | Definitions.hex_d1.hex_a0.Def_DVRecord
-- name    : DVRecord
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:43:11.818+00:00
-- url     : https://prove2.me/theorems/d1a03da8-47f3-5380-9356-49ab76cef4dc
-- title:
--   Fourier records of displacement tests
-- statement:
--   A shift test is evaluated on the retained Fourier coordinates. The classical record and conditional memory determine the mass of a test, with bounds for resolving a single axis or a block of axes.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.Flagged, CapacityGap.RecordEntropy, CapacityGap.ShiftTests, CapacityGap.FourierRecord.

import Definitions.hex_70.hex_7d.Def_DVCollision
import Definitions.hex_51.hex_fd.Def_DVForms
import Definitions.hex_17.hex_3c.Def_DVFourier
import Definitions.hex_b8.hex_e7.Def_DVLaw
import Definitions.hex_1e.hex_83.Def_DVQuantum
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ZMod.Basic

section

/- CapacityGap.Flagged -/
noncomputable section

open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace Nonadditivity.Flagged

open Channels

variable {d F K : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]

omit [DecidableEq d] in
/-- Local unitary displacements transform a Bell amplitude by left and right
matrix multiplication. This identity also holds for arbitrary linear maps. -/
theorem bell_displacement (Y Z A : Matrix d d ℂ) :
    (Y ⊗ₖ (Z.map (starRingEnd ℂ))) *ᵥ bellAmplitude A =
      bellAmplitude (Y * A * Zᴴ) := by
  ext ⟨i,j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.map_apply, bellAmplitude, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change Y i l * star (Z j k) * A l k = Y i l * A l k * star (Z j k)
  ring

omit [DecidableEq d] in
/-- In a Weyl family with projective addition and adjoint symmetry, the
displaced Bell label is `a + y - z`. The explicit multiplier records the two
phases in the projective Weyl product. -/
theorem weyl_bell_displacement {G : Type*} [AddCommGroup G]
    (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (a y z : G) :
    ((W y) ⊗ₖ ((W z).map (starRingEnd ℂ))) *ᵥ bellAmplitude (W a) =
      (phase y a * phase (y + a) (-z)) • bellAmplitude (W (a + y - z)) := by
  rw [bell_displacement, hadj, hadd, Matrix.smul_mul, hadd, smul_smul]
  rw [add_comm a y, sub_eq_add_neg]
  rfl

section Manuscript

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Manuscript

end Nonadditivity.Flagged

end
end

section

/- CapacityGap.RecordEntropy -/
noncomputable section
namespace Nonadditivity.RecordEntropy
open QIT
variable {I W A B : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem marginal_holevo (E : QIT.Ensemble I (A × B)) :
    E.marginalBipartiteB.holevoInformation ≤ E.holevoInformation := by
  have h := QIT.State.conditionalEntropy_concave E
  simp only [QIT.State.conditionalEntropy_eq, mul_sub,Finset.sum_sub_distrib] at h
  simp only [QIT.Ensemble.holevoInformation_def, QIT.Ensemble.marginalBipartiteB_averageState,
    show E.marginalBipartiteB.probs = E.probs from rfl,
    show E.marginalBipartiteB.states = fun x => (E.states x).marginalB from rfl]
  linarith only [h]

/-- Tracing out the purifying copy bounds the observed entropy gain by the
entropy of the word distribution. Zero probabilities cause no exceptions. -/
theorem word_entropy (orbit : QIT.Ensemble I (A × B)) (coeff : QIT.Ensemble W (A × B))
    (same : orbit.averageState = coeff.averageState)
    (pure : ∀ w, (coeff.states w).vonNeumann = 0)
    (gain : ℝ) (h : gain = orbit.marginalBipartiteB.holevoInformation) :
    gain ≤ -(∑ w, QIT.xlog2 (coeff.probs w)) := by
  rw [h]
  apply (marginal_holevo orbit).trans
  have bound := QIT.Ensemble.vonNeumann_average_le_shannon_add_sum coeff
  simp only [pure, mul_zero, Finset.sum_const_zero, add_zero] at bound
  rw [QIT.Ensemble.holevoInformation_def, same]
  exact (sub_le_self _ (Finset.sum_nonneg (fun i _ => mul_nonneg (orbit.probs i).coe_nonneg
    (QIT.State.vonNeumann_nonneg _)))).trans bound

omit [DecidableEq W] in
/-- Twice the entropy of the memory bounds the information carried by any
ensemble whose two average marginals have that entropy. -/
theorem memory_upper (E : QIT.Ensemble W (A × B)) (S : ℝ)
    (left : E.averageState.marginalA.vonNeumann = S) (right : E.averageState.marginalB.vonNeumann = S) :
    E.holevoInformation ≤ 2*S := by
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge E.averageState
    (QIT.State.terminalMeasureChannel A) (QIT.State.terminalMeasureChannel B)
  rw [QIT.State.mutualInformation_punit_punit_eq_zero] at dpi
  change 0 ≤ E.averageState.marginalA.vonNeumann + E.averageState.marginalB.vonNeumann -
    E.averageState.vonNeumann at dpi
  rw [left,right] at dpi
  rw [QIT.Ensemble.holevoInformation_def]
  have pos := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (E.probs i).coe_nonneg
    (QIT.State.vonNeumann_nonneg (E.states i)))
  linarith only [dpi,pos]

end Nonadditivity.RecordEntropy

end
end

section

/- CapacityGap.ShiftTests -/
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
namespace Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]

/-- The (unnormalized) binary test on the two copies of the memory. -/
def shiftTest (E : X → Matrix M M ℂ) (s : X) : Matrix (M × M) (M × M) ℂ :=
  ∑ x, E (x+s) ⊗ₖ ((E x).map (starRingEnd ℂ))

/-- Its matrix element on a vectorized Fourier coefficient. -/
theorem record_acceptance (C : Matrix M M ℂ) (E : X → Matrix M M ℂ)
    (hE : ∀ x, (E x).IsHermitian) (s : X) :
    (∑ i, star (Flagged.bellAmplitude C i) *
      (shiftTest E s *ᵥ Flagged.bellAmplitude C) i) =
      ∑ x, (Cᴴ * (E (x+s) * C * E x)).trace := by
  classical
  simp only [shiftTest, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Flagged.bell_displacement, (hE x).eq, Flagged.bell_overlap]

omit [Fintype V] in
/-- Trace orthogonality kills distinct word labels after inserting a spectral
projection from a fresh coordinate. No commutativity of the word algebra is needed. -/
theorem no_cross_terms [Fintype J] [AddCommGroup G] [DecidableEq G]
    (W : G → Matrix R R ℂ) (φ : G → G → ℂ)
    (hmul : ∀ a b, W a * W b = φ a b • W (a+b))
    (hadj : ∀ a, (W a)ᴴ = W (-a)) (htr : ∀ a, a ≠ 0 → (W a).trace = 0)
    (label : V → G) (axis : J → G) (separate : ∀ v w j, -label v + label w + axis j = 0 → v = w)
    (coeff : J → ℂ) (v w : V) (hv : v ≠ w) :
    ((W (label v))ᴴ * W (label w) * (∑ j, coeff j • W (axis j))).trace = 0 := by
  simp only [hadj, hmul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  have hz (j : J) : (W (-label v + label w + axis j)).trace = 0 :=
    htr _ (fun h => hv (separate _ _ j h))
  simp [hz]

omit [Fintype V] [Fintype X] in
/-- The residual Fourier contribution of two word labels and two eigenvalue windows. -/
private theorem residual_term [DecidableEq V] [DecidableEq X] [DecidableEq R]
    (W : V → unitary (Matrix R R ℂ)) (D : X → Matrix R R ℂ) (s : V → X) (r : ℂ)
    (hmove : ∀ w x, (W w : Matrix R R ℂ) * D x = D (x+s w) * W w)
    (hproj : ∀ x y, D x * D y = if x=y then D y else 0)
    (hr : ∀ x, (D x).trace = r)
    (hcross : ∀ v w x, v ≠ w → (((W v : Matrix R R ℂ)ᴴ * W w) * D x).trace = 0)
    (v w : V) (x y : X) :
    (((W v : Matrix R R ℂ)ᴴ * D x * W w) * D y).trace =
      if v=w then if x=y+s w then r else 0 else 0 := by
  have h1 : ((W v : Matrix R R ℂ)ᴴ * D x * W w) * D y =
      (W v : Matrix R R ℂ)ᴴ * (D x * D (y+s w)) * W w := by
    simp only [Matrix.mul_assoc]
    rw [hmove w y]
  rw [h1, hproj]
  by_cases hx : x=y+s w
  · rw [if_pos hx, Matrix.mul_assoc, ← hmove, ← Matrix.mul_assoc]
    by_cases h : v=w
    · subst w
      simp [hr, hx, ← Matrix.star_eq_conjTranspose]
    · simp [h, hcross _ _ _ h]
  · simp [hx]

/-- In the Fourier expansion of the square root of the enlarged state, the
quadratic trace of the local effect is the sum of its commutator-shift tests
on the two-copy memory. Here the spectral projections have ordinary trace r.
Both sides are unnormalized, so subnormalized vectors are allowed. -/
theorem shift_readout [Fintype J] [AddCommGroup G] [DecidableEq G]
    [DecidableEq R] [DecidableEq X]
    (W : G → unitary (Matrix R R ℂ)) (φ : G → G → ℂ)
    (hmul : ∀ a b, (W a : Matrix R R ℂ) * W b = φ a b • (W (a+b) : Matrix R R ℂ))
    (hadj : ∀ a, ((W a : Matrix R R ℂ))ᴴ = W (-a))
    (htr : ∀ a, a ≠ 0 → (W a : Matrix R R ℂ).trace = 0)
    (label : V → G) (axis : J → G) (separate : ∀ v w j, -label v + label w + axis j = 0 → v = w)
    (D : X → Matrix R R ℂ) (c : X → J → ℂ)
    (hD : ∀ x, D x = ∑ j, c x j • (W (axis j) : Matrix R R ℂ))
    (s : V → X) (r : ℂ)
    (hmove : ∀ w x, (W (label w) : Matrix R R ℂ) * D x = D (x+s w) * W (label w))
    (hproj : ∀ x y, D x * D y = if x=y then D y else 0)
    (hr : ∀ x, (D x).trace = r)
    (C : V → Matrix M M ℂ) (E : X → Matrix M M ℂ) (hE : ∀ x, (E x).IsHermitian) :
    let B := ∑ w, C w ⊗ₖ (W (label w) : Matrix R R ℂ)
    let P := ∑ x, E x ⊗ₖ D x
    (Bᴴ * P * B * P).trace = r * ∑ w, ∑ i, star (Flagged.bellAmplitude (C w) i) *
      (shiftTest E (s w) *ᵥ Flagged.bellAmplitude (C w)) i := by
  classical
  dsimp only
  have hcross (v w : V) (x : X) (hv : v ≠ w) :
      (((W (label v) : Matrix R R ℂ)ᴴ * W (label w)) * D x).trace = 0 := by
    rw [hD]
    exact no_cross_terms (fun a => (W a : Matrix R R ℂ)) φ hmul hadj htr label axis
      separate (c x) v w hv
  have traceTerm := residual_term (fun w => W (label w)) D s r hmove hproj hr hcross
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.trace_sum, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    traceTerm, record_acceptance _ E hE]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul, mul_comm r, Matrix.mul_assoc]

section Packing
open scoped MatrixOrder

private theorem kron_le_left {A B C : Matrix M M ℂ} (h : A ≤ B) (hc : 0 ≤ C) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  have hsub : (B-A) ⊗ₖ C = B ⊗ₖ C - A ⊗ₖ C := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [sub_mul]
  rw [Matrix.le_iff, ← hsub]
  exact (Matrix.le_iff.mp h).kronecker (Matrix.nonneg_iff_posSemidef.mp hc)

private theorem kron_le_right {A B C : Matrix M M ℂ} (h : A ≤ B) (hc : 0 ≤ C) :
    C ⊗ₖ A ≤ C ⊗ₖ B := by
  have hsub : C ⊗ₖ (B-A) = C ⊗ₖ B - C ⊗ₖ A := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [mul_sub]
  rw [Matrix.le_iff, ← hsub]
  exact (Matrix.nonneg_iff_posSemidef.mp hc).kronecker (Matrix.le_iff.mp h)

omit [Fintype M] [AddCommGroup X] in
private theorem kron_sum_left (A : X → Matrix M M ℂ) (B : Matrix M M ℂ) :
    (∑ x, A x) ⊗ₖ B = ∑ x, A x ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype M] [AddCommGroup X] in
private theorem kron_sum_right (A : Matrix M M ℂ) (B : X → Matrix M M ℂ) :
    A ⊗ₖ (∑ x, B x) = ∑ x, A ⊗ₖ B x := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [Fintype M] in
private theorem transpose_mono {A B : Matrix M M ℂ} (h : A ≤ B) : Aᵀ ≤ Bᵀ := by
  simpa only [Matrix.transpose_sub] using! (Matrix.le_iff.mp h).transpose

/-- If the original effects pack into H times the identity, each of the
new normalized tests is an effect and together they also pack into H I. -/
theorem shift_test_packing [DecidableEq M] (E : X → Matrix M M ℂ) (H : ℝ) (hH : 0 < H)
    (h0 : ∀ x, 0 ≤ E x) (h1 : ∀ x, E x ≤ 1) (hpack : (∑ x, E x) ≤ H • 1) :
    (∀ s, 0 ≤ H⁻¹ • shiftTest E s ∧ H⁻¹ • shiftTest E s ≤ 1) ∧
    (∑ s, H⁻¹ • shiftTest E s) ≤ H • 1 := by
  classical
  have hconj (x : X) : (E x).map (starRingEnd ℂ) = (E x)ᵀ := by
    ext i j : 1
    exact (Matrix.nonneg_iff_posSemidef.mp (h0 x)).isHermitian.apply j i
  have ht (x : X) : (E x)ᵀ ≤ 1 := by simpa only [Matrix.transpose_one] using! transpose_mono (h1 x)
  have hat (s : X) : (∑ x, E (x+s)) = ∑ x, E x := Equiv.sum_comp (Equiv.addRight s) E
  have hpos (s : X) : 0 ≤ shiftTest E s := by
    simp only [shiftTest, hconj]
    exact Finset.sum_nonneg fun x _ => ((Matrix.nonneg_iff_posSemidef.mp (h0 (x+s))).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (h0 x)).transpose).nonneg
  have hone (s : X) : shiftTest E s ≤ H • 1 := by
    calc
      _ = ∑ x, E (x+s) ⊗ₖ (E x)ᵀ := by simp only [shiftTest, hconj]
      _ ≤ ∑ x, E (x+s) ⊗ₖ (1 : Matrix M M ℂ) :=
        Finset.sum_le_sum (fun x _ => kron_le_right (ht x) (h0 (x+s)))
      _ = (∑ x, E x) ⊗ₖ (1 : Matrix M M ℂ) := by rw [← kron_sum_left, hat]
      _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ 1 := kron_le_left hpack Matrix.PosSemidef.one.nonneg
      _ = H • 1 := by rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  constructor
  · intro s
    exact ⟨smul_nonneg (inv_nonneg.mpr hH.le) (hpos s), by
      simpa [smul_smul, hH.ne'] using! smul_le_smul_of_nonneg_left (hone s) (inv_nonneg.mpr hH.le)⟩
  · have htsum : (∑ x, (E x)ᵀ) ≤ H • 1 := by
      simpa only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_one] using! transpose_mono hpack
    have htspos : 0 ≤ ∑ x, (E x)ᵀ := Finset.sum_nonneg fun x _ => (Matrix.nonneg_iff_posSemidef.mp (h0 x)).transpose.nonneg
    have hsum : (∑ s, shiftTest E s) = (∑ x, E x) ⊗ₖ (∑ x, (E x)ᵀ) := by
      simp only [shiftTest, hconj]
      rw [Finset.sum_comm, kron_sum_right]
      apply Finset.sum_congr rfl
      intro x _
      rw [← kron_sum_left]
      exact congrArg (· ⊗ₖ (E x)ᵀ) (Equiv.sum_comp (Equiv.addLeft x) E)
    have both : (∑ s, shiftTest E s) ≤ H • (H • (1 : Matrix (M × M) (M × M) ℂ)) := by
      rw [hsum]
      calc
        _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ (∑ x, (E x)ᵀ) := kron_le_left hpack htspos
        _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ (H • (1 : Matrix M M ℂ)) :=
          kron_le_right htsum (smul_nonneg hH.le Matrix.PosSemidef.one.nonneg)
        _ = _ := by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rw [← Finset.smul_sum]
    simpa only [smul_smul, inv_mul_cancel_left₀ hH.ne'] using!
      smul_le_smul_of_nonneg_left both (inv_nonneg.mpr hH.le)

end Packing

end Nonadditivity.ShiftTests

end
end

section

/- CapacityGap.FourierRecord -/
noncomputable section
namespace Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]

def mass {I : Type*} [Fintype I] (v : I → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem mass_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq D] [Nonempty D] in
private theorem zero_vec (v : D → ℂ) (h : mass v = 0) : v = 0 := by
  funext i
  apply Complex.normSq_eq_zero.mp
  apply le_antisymm _ (Complex.normSq_nonneg _)
  exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (v j))
    (Finset.mem_univ i)).trans_eq h

/-- Use a fixed coordinate pure state at zero mass, which makes the
normalized ket total without perturbing any weighted state. -/
def unitVec (v : D → ℂ) : D → ℂ :=
  if mass v = 0 then Pi.single (Classical.choice ‹Nonempty D›) 1
  else fun i => (((Real.sqrt (mass v))⁻¹ : ℝ):ℂ) * v i

theorem unit_norm (v : D → ℂ) : mass (unitVec v) = 1 := by
  by_cases h : mass v = 0
  · rw [unitVec, if_pos h]
    simp [mass, Pi.single_apply, apply_ite]
  · have hp := lt_of_le_of_ne (mass_nonneg v) (Ne.symm h)
    have hr : (Real.sqrt (mass v))⁻¹ * (Real.sqrt (mass v))⁻¹ * mass v = 1 := by
      field_simp [(Real.sqrt_pos.2 hp).ne']
      nlinarith only [Real.sq_sqrt hp.le]
    rw [unitVec, if_neg h]
    simpa only [mass, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum] using! hr

def ket (v : D → ℂ) : DensityMatrix D := pureState (unitVec v) (unit_norm v)

theorem ket_pure (v : D → ℂ) : (ket v).vonNeumann = 0 := pureState_entropy_zero _ _

/-- The Born weight times the normalized ket is exactly its raw rank-one
matrix, including when the coefficient vanishes. -/
theorem weighted_ket (v : D → ℂ) :
    (mass v : ℂ) • (ket v).matrix = QIT.rankOneMatrix v := by
  by_cases h : mass v = 0
  · rw [h, Complex.ofReal_zero, zero_smul, zero_vec v h]
    ext i j : 1
    simp
  have hp := lt_of_le_of_ne (mass_nonneg v) (Ne.symm h)
  have hc : mass v * ((Real.sqrt (mass v))⁻¹*(Real.sqrt (mass v))⁻¹) = 1 := by
    field_simp [(Real.sqrt_pos.2 hp).ne']
    nlinarith only [Real.sq_sqrt hp.le]
  have hc' := congrArg Complex.ofReal hc
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at hc'
  ext i j : 1
  simp only [ket, pureState, unitVec, if_neg h, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    QIT.rankOneMatrix_apply]
  linear_combination (v i * conj (v j)) * hc'

/-- The physical word ensemble with Born weights and normalized actual kets. -/
def vectorEnsemble (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) : QIT.Ensemble W D where
  probs w := ⟨mass (v w), mass_nonneg _⟩
  weights_sum := by
    apply NNReal.eq
    erw [NNReal.coe_sum]
    exact hv
  states w := FlagEntropy.toState (ket (v w))

omit [DecidableEq W] in
theorem vector_average (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) :
    (vectorEnsemble v hv).averageState.matrix = ∑ w, QIT.rankOneMatrix (v w) := by
  rw [QIT.Ensemble.averageState_matrix]
  apply Finset.sum_congr rfl
  intro w _
  change (⟨mass (v w), mass_nonneg _⟩ : ℝ≥0) • (ket (v w)).matrix = _
  exact weighted_ket _

private theorem trB_sum {R A I : Type*} [Fintype R] [Fintype I] (S : I → CMatrix (A × R)) :
    QIT.partialTraceB (∑ i, S i) = ∑ i, QIT.partialTraceB (S i) := by
  ext j k : 1
  simp only [QIT.partialTraceB, Matrix.sum_apply]
  rw [Finset.sum_comm]
private theorem trA_sum {R A I : Type*} [Fintype A] [Fintype I] (S : I → CMatrix (A × R)) :
    QIT.partialTraceA (∑ i, S i) = ∑ i, QIT.partialTraceA (S i) := by
  ext j k : 1
  simp only [QIT.partialTraceA, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq M] [Nonempty M] in
theorem partial_left (C : Matrix M M ℂ) :
    QIT.partialTraceB (QIT.rankOneMatrix (Flagged.bellAmplitude C)) = C*Cᴴ := by
  ext i j : 1
  rfl

omit [DecidableEq M] [Nonempty M] in
theorem partial_right (C : Matrix M M ℂ) :
    QIT.partialTraceA (QIT.rankOneMatrix (Flagged.bellAmplitude C)) = (Cᴴ*C)ᵀ := by
  ext i j : 1
  change (∑ k, C k i * star (C k j)) = ∑ k, star (C k j) * C k i
  simp only [mul_comm]

omit [DecidableEq M] [Nonempty M] in
theorem mass_trace (C : Matrix M M ℂ) : mass (Flagged.bellAmplitude C) = (Cᴴ * C).trace.re := by
  rw [← Flagged.bell_overlap, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm, Complex.mul_conj]

omit [DecidableEq W] [Nonempty M] in
theorem mass_sum (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (h : ∑ w, (C w)ᴴ*C w = β.matrix) :
    ∑ w, mass (Flagged.bellAmplitude (C w)) = 1 := by
  simp_rw [mass_trace]
  rw [← Complex.re_sum, ← Matrix.trace_sum, h, β.normalized, Complex.one_re]

omit [DecidableEq W] in
/-- The two average marginals of the classical Fourier word's two-copy
quantum memory are the density β and its entrywise conjugate. -/
theorem coefficient_marginals (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (hl : ∑ w, C w * (C w)ᴴ = β.matrix) (hr : ∑ w, (C w)ᴴ*C w = β.matrix) :
    let E := vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)
    E.averageState.marginalA = FlagEntropy.toState β ∧ E.averageState.marginalB = FlagEntropy.toState β.conjugate := by
  constructor
  · apply QIT.State.ext
    rw [QIT.State.marginalA_matrix, vector_average, trB_sum]
    simpa only [partial_left] using! hl
  · apply QIT.State.ext
    rw [QIT.State.marginalB_matrix, vector_average, trA_sum]
    simpa only [partial_right, ← Matrix.transpose_sum] using! congrArg Matrix.transpose hr

omit [DecidableEq W] in
/-- Actual Holevo information in nats of the normalized coefficient register
is bounded by twice the von Neumann entropy of the memory marginal. -/
theorem coefficient_information (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (hl : ∑ w, C w*(C w)ᴴ = β.matrix) (hr : ∑ w, (C w)ᴴ*C w = β.matrix) :
    (vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)).holevoInformation *
      Real.log 2 ≤ 2*β.vonNeumann := by
  let E := vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)
  obtain ⟨hA,hB⟩ := coefficient_marginals C β hl hr
  have eq : (FlagEntropy.toState β.conjugate).vonNeumann = (FlagEntropy.toState β).vonNeumann := by
    apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
    rw [FlagEntropy.toState_entropy, FlagEntropy.toState_entropy, DensityMatrix.conjugate_entropy]
  have hm := RecordEntropy.memory_upper E (FlagEntropy.toState β).vonNeumann
    (congrArg QIT.State.vonNeumann hA) ((congrArg QIT.State.vonNeumann hB).trans eq)
  simpa only [mul_assoc, FlagEntropy.toState_entropy] using! mul_le_mul_of_nonneg_right hm (Real.log_pos one_lt_two).le

open scoped Kronecker

omit [Nonempty M] in
/-- Orthogonality of the residual labels and the square-root expansion
give both physical marginal identities with ordinary memory trace. -/
theorem marginals_from_expansion {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → Matrix M M ℂ) (D : W → Matrix R R ℂ) (b : DensityMatrix (M × R))
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) =
      ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b) :
    (∑ w, C w*(C w)ᴴ) = QIT.partialTraceB b.matrix ∧
      (∑ w, (C w)ᴴ*C w) = QIT.partialTraceB b.matrix := by
  let S := ∑ w, C w ⊗ₖ D w
  let N : ℂ := Fintype.card R
  have hn : N ≠ 0 := by dsimp [N]; exact_mod_cast Fintype.card_ne_zero (α:=R)
  have rt : (Affinity.root b)ᴴ = Affinity.root b := (Affinity.root_psd b).isHermitian.eq
  have hr : ((Real.sqrt (Fintype.card R) : ℝ):ℂ)*((Real.sqrt (Fintype.card R) : ℝ):ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rfl
  have h₁ : S*Sᴴ = N • b.matrix := by
    dsimp [S]; rw [hexp, Matrix.conjTranspose_smul, rt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Affinity.root_sq, Complex.star_def, Complex.conj_ofReal, hr]
  have h₂ : Sᴴ*S = N • b.matrix := by
    dsimp [S]; rw [hexp, Matrix.conjTranspose_smul, rt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Affinity.root_sq, Complex.star_def, Complex.conj_ofReal, hr]
  have right (v w : W) : (D v*(D w)ᴴ).trace = if w=v then N else 0 := by
    rw [Matrix.trace_mul_comm, hD]
  have hk (X : CMatrix M) (Y : CMatrix R) :
      QIT.partialTraceB (Matrix.kroneckerMap (fun x y : ℂ => x*y) X Y) = Y.trace • X :=
    QIT.partialTraceB_kronecker X Y
  constructor
  · have hh := congrArg QIT.partialTraceB h₁
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
      Matrix.mul_sum, ← Matrix.mul_kronecker_mul, trB_sum, hk,
      right, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      QIT.partialTraceB_smul, ← Finset.smul_sum] at hh
    exact (smul_right_injective _ hn) hh
  · have hh := congrArg QIT.partialTraceB h₂
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
      Matrix.mul_sum, ← Matrix.mul_kronecker_mul, trB_sum, hk,
      hD, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      QIT.partialTraceB_smul, ← Finset.smul_sum] at hh
    exact (smul_right_injective _ hn) hh

omit [DecidableEq D] [Nonempty D] in
private theorem rankOne_trace (v : D → ℂ) (E : CMatrix D) :
    (QIT.rankOneMatrix v * E).trace = ∑ i, star (v i) * (E *ᵥ v) i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QIT.rankOneMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq W] in
/-- The word-weighted measurement of the normalized memory states equals
the quadratic form of the raw coefficient amplitudes. This turns the
shift-readout trace identity into an actual Born acceptance probability. -/
theorem born_average (v : W → D → ℂ) (E : W → CMatrix D) :
    (∑ w, mass (v w) * ((ket (v w)).matrix * E w).trace.re) =
      (∑ w, ∑ i, star (v w i) * (E w *ᵥ v w) i).re := by
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hh := congrArg (fun A : CMatrix D => (A * E w).trace.re) (weighted_ket (v w))
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, rankOne_trace] using hh

variable {I : Type*} [Fintype I] [Nonempty I]

private def uniform (I : Type*) [Fintype I] : ℝ≥0 := (Fintype.card I : ℝ≥0)⁻¹

private theorem uniform_normalized : ∑ _ : I, uniform I = 1 := by simp [uniform, Fintype.card_ne_zero]

private def ensembleUniform (s : I → QIT.State D) : QIT.Ensemble I D :=
  ⟨fun _ => uniform I, uniform_normalized, s⟩

omit [DecidableEq D] [Nonempty D] in
private theorem trace_rank (v : D → ℂ) : (QIT.rankOneMatrix v).trace.re = mass v := by
  simp only [Matrix.trace, Matrix.diag_apply, QIT.rankOneMatrix_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, mass]

omit [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty I] in
/-- Orthogonality of phase characters kills the cross terms of the actual
purification projectors. No independence assumptions about labels are used. -/
theorem dephase (v : W → D → ℂ) (ψ : I → D → ℂ) (χ : I → W → ℂ)
    (hψ : ∀ y i, ψ y i = ∑ w, χ y w * v w i)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    (∑ y, ((Fintype.card I : ℂ)⁻¹) • QIT.rankOneMatrix (ψ y)) = ∑ w, QIT.rankOneMatrix (v w) := by
  let c : ℂ := (Fintype.card I : ℂ)⁻¹
  ext i j : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QIT.rankOneMatrix_apply, hψ,
    star_sum, star_mul]
  have term (y : I) : c*((∑ w, χ y w*v w i)*(∑ w, star (v w j)*star (χ y w))) =
      ∑ k, ∑ l, (v k i*star (v l j))*(c*χ y k*star (χ y l)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  change (∑ y, c*((∑ w, χ y w*v w i)*(∑ w, star (v w j)*star (χ y w)))) = _
  simp_rw [term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, c, hc, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem dephased_average (v : W → D → ℂ) (ψ : I → D → ℂ) (χ : I → W → ℂ)
    (hv : ∑ w, mass (v w) = 1) (hunit : ∀ y, mass (ψ y) = 1)
    (hψ : ∀ y i, ψ y i = ∑ w, χ y w * v w i)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    (ensembleUniform (fun y => FlagEntropy.toState (ket (ψ y)))).averageState =
      (vectorEnsemble v hv).averageState := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix, vector_average, ← dephase v ψ χ hψ hc]
  apply Finset.sum_congr rfl
  intro y _
  have ht := weighted_ket (ψ y)
  rw [hunit, Complex.ofReal_one, one_smul] at ht
  change (uniform I) • (ket (ψ y)).matrix = _
  rw [ht]
  ext i j : 1
  simp [uniform, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul]

private theorem vector_entropy (v : D → ℂ) : (FlagEntropy.toState (ket v)).vonNeumann = 0 := by
  have h := FlagEntropy.toState_entropy (ket v)
  rw [ket_pure] at h
  exact (mul_eq_zero.mp h).resolve_right (Real.log_pos one_lt_two).ne'

omit [DecidableEq W] in
private theorem prob_entropy (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) :
    (-(∑ w, QIT.xlog2 ((vectorEnsemble v hv).probs w)))*Real.log 2 = shannon (fun w => mass (v w)) :=
  FlagEntropy.shannon_bits_to_nats (fun w => mass (v w))

omit [DecidableEq D] [Nonempty D] in
/-- The second subsystem of the vectorized transpose is the original
physical output, allowing the first subsystem to be traced out. -/
private theorem partial_purification (A : CMatrix D) :
    QIT.partialTraceA (QIT.rankOneMatrix (Flagged.bellAmplitude Aᵀ)) = A*Aᴴ := by
  ext i j : 1
  rfl

theorem word_gain (F : W → CMatrix D) (a : DensityMatrix D) (U : I → unitary (CMatrix D))
    (χ : I → W → ℂ)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0)
    (hF : ∀ y, (U y : CMatrix D)*Affinity.root a*(U y : CMatrix D)ᴴ = ∑ w, χ y w • F w)
    (hv : ∑ w, mass (Flagged.bellAmplitude (F w)ᵀ)=1) :
    ((KrausChannel.uniformUnitary U).output a).vonNeumann - a.vonNeumann ≤
      shannon (fun w => mass (Flagged.bellAmplitude (F w)ᵀ)) := by
  classical
  let v (w : W) := Flagged.bellAmplitude (F w)ᵀ
  let T (y : I) := (U y : CMatrix D)*Affinity.root a*(U y : CMatrix D)ᴴ
  let ψ (y : I) := Flagged.bellAmplitude (T y)ᵀ
  let s (y : I) := a.unitaryConjugate (U y)
  have hm (y : I) : T y*(T y)ᴴ = (s y).matrix := by
    have hu : (U y : CMatrix D)ᴴ*(U y : CMatrix D) = 1 := Unitary.coe_star_mul_self _
    let X := Affinity.root a
    have hx : Xᴴ = X := (Affinity.root_psd a).isHermitian.eq
    change ((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)*((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)ᴴ =
      (U y : CMatrix D)*a.matrix*(U y : CMatrix D)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hx]
    rw [show ((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)*((U y : CMatrix D)*(X*(U y : CMatrix D)ᴴ)) =
      (U y : CMatrix D)*X*((U y : CMatrix D)ᴴ*(U y : CMatrix D))*X*(U y : CMatrix D)ᴴ by noncomm_ring,
      hu, Matrix.mul_one, Matrix.mul_assoc _ X X, show X*X=a.matrix from Affinity.root_sq a]
  have hmarg (y : I) : QIT.partialTraceA (QIT.rankOneMatrix (ψ y)) = (s y).matrix :=
    (partial_purification (T y)).trans (hm y)
  have hψ (y : I) : mass (ψ y)=1 := by
    rw [← trace_rank, ← QIT.partialTraceA_trace (QIT.rankOneMatrix (ψ y)), hmarg, (s y).normalized, Complex.one_re]
  have he (y : I) (i : D×D) : ψ y i = ∑ w, χ y w*v w i := by
    change T y i.2 i.1 = _
    rw [show T y = _ from hF y, Matrix.sum_apply]
    rfl
  let orbit := ensembleUniform (fun y => FlagEntropy.toState (ket (ψ y)))
  let coeff := vectorEnsemble v hv
  have hs (y : I) : orbit.marginalBipartiteB.states y = FlagEntropy.toState (s y) := by
    apply QIT.State.ext
    change QIT.partialTraceA (ket (ψ y)).matrix = _
    have hh := weighted_ket (ψ y)
    rw [hψ, Complex.ofReal_one, one_smul] at hh
    rw [hh, hmarg]
    rfl
  let b := (KrausChannel.uniformUnitary U).output a
  have havg : orbit.marginalBipartiteB.averageState = FlagEntropy.toState b := by
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix]
    change _ = (KrausChannel.uniformUnitary U).map a.matrix
    rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    apply Finset.sum_congr rfl
    intro y _
    rw [hs]
    change (uniform I) • (s y).matrix = _
    ext i j : 1
    simp [uniform, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul, s, DensityMatrix.unitaryConjugate, Matrix.star_eq_conjTranspose]
  have hEntropy (y : I) : (orbit.marginalBipartiteB.states y).vonNeumann * Real.log 2 = a.vonNeumann := by
    rw [hs, FlagEntropy.toState_entropy, DensityMatrix.unitaryConjugate_entropy]
  have hgain : orbit.marginalBipartiteB.holevoInformation * Real.log 2 = b.vonNeumann - a.vonNeumann := by
    rw [QIT.Ensemble.holevoInformation_def, sub_mul, havg, FlagEntropy.toState_entropy, Finset.sum_mul]
    simp only [mul_assoc, hEntropy]
    rw [← Finset.sum_mul, ← NNReal.coe_sum, orbit.marginalBipartiteB.weights_sum, NNReal.coe_one, one_mul]
  have hn := RecordEntropy.word_entropy orbit coeff (dephased_average v ψ χ hv hψ he hc)
    (fun w => vector_entropy _) _ rfl
  have ht := mul_le_mul_of_nonneg_right hn (Real.log_pos one_lt_two).le
  rw [hgain] at ht
  exact ht.trans_eq (prob_entropy v hv)

private theorem mass_transpose {A : Type*} [Fintype A] (X : CMatrix A) :
    mass (Flagged.bellAmplitude Xᵀ) = mass (Flagged.bellAmplitude X) := by
  simp only [mass, Flagged.bellAmplitude, Fintype.sum_prod_type, Matrix.transpose_apply]
  rw [Finset.sum_comm]

omit [Nonempty M] [DecidableEq M] in
/-- The physical residual Fourier modes have exactly their memory
coefficient weights, with the ordinary trace convention on both factors. -/
theorem mode_mass {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : CMatrix M) (D : CMatrix R) (hD : (Dᴴ*D).trace = Fintype.card R) :
    let c : ℂ := ((Real.sqrt (Fintype.card R))⁻¹ : ℝ)
    mass (Flagged.bellAmplitude ((c • (C ⊗ₖ D))ᵀ)) = mass (Flagged.bellAmplitude C) := by
  dsimp only
  let c : ℂ := ((Real.sqrt (Fintype.card R))⁻¹ : ℝ)
  let n : ℂ := Fintype.card R
  have hN : 0 < (Fintype.card R:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : c*c*n=1 := by
    have he : (Real.sqrt (Fintype.card R))⁻¹ * (Real.sqrt (Fintype.card R))⁻¹ * (Fintype.card R:ℝ)=1 := by
      field_simp [(Real.sqrt_pos.mpr hN).ne']
      nlinarith only [Real.sq_sqrt hN.le]
    dsimp only [c,n]
    exact_mod_cast he
  rw [mass_transpose, mass_trace, mass_trace, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker, hD]
  change (star c*c*((Cᴴ*C).trace*n)).re = _
  have hc : star c=c := Complex.conj_ofReal _
  rw [hc, show c*c*((Cᴴ*C).trace*n)=(c*c*n)*(Cᴴ*C).trace by ring, hnorm, one_mul]

/-- The Holevo gain under true physical residual conjugation is bounded by
the Shannon entropy of the classical word whose weights are the memory
coefficient masses. The purifying copy, second marginal and character
averages are constructed inside the proof. -/
theorem physical_word_gain {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → CMatrix M) (D : W → CMatrix R) (b : DensityMatrix (M × R))
    (U : I → unitary (CMatrix (M×R))) (χ : I → W → ℂ)
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b)
    (hmove : ∀ y w, (U y : CMatrix (M×R))*(C w ⊗ₖ D w)*(U y : CMatrix (M×R))ᴴ =
      χ y w • (C w ⊗ₖ D w))
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    ((KrausChannel.uniformUnitary U).output b).vonNeumann - b.vonNeumann ≤
      shannon (fun w => mass (Flagged.bellAmplitude (C w))) := by
  let d₀ : ℂ := ((Real.sqrt (Fintype.card R):ℝ):ℂ)
  let F (w : W) : CMatrix (M×R) := d₀⁻¹ • (C w ⊗ₖ D w)
  have hn : d₀ ≠ 0 := by dsimp [d₀]; exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hF : Affinity.root b = ∑ w, F w := by
    dsimp [F]; rw [← Finset.smul_sum, hexp]
    change Affinity.root b = d₀⁻¹ • d₀ • Affinity.root b
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hm (y : I) : (U y : CMatrix (M×R))*Affinity.root b*(U y : CMatrix (M×R))ᴴ = ∑ w, χ y w • F w := by
    rw [hF, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    simp only [F, Matrix.mul_smul, Matrix.smul_mul, hmove, smul_comm (d₀⁻¹) (χ y w)]
  have hmass (w : W) : mass (Flagged.bellAmplitude (F w)ᵀ) = mass (Flagged.bellAmplitude (C w)) := by
    simpa only [F, d₀, Complex.ofReal_inv] using! mode_mass (C w) (D w) (by simpa using hD w w)
  have hw : ∑ w, mass (Flagged.bellAmplitude (F w)ᵀ)=1 := by
    simp_rw [hmass, mass_trace]
    rw [← Complex.re_sum, ← Matrix.trace_sum, (marginals_from_expansion C D b hD hexp).2,
      QIT.partialTraceB_trace, b.normalized, Complex.one_re]
  simpa only [hmass] using! word_gain F b U χ hc hm hw

/-- The actual memory marginal after tracing out residual coordinates. -/
def memory {R : Type*} [Fintype R] [DecidableEq R] (b : DensityMatrix (M×R)) : DensityMatrix M :=
  ⟨QIT.partialTraceB b.matrix, QIT.partialTraceB_posSemidef b.positive,
    (QIT.partialTraceB_trace b.matrix).trans b.normalized⟩

theorem memory_information_from_expansion {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → CMatrix M) (D : W → CMatrix R) (b : DensityMatrix (M×R))
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b) :
    ∃ hv : ∑ w, mass (Flagged.bellAmplitude (C w)) = 1,
      (vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) hv).holevoInformation *
        Real.log 2 ≤ 2*(memory b).vonNeumann := by
  obtain ⟨hl,hr⟩ := marginals_from_expansion C D b hD hexp
  exact ⟨mass_sum C (memory b) hr, coefficient_information C (memory b) hl hr⟩

omit [Fintype W] in
/-- Convert the ordinary finite character orthogonality into the normalization
used by the genuine ensemble average. -/
theorem normalized_characters (χ : I → W → ℂ)
    (H : ∀ v w, ∑ y, χ y v*star (χ y w) = if v=w then (Fintype.card I:ℂ) else 0) (v w : W) :
    ∑ y, ((Fintype.card I : ℂ)⁻¹*χ y v*star (χ y w)) = if v=w then 1 else 0 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, H]
  split <;> simp [Fintype.card_ne_zero]

omit [DecidableEq W] in
/-- Multiplying the normalized shift-test Born probability by H recovers
the raw Fourier quadratic form. This identity applies to each query and
to each mask with its own operators. -/
theorem normalized_shift_test {X : Type*} [Fintype X] [AddCommGroup X]
    (C : W → CMatrix M) (E : X → CMatrix M) (s : W → X) (H : ℝ) (hH : 0 < H) :
    H*(∑ w, mass (Flagged.bellAmplitude (C w)) *
      ((ket (Flagged.bellAmplitude (C w))).matrix * (H⁻¹ • ShiftTests.shiftTest E (s w))).trace.re) =
      (∑ w, ∑ i, star (Flagged.bellAmplitude (C w) i) *
        (ShiftTests.shiftTest E (s w) *ᵥ Flagged.bellAmplitude (C w)) i).re := by
  rw [← born_average (fun w => Flagged.bellAmplitude (C w)) (fun w => ShiftTests.shiftTest E (s w)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

end Nonadditivity.FourierRecord

end
end

section

/- CapacityGap.ChartRecord -/
noncomputable section
namespace Nonadditivity.ChartRecord
open QIT Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} {R M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype M] [DecidableEq M] [Nonempty M]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)

/-- The original residual conjugations acting trivially on memory. -/
def displacement (y : V) : unitary (CMatrix (M×R)) := by
  let h := Unitary.mem_iff.mp (WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero y)
  refine ⟨(1 : CMatrix M) ⊗ₖ X.W y,Unitary.mem_iff.mpr ?_⟩
  change _ᴴ * _ = 1 ∧ _ * _ᴴ = 1
  change (X.W y)ᴴ * X.W y = 1 ∧ X.W y * (X.W y)ᴴ = 1 at h
  simp [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,h.1,h.2]

def full := KrausChannel.uniformUnitary (displacement (M:=M) B X ha)

def retained (U : Submodule (ZMod p) V) :=
  KrausChannel.uniformUnitary (fun y : B.orthogonal U => displacement (M:=M) B X ha y.val)

omit [FiniteDimensional (ZMod p) V] [Nonempty M] [Nonempty R] in
theorem retained_map (U : Submodule (ZMod p) V) (a : CMatrix (M×R)) :
    (retained B X ha U).map a = ResidualTwirl.twirl B X U a := by
  simp [retained,ResidualTwirl.twirl,displacement,KrausChannel.uniformUnitary,
    KrausChannel.randomUnitary_map,Finset.smul_sum]

omit [FiniteDimensional (ZMod p) V] [Nonempty M] [Nonempty R] in
theorem full_atom (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (w : V) (C : CMatrix M) :
    (full B X ha).map (C ⊗ₖ X.W w) = if w=0 then C ⊗ₖ X.W w else 0 := by
  have H := ChartFourier.characters B hn w 0
  simp only [map_zero,AddChar.map_zero_eq_one,star_one,mul_one] at H
  simp only [full,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,displacement,
    ChartFourier.component_character B X ha h₂,smul_smul,←Finset.sum_smul,←Finset.mul_sum,H]
  split <;> simp [Fintype.card_ne_zero]

omit [Nonempty M] [Nonempty R] in
theorem map_sum {I J : Type*} [Fintype I] [Fintype J] (T : KrausChannel (M×R) (M×R) J)
      (Z : I → CMatrix (M×R)) : T.map (∑ i,Z i)=∑ i,T.map (Z i) := by
  simp only [KrausChannel.map,Matrix.mul_sum,Matrix.sum_mul]
  rw [Finset.sum_comm]

omit [Nonempty M] in
/-- Further full twirling sends every enlarged mask to the same core output. -/
theorem full_retained (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (full B X ha).output ((retained B X ha U).output a) = (full B X ha).output a := by
  apply DensityMatrix.ext
  change (full B X ha).map ((retained B X ha U).map a.matrix)=(full B X ha).map a.matrix
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd a.matrix
  rw [hC,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [retained_map,ResidualTwirl.twirl_component B X U ha hn h₂]
  split_ifs with hw
  · rfl
  · have hne : w ≠ 0 := fun h => hw (h ▸ U.zero_mem)
    rw [KrausChannel.map_zero,full_atom B X ha hn h₂,if_neg hne]

omit [Nonempty M] [FiniteDimensional (ZMod p) V] in
/-- A full residual twirl is the original memory marginal tensored with
the maximally mixed residual density, for every input. -/
theorem full_map (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (A : CMatrix (M×R)) :
    (full B X ha).map A = QIT.partialTraceB A ⊗ₖ (maximallyMixed R).matrix := by
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd A
  have hptr (D : V → CMatrix (M×R)) : QIT.partialTraceB (∑ i,D i)=∑ i,QIT.partialTraceB (D i) := by
    ext j k : 1
    simp only [QIT.partialTraceB,Matrix.sum_apply]
    rw [Finset.sum_comm]
  have hk (w : V) : QIT.partialTraceB (C w ⊗ₖ X.W w) = (X.W w).trace • C w := QIT.partialTraceB_kronecker _ _
  rw [hC,map_sum,hptr]
  simp only [full_atom B X ha hn h₂,hk,X.trace,ite_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,X.zero,maximallyMixed,Matrix.kronecker_smul,Matrix.smul_kronecker,
    smul_smul,one_div]
  simp [Fintype.card_ne_zero]

omit [Nonempty M] [FiniteDimensional (ZMod p) V] in
theorem full_tensor (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (full B X ha).output a = (memory a).tensor (maximallyMixed R) :=
  DensityMatrix.ext (full_map B X ha hn h₂ hd a.matrix)

omit [Nonempty M] in
theorem memory_entropy (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (memory ((retained B X ha U).output a)).vonNeumann =
      ((full B X ha).output a).vonNeumann - Real.log (Fintype.card R) := by
  rw [←full_retained B X ha U hn h₂ hd a,full_tensor B X ha hn h₂ hd,DensityMatrix.tensor_entropy,
    maximallyMixed_entropy]
  abel

omit [Nonempty M] [FiniteDimensional (ZMod p) V] [Nonempty R] in
/-- Any test supported on a retained subspace has exactly its original
expectation after a larger retained-mask twirl. -/
theorem retained_expectation (U S : Submodule (ZMod p) V) (hU : U ≤ S) (h₂ : (2:ZMod p)≠0)
    (a P : CMatrix (M×R)) (hP : P ∈ ChartFourier.algebra B X U) :
    (((retained B X ha S).map a)*P).trace = (a*P).trace := by
  obtain ⟨C,hC⟩ := ChartFourier.expansion_of_mem B X U hP
  let Y (y : B.orthogonal S) : unitary (CMatrix (M×R)) := displacement B X ha y.val
  have invariant (y : B.orthogonal S) :
      ((Y y : CMatrix (M×R))*P*(Y y : CMatrix (M×R))ᴴ)=P := by
    rw [hC,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    change ((1:CMatrix M) ⊗ₖ X.W y.val)*(C z ⊗ₖ X.W z.val)*((1:CMatrix M) ⊗ₖ X.W y.val)ᴴ=_
    rw [ChartFourier.component_character B X ha h₂]
    have hz := ha.isRefl _ _ (y.property z.val (hU z.property))
    simp [hz]
  have term (y : B.orthogonal S) :
      (((Y y : CMatrix (M×R))*a*(Y y : CMatrix (M×R))ᴴ)*P).trace=(a*P).trace := by
    have hu : (Y y : CMatrix (M×R))ᴴ*(Y y : CMatrix (M×R))=1 := Unitary.coe_star_mul_self _
    have fixed : (Y y : CMatrix (M×R))ᴴ*P*(Y y : CMatrix (M×R))=P := by
      conv_lhs => arg 1; arg 2; rw [←invariant y]
      simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
      rw [←Matrix.mul_assoc,hu,Matrix.one_mul]
    calc
      _ = ((Y y : CMatrix (M×R))*(a*(Y y : CMatrix (M×R))ᴴ*P)).trace := by simp only [Matrix.mul_assoc]
      _ = ((a*(Y y : CMatrix (M×R))ᴴ*P)*(Y y : CMatrix (M×R))).trace := Matrix.trace_mul_comm _ _
      _ = (a*((Y y : CMatrix (M×R))ᴴ*P*(Y y : CMatrix (M×R)))).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [fixed]
  change (((KrausChannel.uniformUnitary Y).map a)*P).trace=_
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,term]
  have hcard : (Fintype.card (B.orthogonal S):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,Complex.ofReal_inv,
    Complex.ofReal_natCast,←mul_assoc,mul_inv_cancel₀ hcard,one_mul]

/-- Both entropy inequalities use the same normalized word ensemble on the
actual two-copy memory and the same physical input for both masks. -/
theorem entropy_bounds (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    let b := (retained B X ha U).output a
    ∃ C : U → CMatrix M,
      (∑ u,C u ⊗ₖ X.W u.val) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b ∧
      ∃ hv : ∑ u, mass (Flagged.bellAmplitude (C u))=1,
      (full B X ha |>.output a).vonNeumann-b.vonNeumann ≤ shannon (fun u => mass (Flagged.bellAmplitude (C u))) ∧
      (vectorEnsemble (fun u => Flagged.bellAmplitude (C u)) hv).holevoInformation*Real.log 2 ≤
        2*(memory b).vonNeumann := by
  let b := (retained B X ha U).output a
  have hb : b.matrix = ResidualTwirl.twirl B X U a.matrix := retained_map B X ha U _
  obtain ⟨C,hC⟩ := ResidualTwirl.sqrt_twirl B X U ha hn h₂ hd a.positive
  let c : ℂ := Real.sqrt (Fintype.card R)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have heq : (∑ u,C u ⊗ₖ X.W u.val)=c • Affinity.root b := by
    rw [Affinity.root_eq_cfc,hb,hC,←Finset.smul_sum]
    change _=c • c⁻¹ • _
    rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hD (u v : U) : ((X.W u.val)ᴴ * X.W v.val).trace = if u=v then (Fintype.card R:ℂ) else 0 := by
    simpa [Subtype.val_inj,eq_comm] using! WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace u.val v.val
  obtain ⟨hv,hmem⟩ := memory_information_from_expansion C (fun u : U => X.W u.val) b hD heq
  refine ⟨C,heq,hv,?_,hmem⟩
  rw [←full_retained B X ha U hn h₂ hd a]
  apply physical_word_gain C (fun u : U => X.W u.val) b (displacement B X ha)
    (fun y u => ZMod.stdAddChar (B y u.val)) hD heq
  · exact fun y u => ChartFourier.component_character B X ha h₂ y u.val (C u)
  · apply normalized_characters
    intro u v
    simpa only [Subtype.val_inj] using! ChartFourier.characters B hn u.val v.val

end Nonadditivity.ChartRecord

end
end

section

/- CapacityGap.AxisBlocks -/
noncomputable section
namespace Nonadditivity.AxisBlocks
open QIT Channels Entropy CoreTensor AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem sum_kron {I : Type*} [Fintype I] (C : I → CMatrix M) (D : CMatrix R) :
    (∑ i,C i) ⊗ₖ D = ∑ i,C i ⊗ₖ D := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [Matrix.sum_apply,Finset.sum_mul]

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem kron_sum {I : Type*} [Fintype I] (C : CMatrix M) (D : I → CMatrix R) :
    C ⊗ₖ (∑ i,D i) = ∑ i,C ⊗ₖ D i := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [Matrix.sum_apply,Finset.mul_sum]

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem sub_kron (A C : CMatrix M) (D : CMatrix R) :
    (A-C) ⊗ₖ D=A ⊗ₖ D-C ⊗ₖ D := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [sub_mul]

omit [FiniteDimensional (ZMod p) V] [Nonempty R] in
include ha in
/-- Fourier inversion along the cyclic line converts each matrix in this
algebra to an actual block operator in the residual spectral projections. -/
theorem expand_blocks (hv : v ≠ 0) (P : CMatrix (M×R))
    (hP : P ∈ ChartFourier.algebra B X (Submodule.span (ZMod p) {v})) :
    ∃ E : ZMod p → CMatrix M, P = ∑ x,E x ⊗ₖ projection B X v x := by
  let U := Submodule.span (ZMod p) {v}
  obtain ⟨A,eA⟩ := ChartFourier.expansion_of_mem B X U hP
  let f := LinearEquiv.toSpanNonzeroSingleton (ZMod p) V v hv
  let C (j : ZMod p) := A (f j)
  let D := projection B X v
  let E (x : ZMod p) := ∑ j, ZMod.stdAddChar (x*j) • C j
  have he (j : ZMod p) : X.W (j • v)=∑ x,ZMod.stdAddChar (x*j) • D x := by
    calc
      _ = X.W (j • v)*(∑ x,D x) := by rw [sum_projection B X v,Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_sum,D,eigen B X ha v]
  refine ⟨E,?_⟩
  rw [eA,←f.toEquiv.sum_comp (fun u => A u ⊗ₖ X.W u.val)]
  change (∑ j,C j ⊗ₖ X.W (j • v))=∑ x,(∑ j,ZMod.stdAddChar (x*j) • C j) ⊗ₖ D x
  simp only [he,kron_sum,sum_kron,Matrix.kronecker_smul,Matrix.smul_kronecker]
  rw [Finset.sum_comm]

omit [DecidableEq R] [Nonempty R] in
private theorem nonneg_factor (C : CMatrix M) (D : CMatrix R) (t : ℝ)
    (ht : 0<t) (hD : D.trace=t) (h : 0 ≤ C ⊗ₖ D) : 0 ≤ C := by
  have hh := (QIT.partialTraceB_posSemidef (Matrix.nonneg_iff_posSemidef.mp h)).nonneg
  change 0 ≤ QIT.partialTraceB (C ⊗ₖ D) at hh
  rw [show QIT.partialTraceB (C ⊗ₖ D)=D.trace • C from QIT.partialTraceB_kronecker C D,hD] at hh
  have hl := smul_nonneg (α:=ℝ) (inv_nonneg.mpr ht.le) (show 0 ≤ t • C from hh)
  simpa [smul_smul,ht.ne'] using! hl

omit [Fintype V] [FiniteDimensional (ZMod p) V] in
include ha in
private theorem positive_blocks (hv : v≠0) (E : ZMod p → CMatrix M)
    (h : 0 ≤ ∑ x,E x ⊗ₖ projection B X v x) (y : ZMod p) : 0 ≤ E y := by
  let D := projection B X v
  let A : CMatrix (M×R) := (1:CMatrix M) ⊗ₖ D y
  have hh := ((Matrix.nonneg_iff_posSemidef.mp h).mul_mul_conjTranspose_same A).nonneg
  have term (x : ZMod p) : A * (E x ⊗ₖ D x) * Aᴴ = if x=y then E x ⊗ₖ D x else 0 := by
    dsimp only [A,D]
    rw [Matrix.conjTranspose_kronecker,(hermitian B X v y).eq,←Matrix.mul_kronecker_mul,
      ←Matrix.mul_kronecker_mul,mul_projection B X ha v]
    by_cases he : x=y <;> simp [he,Ne.symm,mul_projection B X ha v]
  have hc : A*(∑ x,E x ⊗ₖ D x)*Aᴴ=E y ⊗ₖ D y := by
    simp only [Matrix.mul_sum,Matrix.sum_mul,term,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [hc] at hh
  apply nonneg_factor (E y) (D y) ((p:ℝ)⁻¹*Fintype.card R) (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)) (Nat.cast_pos.mpr Fintype.card_pos)) _ hh
  exact (trace_projection B X v hv y).trans (by push_cast; rfl)

omit [FiniteDimensional (ZMod p) V] in
include ha in
theorem effect_blocks (hv : v ≠ 0) (P : CMatrix (M×R))
    (hP : P ∈ ChartFourier.algebra B X (Submodule.span (ZMod p) {v})) (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    ∃ E : ZMod p → CMatrix M, P=∑ x,E x ⊗ₖ projection B X v x ∧ ∀ x,0 ≤ E x ∧ E x ≤ 1 := by
  obtain ⟨E,hE⟩ := expand_blocks B X ha v hv P hP
  have other : 1-P=∑ x,(1-E x) ⊗ₖ projection B X v x := by
    simp only [sub_kron,Finset.sum_sub_distrib,← kron_sum,sum_projection,hE,Matrix.one_kronecker_one]
  refine ⟨E,hE,fun x => ⟨positive_blocks B X ha v hv E (hE ▸ h0) x,?_⟩⟩
  apply sub_nonneg.mp
  exact positive_blocks B X ha v hv _ (other ▸ sub_nonneg.mpr h1) x

include ha in
omit [FiniteDimensional (ZMod p) V] in
/-- The core Loewner bound implies exactly p times that packing coefficient
for the memory effects, uniformly for every state. -/
theorem packing (hv : v ≠ 0) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (P : CMatrix (M×R)) (E : ZMod p → CMatrix M) (k : ℝ)
    (hP : P=∑ x,E x ⊗ₖ projection B X v x)
    (hpack : (ChartRecord.full B X ha).map P ≤ k • 1) :
    (∑ x,E x) ≤ ((p:ℝ)*k) • 1 := by
  let n : ℂ := Fintype.card R
  let q : ℂ := p
  have hptr (Z : ZMod p → CMatrix (M×R)) : QIT.partialTraceB (∑ i,Z i)=∑ i,QIT.partialTraceB (Z i) := by
    ext j k : 1
    simp only [QIT.partialTraceB,Matrix.sum_apply]
    rw [Finset.sum_comm]
  have hk (x : ZMod p) : QIT.partialTraceB (E x ⊗ₖ projection B X v x)=
    (projection B X v x).trace • E x := QIT.partialTraceB_kronecker _ _
  have hfull : (ChartRecord.full B X ha).map P = ((p:ℝ)⁻¹ • ∑ x,E x) ⊗ₖ (1:CMatrix R) := by
    rw [ChartRecord.full_map B X ha hn h₂ hd,hP,hptr]
    simp only [hk,trace_projection B X v hv,← Finset.smul_sum,maximallyMixed,
      Matrix.kronecker_smul,Matrix.smul_kronecker,smul_smul,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
    have hc : n⁻¹*(q⁻¹*n)=q⁻¹ := by field_simp [n,Fintype.card_ne_zero]
    change (n⁻¹*(q⁻¹*n)) • _ = _
    rw [hc]
    change (p:ℂ)⁻¹ • _=_
    rw [←Complex.ofReal_natCast p,←Complex.ofReal_inv]
    rfl
  have hh : 0 ≤ (k • (1:CMatrix M) - (p:ℝ)⁻¹ • ∑ x,E x) ⊗ₖ (1:CMatrix R) := by
    rw [sub_kron,Matrix.smul_kronecker k,Matrix.one_kronecker_one,←hfull]
    exact sub_nonneg.mpr hpack
  have hm := sub_nonneg.mp (nonneg_factor _ _ (Fintype.card R:ℝ) (by positivity) (by simp) hh)
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa only [smul_smul,mul_inv_cancel₀ hp,one_smul] using!
    smul_le_smul_of_nonneg_left hm (show 0≤(p:ℝ) by positivity)

end Nonadditivity.AxisBlocks

end
end

section

/- CapacityGap.AxisReadout -/
noncomputable section
namespace Nonadditivity.AxisReadout
open QIT CoreTensor Entropy FourierRecord AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)
  (U : Submodule (ZMod p) V) (v : V)

omit [Fintype V] [DecidableEq V] in
private theorem fresh (hv : v∉U) (u w : U) (j : ZMod p) (h : -u.val+w.val+j • v=0) : u=w := by
  have hmem : j • v ∈ U := by
    have e : j • v = u.val-w.val := by abel_nf at *; grind
    rw [e]
    exact U.sub_mem u.property w.property
  have hj : j=0 := by by_contra hn; exact hv ((U.smul_mem_iff hn).mp hmem)
  simp only [hj,zero_smul,add_zero] at h
  exact Subtype.ext (neg_add_eq_zero.mp h)

include ha in
theorem normalized (h₂ : (2:ZMod p)≠0) (hv : v∉U) (b : DensityMatrix (M×R))
    (C : U → CMatrix M) (E : ZMod p → CMatrix M)
    (heq : (∑ u,C u ⊗ₖ X.W u.val) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b)
    (hE : ∀ x,(E x).IsHermitian) (P : CMatrix (M×R)) (hP : P = ∑ x,E x ⊗ₖ projection B X v x)
    (H : ℝ) (hH : 0<H) :
    H*(∑ w, mass (Flagged.bellAmplitude (C w)) * ((ket (Flagged.bellAmplitude (C w))).matrix *
      (H⁻¹ • ShiftTests.shiftTest E (B v w.val))).trace.re) =
      p*(P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re := by
  let W (u : V) : unitary (CMatrix R) := ⟨X.W u,WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero u⟩
  have h := ShiftTests.shift_readout W (fun u w => ZMod.stdAddChar (B u w/2)) X.mul (fun u => (X.adjoint u).symm)
    (fun u hu => by change (X.W u).trace=0; simp [X.trace,hu]) Subtype.val (fun j : ZMod p => j • v)
    (fresh U v hv) (projection B X v) coeff (fun _ => rfl) (fun u : U => B v u.val)
    ((p:ℂ)⁻¹*Fintype.card R) (fun w x => shift B X ha v h₂ w.val x) (mul_projection B X ha v)
    (trace_projection B X v (fun h => hv (h ▸ U.zero_mem))) C E hE
  dsimp only [W] at h
  rw [←hP,heq] at h
  simp only [Matrix.conjTranspose_smul,(Affinity.root_psd b).isHermitian.eq,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  have ht : (Affinity.root b*P*Affinity.root b*P).trace=(P*Affinity.root b*P*Affinity.root b).trace := by
    rw [Matrix.trace_mul_comm (Affinity.root b*P*Affinity.root b) P]
    simp only [Matrix.mul_assoc]
  rw [ht] at h
  have rankRe : (p:ℂ)⁻¹*Fintype.card R = (((p:ℝ)⁻¹*Fintype.card R:ℝ):ℂ) := by push_cast; rfl
  rw [rankRe] at h
  have hr := congrArg Complex.re h
  rw [normalized_shift_test C E _ H hH,←Affinity.root_eq_cfc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp [hp] at hr
  exact hr.symm.trans (mul_comm _ _)

end Nonadditivity.AxisReadout

end
end


