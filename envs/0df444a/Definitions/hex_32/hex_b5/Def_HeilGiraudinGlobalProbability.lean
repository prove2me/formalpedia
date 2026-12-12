-- Prove2me | Definitions.hex_32.hex_b5.Def_HeilGiraudinGlobalProbability
-- name    : HeilGiraudinGlobalProbability
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:51:10.903625+00:00
-- url     : https://prove2.me/theorems/32b5c437-070a-5228-bda9-89b54d63fcb9
-- title:
--   Heilbronn Giraudin module GiraudinGlobalProbability
-- statement:
--   Module `GiraudinGlobalProbability` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinGlobalProbability.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_73.hex_63.Def_HeilGiraudinLift
import Definitions.hex_48.hex_34.Def_HeilGiraudinLabelProbability

/-!
Global normalization of the checked conditioned Giraudin minor-event count.
This file intentionally imports the existing compiled lift module; it does not
recompile or modify its large source.
-/
namespace Heilbronn.Giraudin

set_option maxRecDepth 20000

/-- At a base divisible by the source prime, every sampled integer evaluation
matrix reduces modulo that prime to the constant coefficient of the source
position matrix. -/
theorem giraudin_residue_matrix_at_source_prime_zero
    {p M : ℕ} [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (B : ℤ) (hB : (p : ℤ) ∣ B)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M) :
    ∀ i j : Fin 3,
      giraudinResidueMatrix (q := p) x B first rest i j =
        (sourcePositionPolynomialMatrix p x i j).coeff 0 := by
  intro i j
  rw [giraudinResidueMatrix_apply]
  obtain ⟨c, rfl⟩ := hB
  have hdigits : ∀ v < 1260,
      (giraudinSampleDigits x (giraudinJoinFirst first rest) i j v : ZMod p) =
        (sourcePositionPolynomialMatrix p x i j).coeff v := by
    intro v hv
    exact giraudinSampleDigits_cast x (giraudinJoinFirst first rest) i j v hv
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow]
  rw [Finset.sum_eq_single 0]
  · simp [hdigits]
  · intro v hv hv0
    have hbase : ((p : ℤ) * c : ZMod p) = 0 := by simp
    rw [hbase]
    simp [hv0]
  · simp

#print axioms Heilbronn.Giraudin.giraudin_residue_matrix_at_source_prime_zero

/-- The polynomial's constant-coefficient matrix is the source's explicit
zero-position matrix. -/
theorem sourcePositionPolynomialMatrix_coeff_zero_eq
    {p : ℕ} [Fact p.Prime] (x : Fin 3 → GaloisField p 3) :
    ∀ i j : Fin 3,
      (sourcePositionPolynomialMatrix p x i j).coeff 0 =
        sourceZeroPositionMatrix p x i j := by
  classical
  intro i j
  fin_cases i
  · simp only [sourcePositionPolynomialMatrix, Matrix.of_apply]
    change (row1ResiduePolynomial p (x j)).coeff 0 = _
    exact row1ResiduePolynomial_coeff p (x j) 0
  · simp only [sourcePositionPolynomialMatrix, Matrix.of_apply]
    have hpoly :
        (∑ b : Row2TermIndex,
          Polynomial.monomial (row2OptionPosition b) (row2OptionTerm p x b j)) =
          row2ResiduePolynomial p (x j) := by
      rw [Fintype.sum_sum_type]
      simp only [row2OptionPosition, row2OptionTerm]
      simp only [Fintype.sum_unique]
      rfl
    rw [hpoly]
    change (row2ResiduePolynomial p (x j)).coeff 0 = _
    exact row2ResiduePolynomial_coeff p (x j) 0
  · simp only [sourcePositionPolynomialMatrix, Matrix.of_apply]
    change (row3ResiduePolynomial p (x j)).coeff 0 = _
    exact row3ResiduePolynomial_coeff p (x j) 0

#print axioms Heilbronn.Giraudin.sourcePositionPolynomialMatrix_coeff_zero_eq

set_option linter.style.haveILetI false

/-- Normalize the averaged three-column mixed integer-minor count by the full
uniform sample-space cardinality. -/
theorem giraudin_actual_mixed_three_column_probability_le_of_nonzero_first
    {p q M K j ell B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hj : 0 < j) (hphase : j + ell ≤ 1260)
    (hK : 1262 ≤ K) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ)
        (u 0) (fun i t => u i.succ t) ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x
        (u 0) (fun i t => u i.succ t)
    letI : DecidablePred Event := Classical.decPred _
    (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤
      (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ)
      (u 0) (fun i t => u i.succ t) ∧
    giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x
      (u 0) (fun i t => u i.succ t)
  letI : DecidablePred Event := Classical.decPred _
  have hcount := giraudin_actual_mixed_three_column_card_le_of_nonzero_first
    x hM hx hwidth hj hphase hK hdiv hB
  have hcountQ : (Fintype.card {u // Event u} : ℚ) ≤
      (M : ℚ)^1260 * (((M / p : ℕ) : ℚ)^(2 * ell) *
        (M : ℚ)^(2 * (1260 - (j + ell)))) := by
    exact_mod_cast hcount
  have hden : 0 < (M : ℚ)^3780 := by positivity
  rw [div_le_iff₀ hden]
  calc
    (Fintype.card {u // Event u} : ℚ) ≤
        (M : ℚ)^1260 * (((M / p : ℕ) : ℚ)^(2 * ell) *
          (M : ℚ)^(2 * (1260 - (j + ell)))) := hcountQ
    _ = ((1 / (M : ℚ))^(2 * j) *
        (1 / (p : ℚ))^(2 * ell)) * (M : ℚ)^3780 := by
      have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
      have hdivQ : ((M / p : ℕ) : ℚ) * (p : ℚ) = (M : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdiv)
      have hMdiv : (M : ℚ) / (p : ℚ) = ((M / p : ℕ) : ℚ) := by
        apply (div_eq_iff (by positivity : (p : ℚ) ≠ 0)).2
        nlinarith [hdivQ]
      rw [← hMdiv]
      rw [div_pow, div_pow]
      field_simp
      rw [← pow_add]
      have hexp : 2 * ell + 2 * (1260 - (j + ell)) + 2 * j = 2520 := by omega
      rw [← pow_add, hexp]
      have hpPow : (p : ℚ)^(2 * ell) ≠ 0 := by positivity
      have hcancel : (p : ℚ)^(2 * ell) * (1 / (p : ℚ))^(2 * ell) = 1 := by
        rw [div_pow, one_pow]
        exact mul_div_cancel₀ _ hpPow
      rw [one_pow, mul_one]
      rw [mul_assoc, hcancel, mul_one]

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_three_column_probability_le_of_nonzero_first

/-- The sampled mixed event written in the integer evaluation minors that
actually define the two prime-power divisibility tails. -/
def giraudinActualIntegerMixedMinorEvent {p q M K j : ℕ}
    [Fact p.Prime] [Fact q.Prime] (x : Fin 3 → GaloisField p 3)
    (B₂ : ℕ) (u : Fin 3 → Fin 1260 → Fin M) : Prop :=
  ((∀ r s a b, r ≠ s → a ≠ b →
    (p ^ K : ℤ) ∣
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r a *
       integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s b -
       integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r b *
       integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s a)) ∧
  (∀ r s a b, r ≠ s → a ≠ b →
    (q ^ j : ℤ) ∣
      (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r a *
       integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s b -
       integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r b *
       integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s a)))

/-- The globally averaged mixed bound also holds for the integer-minor event.
The residue-matrix event and the divisibility event are equivalent by the
checked reduction/converse lemmas in `GiraudinLift`. -/
theorem giraudin_actual_mixed_integer_minor_probability_le_of_nonzero_first
    {p q M K j ell B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hj : 0 < j) (hphase : j + ell ≤ 1260)
    (hK : 1262 ≤ K) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event := giraudinActualIntegerMixedMinorEvent x B₂
      (p := p) (q := q) (M := M) (K := K) (j := j)
    letI : DecidablePred Event := Classical.decPred _;
    (Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} : ℚ) /
      (M : ℚ)^3780 ≤ (1 / (M : ℚ))^(2 * j) * (1 / (p : ℚ))^(2 * ell) := by
  classical
  let ModEvent : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ)
      (u 0) (fun i t => u i.succ t) ∧
    giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x
      (u 0) (fun i t => u i.succ t)
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop :=
    giraudinActualIntegerMixedMinorEvent x B₂ (p := p) (q := q)
      (M := M) (K := K) (j := j)
  letI : DecidablePred ModEvent := Classical.decPred _
  letI : DecidablePred Event := Classical.decPred _
  have hequiv : ∀ u, ModEvent u ↔ Event u := by
    intro u
    constructor
    · rintro ⟨hp, hq⟩
      constructor
      · exact giraudin_auxiliary_event_minor_dvd x ((p : ℤ) * B₂) (u 0)
          (fun i t => u i.succ t) hp
      · exact giraudin_auxiliary_event_minor_dvd x ((p : ℤ) * q) (u 0)
          (fun i t => u i.succ t) hq
    · intro h
      constructor
      · exact giraudin_auxiliary_event_of_minor_dvd x ((p : ℤ) * B₂) (u 0)
          (fun i t => u i.succ t) h.1
      · exact giraudin_auxiliary_event_of_minor_dvd x ((p : ℤ) * q) (u 0)
          (fun i t => u i.succ t) h.2
  have hcard : Fintype.card {u // Event u} = Fintype.card {u // ModEvent u} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun u => (hequiv u).symm))
  have hprob := giraudin_actual_mixed_three_column_probability_le_of_nonzero_first
    x hM hx hwidth hj hphase hK hdiv hB
  change (Fintype.card {u // Event u} : ℚ) / (M : ℚ)^3780 ≤ _
  rw [hcard]
  exact hprob

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_integer_minor_probability_le_of_nonzero_first

/-- The fixed deep source-prime event controls every shallower source-prime
minor-divisibility tail. This lets the mixed estimate be used at a requested
valuation level `ell` without changing its strong source event. -/
theorem giraudin_integer_mixed_event_source_tail
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (u : Fin 3 → Fin 1260 → Fin M) (hEvent :
      giraudinActualIntegerMixedMinorEvent x B₂
        (p := p) (q := q) (M := M) (K := K) (j := j) u)
    (ell : ℕ) (hell : ell ≤ K) :
    (∀ r s a b, r ≠ s → a ≠ b →
      (p ^ ell : ℤ) ∣
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r a *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s b -
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r b *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s a)) := by
  have hpow : (p ^ ell : ℤ) ∣ (p ^ K : ℤ) := by
    refine ⟨(p : ℤ) ^ (K - ell), ?_⟩
    rw [← pow_add]
    congr 1
    omega
  exact fun r s a b hrs hab => dvd_trans hpow (hEvent.1 r s a b hrs hab)

#print axioms Heilbronn.Giraudin.giraudin_integer_mixed_event_source_tail

/-- The source component of the mixed event forces rank at most one after
reduction modulo the source prime, the indicator appearing in the conditional
Giraudin divisor-moment estimate. -/
theorem giraudin_integer_mixed_event_source_rank_one_mod_prime
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (u : Fin 3 → Fin 1260 → Fin M) (hEvent :
      giraudinActualIntegerMixedMinorEvent x B₂
        (p := p) (q := q) (M := M) (K := K) (j := j) u)
    (hK : 1 ≤ K) :
    ∀ r s a b, r ≠ s → a ≠ b →
      giraudinResidueMatrix (q := p) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) r a *
      giraudinResidueMatrix (q := p) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) s b =
      giraudinResidueMatrix (q := p) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) r b *
      giraudinResidueMatrix (q := p) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) s a := by
  have hpow : (p : ℤ) ∣ (p ^ K : ℤ) := by
    refine ⟨(p : ℤ) ^ (K - 1), ?_⟩
    calc
      (p : ℤ) ^ K = (p : ℤ) ^ (1 + (K - 1)) := by congr 1; omega
      _ = (p : ℤ) ^ 1 * (p : ℤ) ^ (K - 1) := pow_add _ _ _
      _ = (p : ℤ) * (p : ℤ) ^ (K - 1) := by simp
  have hdiv : ∀ r s a b, r ≠ s → a ≠ b →
      (p : ℤ) ∣
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r a *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s b -
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r b *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s a) := by
    intro r s a b hrs hab
    exact dvd_trans hpow (hEvent.1 r s a b hrs hab)
  exact giraudin_auxiliary_event_of_minor_dvd x ((p : ℤ) * B₂)
    (u 0) (fun i t => u i.succ t) hdiv

#print axioms Heilbronn.Giraudin.giraudin_integer_mixed_event_source_rank_one_mod_prime

/-- For nonzero labels, the source-prime mixed-event condition forces the
three source coordinates φ to agree. -/
theorem giraudin_integer_mixed_event_forces_phi_eq
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hx : ∀ a, x a ≠ 0) (B₂ : ℕ)
    (u : Fin 3 → Fin 1260 → Fin M)
    (hEvent : giraudinActualIntegerMixedMinorEvent x B₂
      (p := p) (q := q) (M := M) (K := K) (j := j) u)
    (hK : 1 ≤ K) :
    ∀ a b : Fin 3, Heilbronn.Encoding.galoisField3Phi p (x a) =
      Heilbronn.Encoding.galoisField3Phi p (x b) := by
  have hmod := giraudin_integer_mixed_event_source_rank_one_mod_prime
    x B₂ u hEvent hK
  have hB : (p : ℤ) ∣ (p : ℤ) * B₂ := ⟨B₂, rfl⟩
  have hminor : ∀ a b : Fin 3,
      sourceZeroPositionMatrix p x 0 a * sourceZeroPositionMatrix p x 1 b =
        sourceZeroPositionMatrix p x 0 b * sourceZeroPositionMatrix p x 1 a := by
    intro a b
    by_cases hab : a = b
    · subst b
      ring
    · have h := hmod 0 1 a b (by decide) hab
      simpa only [giraudin_residue_matrix_at_source_prime_zero x ((p : ℤ) * B₂)
        hB (u 0) (fun i t => u i.succ t),
        sourcePositionPolynomialMatrix_coeff_zero_eq x] using h
  rw [source_zero_position_matrix_eq] at hminor
  exact Heilbronn.Encoding.galoisField3_zero_position_rank_one_phi_eq_of_nonzero
    p x hx hminor

#print axioms Heilbronn.Giraudin.giraudin_integer_mixed_event_forces_phi_eq

/-- Averaging simultaneously over nonzero field labels and independent digit
choices, the actual mixed integer-minor event is supported only on triples
whose first power-basis coordinates agree. -/
theorem giraudin_mixed_event_joint_label_support
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (B₂ : ℕ) (hM : 0 < M) (hK : 1 ≤ K)
    [DecidablePred (fun z : (Fin 3 → NonzeroGaloisField3 p) ×
        (Fin 3 → Fin 1260 → Fin M) =>
      giraudinActualIntegerMixedMinorEvent (fun a => (z.1 a).1) B₂
        (p := p) (q := q) (M := M) (K := K) (j := j) z.2)]
    [DecidablePred (fun x : Fin 3 → NonzeroGaloisField3 p =>
      ∀ a b : Fin 3,
        Heilbronn.Encoding.galoisField3Phi p (x a).1 =
          Heilbronn.Encoding.galoisField3Phi p (x b).1)] :
    let Label := NonzeroGaloisField3 p
    let Outcome := Fin 3 → Fin 1260 → Fin M
    let Event : (Fin 3 → Label) → Outcome → Prop := fun x u =>
      giraudinActualIntegerMixedMinorEvent (fun a => (x a).1) B₂
        (p := p) (q := q) (M := M) (K := K) (j := j) u
    let Supported : (Fin 3 → Label) → Prop := fun x =>
      ∀ a b : Fin 3,
        Heilbronn.Encoding.galoisField3Phi p (x a).1 =
          Heilbronn.Encoding.galoisField3Phi p (x b).1
    (Fintype.card {z : (Fin 3 → Label) × Outcome // Event z.1 z.2} : ℝ) /
      ((Fintype.card (Fin 3 → Label) : ℝ) * Fintype.card Outcome) ≤
      (Fintype.card {x : Fin 3 → Label // Supported x} : ℝ) /
        (Fintype.card (Fin 3 → Label) : ℝ) := by
  classical
  let Label := NonzeroGaloisField3 p
  let Outcome := Fin 3 → Fin 1260 → Fin M
  let Event : (Fin 3 → Label) → Outcome → Prop := fun x u =>
    giraudinActualIntegerMixedMinorEvent (fun a => (x a).1) B₂
      (p := p) (q := q) (M := M) (K := K) (j := j) u
  let Supported : (Fin 3 → Label) → Prop := fun x =>
    ∀ a b : Fin 3,
      Heilbronn.Encoding.galoisField3Phi p (x a).1 =
        Heilbronn.Encoding.galoisField3Phi p (x b).1
  letI : Nonempty Outcome := ⟨fun _ _ => ⟨0, hM⟩⟩
  dsimp only [Event, Supported, Label, Outcome]
  apply event_probability_le_label_support Event Supported
  intro x u hevent a b
  exact giraudin_integer_mixed_event_forces_phi_eq
    (fun i => (x i).1) (fun i => (x i).2) B₂ u hevent hK a b

#print axioms Heilbronn.Giraudin.giraudin_mixed_event_joint_label_support

/-- The joint mixed-event probability has an explicit uniform-label bound.
This remains an unweighted support estimate, not the paper's weighted
sampling bound. -/
theorem giraudin_mixed_event_joint_probability_le
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (B₂ : ℕ) (hM : 0 < M) (hK : 1 ≤ K)
    [DecidablePred (fun z : (Fin 3 → NonzeroGaloisField3 p) ×
        (Fin 3 → Fin 1260 → Fin M) =>
      giraudinActualIntegerMixedMinorEvent (fun a => (z.1 a).1) B₂
        (p := p) (q := q) (M := M) (K := K) (j := j) z.2)] :
    (Fintype.card {z : (Fin 3 → NonzeroGaloisField3 p) ×
      (Fin 3 → Fin 1260 → Fin M) //
        giraudinActualIntegerMixedMinorEvent (fun a => (z.1 a).1) B₂
          (p := p) (q := q) (M := M) (K := K) (j := j) z.2} : ℝ) /
      ((Fintype.card (Fin 3 → NonzeroGaloisField3 p) : ℝ) *
        Fintype.card (Fin 3 → Fin 1260 → Fin M)) ≤
      ((p^2 : ℕ) : ℝ)^2 /
        (Fintype.card (NonzeroGaloisField3 p) : ℝ)^2 := by
  classical
  letI : Nonempty (Fin 3 → Fin 1260 → Fin M) :=
    ⟨fun _ _ => ⟨0, hM⟩⟩
  have hsupport := giraudin_mixed_event_joint_label_support
    (p := p) (q := q) (M := M) (K := K) (j := j) B₂ hM hK
  have hlabels := nonzero_galoisField3_same_phi_function_triple_probability_le p
  have hsupportPred (x : Fin 3 → NonzeroGaloisField3 p) :
      (∀ a b : Fin 3,
        Heilbronn.Encoding.galoisField3Phi p (x a).1 =
          Heilbronn.Encoding.galoisField3Phi p (x b).1) ↔
      (Heilbronn.Encoding.galoisField3Phi p (x 0).1 =
          Heilbronn.Encoding.galoisField3Phi p (x 1).1 ∧
        Heilbronn.Encoding.galoisField3Phi p (x 0).1 =
          Heilbronn.Encoding.galoisField3Phi p (x 2).1) := by
    constructor
    · intro h
      exact ⟨h 0 1, h 0 2⟩
    · rintro ⟨h01, h02⟩ a b
      fin_cases a <;> fin_cases b <;> simp_all
  have hsub : Fintype.card {x : Fin 3 → NonzeroGaloisField3 p //
      ∀ a b : Fin 3,
        Heilbronn.Encoding.galoisField3Phi p (x a).1 =
          Heilbronn.Encoding.galoisField3Phi p (x b).1} =
      Fintype.card {x : Fin 3 → NonzeroGaloisField3 p //
        Heilbronn.Encoding.galoisField3Phi p (x 0).1 =
            Heilbronn.Encoding.galoisField3Phi p (x 1).1 ∧
          Heilbronn.Encoding.galoisField3Phi p (x 0).1 =
            Heilbronn.Encoding.galoisField3Phi p (x 2).1} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl _) hsupportPred
  dsimp only at hsupport
  calc
    _ ≤ (Fintype.card {x : Fin 3 → NonzeroGaloisField3 p //
        ∀ a b : Fin 3,
          Heilbronn.Encoding.galoisField3Phi p (x a).1 =
            Heilbronn.Encoding.galoisField3Phi p (x b).1} : ℝ) /
        (Fintype.card (Fin 3 → NonzeroGaloisField3 p) : ℝ) := hsupport
    _ ≤ ((p^2 : ℕ) : ℝ)^2 /
        (Fintype.card (NonzeroGaloisField3 p) : ℝ)^2 := by
      rw [hsub]
      simpa [Nat.cast_pow] using hlabels

#print axioms Heilbronn.Giraudin.giraudin_mixed_event_joint_probability_le

/-- The auxiliary component likewise forces rank at most one modulo the
auxiliary prime. -/
theorem giraudin_integer_mixed_event_aux_rank_one_mod_prime
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (u : Fin 3 → Fin 1260 → Fin M) (hEvent :
      giraudinActualIntegerMixedMinorEvent x B₂
        (p := p) (q := q) (M := M) (K := K) (j := j) u)
    (hj : 1 ≤ j) :
    ∀ r s a b, r ≠ s → a ≠ b →
      giraudinResidueMatrix (q := q) x ((p : ℤ) * q)
        (u 0) (fun i t => u i.succ t) r a *
      giraudinResidueMatrix (q := q) x ((p : ℤ) * q)
        (u 0) (fun i t => u i.succ t) s b =
      giraudinResidueMatrix (q := q) x ((p : ℤ) * q)
        (u 0) (fun i t => u i.succ t) r b *
      giraudinResidueMatrix (q := q) x ((p : ℤ) * q)
        (u 0) (fun i t => u i.succ t) s a := by
  have hpow : (q : ℤ) ∣ (q ^ j : ℤ) := by
    refine ⟨(q : ℤ) ^ (j - 1), ?_⟩
    calc
      (q : ℤ) ^ j = (q : ℤ) ^ (1 + (j - 1)) := by congr 1; omega
      _ = (q : ℤ) ^ 1 * (q : ℤ) ^ (j - 1) := pow_add _ _ _
      _ = (q : ℤ) * (q : ℤ) ^ (j - 1) := by simp
  have hdiv : ∀ r s a b, r ≠ s → a ≠ b →
      (q : ℤ) ∣
        (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r a *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s b -
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) r b *
         integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i t => u i.succ t))) s a) := by
    intro r s a b hrs hab
    exact dvd_trans hpow (hEvent.2 r s a b hrs hab)
  exact giraudin_auxiliary_event_of_minor_dvd x ((p : ℤ) * q)
    (u 0) (fun i t => u i.succ t) hdiv

#print axioms Heilbronn.Giraudin.giraudin_integer_mixed_event_aux_rank_one_mod_prime

end Heilbronn.Giraudin


