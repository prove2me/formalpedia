-- Prove2me | Definitions.hex_da.hex_87.Def_CVQC_StatePreparation_228e430f98
-- name    : CVQC_StatePreparation_228e430f98
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:00:36.441619+00:00
-- url     : https://prove2.me/theorems/da87129d-8851-54fe-8902-e0da1aa6d157
-- title:
--   Subexponential source preparation and marked tape families
-- statement:
--   - **HN Preparation Subexponential.** Every continuation used by the one-attempt rigidity proof has a linear allowance in the prover's original circuit and report sizes.
--   - **Source Mark Tape.** A deterministic reversible computation after fair coin preparation has the physical uniform probability of its exact classical predicate.
--   - **Source Mark Family Bank.** Every family comparator reads the same ticket and owns its scratch and output bits. The two auxiliary synthesis wires may be reused.
--   - **Source Ticket Slot.** One retained slot supplies separate original mark and family tickets and preserves both of them in the coherent private tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNPreparationSubexponential](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPreparationSubexponential.lean), [Lem_QSampVerif_NativeSourceMarkTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkTape.lean), [Lem_QSampVerif_SourceMarkFamilyBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceMarkFamilyBank.lean), [Lem_QSampVerif_NativeSourceTicketSlot](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTicketSlot.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNPreparationSubexponential.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_ad.hex_c3.Def_CVQC_StatePreparation_90e5426f26
import Definitions.hex_73.hex_a9.Def_CVQC_StatePreparation_c4e6007985
import Definitions.hex_0a.hex_5b.Def_CVQC_StatePreparation_d566297e38
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNPreparationSubexponential


set_option autoImplicit false
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped BigOperators Matrix

local instance (k : ℕ) (A : Type*) [DecidableEq A] : DecidableEq (ChartWord k × A) :=
  inferInstanceAs (DecidableEq ((Fin k → ZMod 2) × A))

/-- Every continuation used by the one-attempt rigidity proof has a linear
allowance in the prover's original circuit and report sizes. -/
theorem sourceAttemptLocalSize_le {n : ℕ} (first second : RoundStep n) (prep : Layered n) :
    sourceLocalSize first second prep (mixedRigidityGateBudget second) (conjugationGateBudget second) ≤
      825 * (n + first.inW.length + first.outW.length + numInstr first.circ +
        numInstr second.circ + second.outW.length + numInstr prep) + 138 := by
  unfold sourceLocalSize mixedRigidityGateBudget rigidityGateBudget groupProductGateBudget
    largeConjugationGateBudget mixedNormalGateBudget conjugationGateBudget largeParityGateBudget
    magicSquareGateBudget parityFactorBudget
  omega

/-- Actual encrypted preparation weight rejected by the flag-controlled projector. -/
noncomputable def sourceAttemptFailure {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) : ℝ :=
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q ψ
  let V := sourcePreparationIsometry second anchor
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r q decode
  ∑ r, sourceExtractionBranchFailure axes (preparationBits (label r))
    (ChartWord 9 × MinusBasis 9 (Qubits n)) (V *ᵥ φ r)

private theorem cvqcPrivate1_sourceExtractionBranchFailure_le {k : ℕ} (axes : Fin k → Axis) (bits : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits k × (Bool × M) → ℂ) :
    sourceExtractionBranchFailure axes bits M ψ ≤ bornWeight ψ := by
  rw [sourceExtractionBranchFailure_bornWeight]
  apply bornWeight_projection_le
  · simp [sourceExtractionComplement, sourceExtractionProjector_hermitian]
  · simp only [sourceExtractionComplement, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      sourceExtractionProjector_idempotent, sub_self, sub_zero]

private theorem cvqcPrivate1_sourceAttemptFailure_le_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) :
    sourceAttemptFailure S κ L first second ψ decode anchor axes ≤ bornWeight ψ := by
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q ψ
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let V := sourcePreparationIsometry second anchor
  let label (r : R) := decodedLabel S κ L ℓ r q decode
  let M := ChartWord 9 × MinusBasis 9 (Qubits n)
  have hAt (r : R) : sourceExtractionBranchFailure axes (preparationBits (label r)) M (V *ᵥ φ r) ≤
      bornWeight (φ r) :=
    (cvqcPrivate1_sourceExtractionBranchFailure_le axes (preparationBits (label r)) M (V *ᵥ φ r)).trans_eq
      (bornWeight_isometry V (sourcePreparationIsometry_isometry second anchor) (φ r))
  calc
    _ ≤ ∑ r, bornWeight (φ r) := Finset.sum_le_sum fun r _ => hAt r
    _ = _ := compiledCHSHFirstState_sum S κ L ℓ first q ψ

private theorem cvqcPrivate1_sourceShortReadout_deficit {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (hMass : bornWeight ψ = 1)
    (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first second ψ decode)
    (hShort : second.outW.length < 9) :
    1 ≤ canonicalPreparationConstant * (ε + ((2 : ℝ)^bits)⁻¹ + η) := by
  have hUpper := sampledCliffordScore_short_readout S κ L bits first second ψ decode hShort
  rw [hMass, mul_one] at hUpper
  have hError : 1 / 2 ≤ ε + ((2 : ℝ)^bits)⁻¹ + η := by
    linarith [Real.sqrt_nonneg (2 : ℝ)]
  have hConstant : (2 : ℝ) ≤ canonicalPreparationConstant := by
    unfold canonicalPreparationConstant
    calc
      _ ≤ (10 : ℝ)^31 * 1 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  calc
    _ = 2 * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul hConstant hError (by norm_num) (by linarith)

/-- Under subexponential QFHE, the actual encrypted source score and
preparation projection obey the two one-attempt estimates with one security
parameter. The trial's compiled preparation and continuation determine
the size used by the CPA reduction. -/
def SourceAttemptAtPower (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (simulation loss : ℝ), 0 ≤ simulation →
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ ^ b
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
      (∀ L, S.CorrectWithin κ L (Real.exp (simulation * (μ : ℝ)^2)) (η μ)) ∧
      ∀ {n : ℕ} (L bits : ℕ) (first second : RoundStep n) (prep : Layered n)
        (decode : RSPFirstDecoder) (anchor : Fin 9) (m : ℕ),
        sourceLocalSize first second prep (mixedRigidityGateBudget second) (conjugationGateBudget second) ≤ m →
        κ + L ≤ m →
        (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
        let ω := (22 + Real.sqrt 2) / 24
        let ψ := runLayered prep (zeroState n)
        let w := sampledCliffordScore S κ L (bits + 120) first second ψ decode
        w ≤ ω + η μ / (24 * Real.sqrt 2) + ((2 : ℝ)^bits)⁻¹ ∧
        ∀ axes : Fin 9 → Axis,
          sourceAttemptFailure S κ L first second ψ decode anchor axes ≤
            canonicalPreparationConstant * (max (ω - w) 0 + ((2 : ℝ)^bits)⁻¹ + η μ)

theorem sourceAttempt_of_powerSecurity {S : QFHEScheme} (hS : S.Efficient) {b : ℕ} {η : ℕ → ℝ}
    (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) :
    SourceAttemptAtPower S b η := by
  have hTrials := sourceHiding_of_powerSecurity hS hSecure
  intro simulation loss hSimulation
  obtain ⟨μ₀, hRange⟩ := hTrials 3 simulation loss hSimulation
  refine ⟨μ₀, fun μ hμ => ?_⟩
  obtain ⟨hLoss, hCorrect, hHiding⟩ := hRange μ hμ
  refine ⟨hLoss, hCorrect, ?_⟩
  intro n L bits first second prep decode anchor m hLocal hScale hBudget
  let κ := μ ^ b
  let ψ := runLayered prep (zeroState n)
  let ω := (22 + Real.sqrt 2) / 24
  let w := sampledCliffordScore S κ L (bits + 120) first second ψ decode
  let ε := max (ω - w) 0
  have hε : 0 ≤ ε := le_max_right _ _
  have hScore : ω - ε ≤ w := by
    have h := le_max_left (ω - w) (0 : ℝ)
    change ω - w ≤ ε at h
    linarith
  have hMass : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  obtain ⟨hCHSH, hDifference, hCombination⟩ :=
    hHiding L first second prep 3 (mixedRigidityGateBudget second) (conjugationGateBudget second) m
      hLocal hScale le_rfl hBudget
  constructor
  · exact sampledCliffordScore_le S κ L bits first second ψ hMass (η μ) hCHSH decode
  · intro axes
    by_cases hOut : 9 ≤ second.outW.length
    · let wire := second.outW.get ⟨0, by omega⟩
      have hFailure := sourceExtractedPreparation_failure_of_score S κ L bits first second prep decode ε (η μ) hε
        (hη μ).le hCHSH hScore hDifference hCombination wire hOut anchor axes
      change sourceAttemptFailure S κ L first second ψ decode anchor axes ≤ _ at hFailure
      exact hFailure.trans (canonicalPreparationLoss_le bits ε (η μ) hε (hη μ).le)
    · have hDeficit := cvqcPrivate1_sourceShortReadout_deficit S κ L bits first second ψ hMass decode ε (η μ)
        (hη μ).le hScore (Nat.lt_of_not_ge hOut)
      have hBound := cvqcPrivate1_sourceAttemptFailure_le_mass S κ L first second ψ decode anchor axes
      rw [hMass] at hBound
      exact hBound.trans hDeficit

/-- Choose one eventual security parameter for the encrypted source attempt. -/
theorem sourceAttempt_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ SourceAttemptAtPower S b η := by
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  exact ⟨b, η, hb, hη, sourceAttempt_of_powerSecurity hS.1 hη hSecure⟩

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkTape


set_option autoImplicit false

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate NativeTapeTemplate

/-- A deterministic reversible computation after fair coin preparation
has the physical uniform probability of its exact classical predicate. -/
private theorem cvqcPrivate2_fairTape_deterministic_event {n k : ℕ} (w : Fin k ↪ Fin n) (c : Layered n)
    (event : Qubits n → Bool) (p : Qubits k → Bool)
    (hBasis : ∀ a, ∃ y, runLayered c (basisAmplitudes (Steane.replaceBits w (fun _ => false) a)) = basisAmplitudes y ∧
      y ∘ w = a ∧ event y = p a) :
    (∑ x : Qubits n, if event x then ‖runLayered c (runLayered (fairTapeCircuit w) (zeroState n)) x‖ ^ 2 else 0) =
      (2 ^ k : ℝ)⁻¹ * ∑ a : Qubits k, if p a then 1 else 0 := by
  have hOrth (a : Qubits k) (x : Qubits n)
      (hx : runLayered c (basisAmplitudes (Steane.replaceBits w (fun _ => false) a)) x ≠ 0) :
      x ∘ w = a := by
    obtain ⟨y, hy, hRead, _⟩ := hBasis a
    rw [hy] at hx
    by_cases he : x = y
    · simpa only [he] using hRead
    · simp [basisAmplitudes, he] at hx
  rw [fairTapeCircuit_event w c (fun x => x ∘ w) event hOrth]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨y, hy, _, hp⟩ := hBasis a
  rw [hy, Finset.sum_eq_single y]
  · simp [basisAmplitudes, hp]
  · intro z _ hz
    simp [basisAmplitudes, hz]
  · simp

/-- The fair mark ticket uses the comparator's low wires. -/
def markTicketWires {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) : Fin bits ↪ Fin n where
  toFun i := w ⟨i.val, by omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    exact congrArg (fun j : Fin (3 * (bits + 1) + 3) => j.val) (w.injective h)

theorem markTicket_aux_off {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (j : Fin (3 * (bits + 1) + 3)) (h : bits ≤ j.val) :
    w j ∉ Set.range (markTicketWires bits w) := by
  rintro ⟨i, hi⟩
  have he := congrArg (fun t : Fin (3 * (bits + 1) + 3) => t.val) (w.injective hi)
  change i.val = j.val at he
  have ht := i.isLt
  omega

private theorem cvqcPrivate2_uniform_prefix_mass (m threshold : ℕ) (hThreshold : threshold ≤ m) :
    (∑ i : Fin m, if i.val < threshold then (1 : ℝ) else 0) = threshold := by
  have hCard : ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < threshold)).card = threshold := by
    rw [← Fintype.card_subtype]
    let e : {i : Fin m // i.val < threshold} ≃ Fin threshold :=
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun i => ⟨⟨i.val, i.isLt.trans_le hThreshold⟩, i.isLt⟩
        left_inv := fun i => Subtype.ext (Fin.ext rfl)
        right_inv := fun i => Fin.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, hCard, nsmul_eq_mul, mul_one]

/-- Measuring the actual native mark comparator after fair Hadamards
has the exact dyadic rounded mark probability. -/
theorem markCircuit_fair_probability {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hd : d ≤ K) :
    let c := markCircuit bits K d w zero spare
    let ψ := runLayered c (runLayered (fairTapeCircuit (markTicketWires bits w)) (zeroState n))
    (∑ x : Qubits n, if x (flagWire bits w) then ‖ψ x‖ ^ 2 else 0) =
      (FiniteDyadicRounding.tickets (2 ^ bits) (sourceMarkCoin ((d : ℝ) / (2 * K))) false true : ℝ) / ((2 ^ bits : ℕ) : ℝ) := by
  let e := markTicketWires bits w
  let threshold := 2 ^ bits * d / (2 * K)
  have hThreshold : threshold ≤ 2 ^ bits := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2 * K)]
    exact Nat.mul_le_mul_left _ (by omega)
  let p (a : Qubits bits) := decide ((ticketEquiv bits a).val < threshold)
  have hBasis (a : Qubits bits) :
      ∃ y, runLayered (markCircuit bits K d w zero spare)
        (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) = basisAmplitudes y ∧
        y ∘ e = a ∧ y (flagWire bits w) = p a := by
    let x := Steane.replaceBits e (fun _ => false) a
    have hZero : x zero = false := Steane.replaceBits_outside _ _ _ _ (by
      rintro ⟨j, h⟩
      exact hz ⟨j.val, by omega⟩ h)
    have hClean (j : ℕ) (hj : bits ≤ j) : restrictBasis w x j = false := by
      unfold restrictBasis
      split
      next hp => exact Steane.replaceBits_outside _ _ _ _ (markTicket_aux_off bits w ⟨j, hp⟩ hj)
      next => rfl
    obtain ⟨y, hY, hFlag, hPres, _⟩ := markCircuit_basis bits K d w zero spare x hz ha hza hZero hd
      (hClean bits le_rfl) (fun j hj _ => hClean j (by omega))
    have hTicket : readTicket bits w x = ticketEquiv bits a := by
      unfold readTicket
      change ticketOfBits bits (fun j => _) = ticketOfBits bits a
      congr 1
      funext j
      have hj : j.val < 3 * (bits + 1) + 3 := by omega
      simp only [restrictBasis, dif_pos hj]
      exact Steane.replaceBits_inside _ _ _ j
    refine ⟨y, hY, ?_, ?_⟩
    · funext j
      exact (hPres ⟨j.val, by omega⟩).trans (Steane.replaceBits_inside _ _ _ j)
    · rw [hFlag, hTicket, sourceMarkTicketCount_true]
  dsimp only
  rw [cvqcPrivate2_fairTape_deterministic_event e (markCircuit bits K d w zero spare) (fun x => x (flagWire bits w)) p hBasis]
  have hCount := Equiv.sum_comp (ticketEquiv bits) (fun i => if i.val < threshold then (1 : ℝ) else 0)
  change (2 ^ bits : ℝ)⁻¹ * (∑ a : Qubits bits, if decide ((ticketEquiv bits a).val < threshold) then 1 else 0) = _
  simp only [decide_eq_true_eq]
  rw [hCount, cvqcPrivate2_uniform_prefix_mass (2 ^ bits) threshold hThreshold, sourceMarkTicketCount_true]
  norm_cast
  ring

end QSampVerif.SourceMarkNativeTicket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceMarkFamilyBank


set_option autoImplicit false
set_option maxRecDepth 2048

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

/-- Every family comparator reads the same ticket and owns its scratch
and output bits. The two auxiliary synthesis wires may be reused. -/
structure FamilyBank (bits n : ℕ) where
  comp : Fin 121 → Fin (3 * (bits + 1) + 3) ↪ Fin n
  zero : Fin n
  spare : Fin n
  zeroOff : ∀ i j, comp i j ≠ zero
  spareOff : ∀ i j, comp i j ≠ spare
  zeroNeSpare : zero ≠ spare
  shared : ∀ i k (j : Fin (3 * (bits + 1) + 3)), j.val ≤ bits → comp i j = comp k j
  fresh : ∀ i k, i ≠ k → ∀ (j : Fin (3 * (bits + 1) + 3)), bits < j.val → ∀ t, comp k t ≠ comp i j

def FamilyBank.schedule {bits n : ℕ} (L : FamilyBank bits n) (choices : List (Fin 121)) : Layered n :=
  choices.flatMap (fun i => familyCircuit bits i (L.comp i) L.zero L.spare)

def FamilyBank.circuit {bits n : ℕ} (L : FamilyBank bits n) : Layered n :=
  L.schedule (List.finRange 121)

private theorem cvqcPrivate3_familyRun_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem FamilyBank.cvqcPrivate3_schedule_basis {bits n : ℕ} (L : FamilyBank bits n)
    (choices : List (Fin 121)) (hChoices : choices.Nodup) (x : Qubits n)
    (hZero : x L.zero = false)
    (hHigh : ∀ i ∈ choices, restrictBasis (L.comp i) x bits = false)
    (hClean : ∀ i ∈ choices, ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis (L.comp i) x j = false) :
    ∃ y, runLayered (L.schedule choices) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ i ∈ choices, y (flagWire bits (L.comp i)) =
        decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits (L.comp i) x)).1 = i)) ∧
      (∀ (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)), j.val ≤ bits → y (L.comp i j) = x (L.comp i j)) ∧
      (∀ j, (∀ i ∈ choices, ∀ k, L.comp i k ≠ j) → y j = x j) := by
  induction choices generalizing x with
  | nil => exact ⟨x, rfl, by simp, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons i choices ih =>
    obtain ⟨hi, hTail⟩ := List.nodup_cons.mp hChoices
    obtain ⟨q, hQ, hFlag, hPres, hOther⟩ :=
      familyCircuit_basis bits i (L.comp i) L.zero L.spare x
        (L.zeroOff i) (L.spareOff i) L.zeroNeSpare hZero
        (hHigh i (List.mem_cons_self)) (hClean i (List.mem_cons_self))
    have hShared (k : Fin 121) (j : Fin (3 * (bits + 1) + 3)) (h : j.val ≤ bits) :
        q (L.comp k j) = x (L.comp k j) := by
      rw [L.shared k i j h]
      exact hPres ⟨j.val, by omega⟩
    have hTailHigh (k : Fin 121) (hk : k ∈ choices) : restrictBasis (L.comp k) q bits = false := by
      have hBit : bits < 3 * (bits + 1) + 3 := by omega
      change (if h : bits < 3 * (bits + 1) + 3 then q (L.comp k ⟨bits, h⟩) else false) = false
      rw [dif_pos hBit, hShared k _ le_rfl]
      simpa only [restrictBasis, dif_pos hBit] using hHigh k (List.mem_cons_of_mem _ hk)
    have hTailClean (k : Fin 121) (hk : k ∈ choices) (j : ℕ) (h₁ : bits + 1 ≤ j)
        (h₂ : j ≤ 3 * (bits + 1) + 2) : restrictBasis (L.comp k) q j = false := by
      have hBit : j < 3 * (bits + 1) + 3 := by omega
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      simp only [restrictBasis, dif_pos hBit]
      rw [hOther _ (L.fresh k i hki ⟨j, hBit⟩ (show bits < j by omega))]
      simpa only [restrictBasis, dif_pos hBit] using hClean k (List.mem_cons_of_mem _ hk) j h₁ h₂
    obtain ⟨y, hY, hFlags, hTicket, hOff⟩ :=
      ih hTail q ((hOther _ (L.zeroOff i)).trans hZero) hTailHigh hTailClean
    refine ⟨y, ?_, ?_, fun k j hj => (hTicket k j hj).trans (hShared k j hj), ?_⟩
    · rw [FamilyBank.schedule, List.flatMap_cons, cvqcPrivate3_familyRun_append, hQ]
      exact hY
    · intro k hk
      rcases List.mem_cons.mp hk with hki | hk
      · subst k
        have hNever (k : Fin 121) (hk : k ∈ choices) (j : Fin (3 * (bits + 1) + 3)) :
            L.comp k j ≠ flagWire bits (L.comp i) := by
          unfold flagWire
          exact L.fresh i k (fun e => hi (e ▸ hk)) ⟨3 * (bits + 1) + 2, by omega⟩
            (show bits < 3 * (bits + 1) + 2 by omega) j
        rw [hOff _ hNever]
        exact hFlag
      · rw [hFlags k hk]
        have hRead : readTicket bits (L.comp k) q = readTicket bits (L.comp k) x := by
          unfold readTicket
          congr 1
          funext j
          have hLt : j.val < 3 * (bits + 1) + 3 := by omega
          simp only [restrictBasis, dif_pos hLt]
          exact hShared k _ (Nat.le_of_lt j.isLt)
        rw [hRead]
    · intro j hj
      rw [hOff j (fun k hk => hj k (List.mem_cons_of_mem _ hk)), hOther j (hj i (List.mem_cons_self))]

/-- The complete family bank produces exactly one family flag, with the
fair-ticket law proved by `sourceDefectFamilyTicket_mass`. -/
theorem FamilyBank.circuit_basis {bits n : ℕ} (L : FamilyBank bits n) (x : Qubits n)
    (hZero : x L.zero = false) (hHigh : ∀ i, restrictBasis (L.comp i) x bits = false)
    (hClean : ∀ i j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis (L.comp i) x j = false) :
    ∃ y, runLayered L.circuit (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ i, y (flagWire bits (L.comp i)) =
        decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits (L.comp i) x)).1 = i)) ∧
      (∀ (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)), j.val ≤ bits → y (L.comp i j) = x (L.comp i j)) ∧
      (∀ j, (∀ i k, L.comp i k ≠ j) → y j = x j) := by
  obtain ⟨y, hY, hFlags, hTicket, hOff⟩ :=
    L.cvqcPrivate3_schedule_basis (List.finRange 121) (List.nodup_finRange 121) x hZero
      (fun i _ => hHigh i) (fun i _ => hClean i)
  exact ⟨y, hY, fun i => hFlags i (List.mem_finRange _), hTicket, fun j hj => hOff j (fun i _ => hj i)⟩

theorem FamilyBank.commonTicket {bits n : ℕ} (L : FamilyBank bits n) (x : Qubits n) (i k : Fin 121) :
    readTicket bits (L.comp i) x = readTicket bits (L.comp k) x := by
  unfold readTicket
  congr 1
  funext j
  have hLt : j.val < 3 * (bits + 1) + 3 := by omega
  simp only [restrictBasis, dif_pos hLt]
  exact congrArg x (L.shared i k ⟨j.val, hLt⟩ (Nat.le_of_lt j.isLt))

/-- Reading every family output returns the one-hot encoding of a single
selected family on the shared input ticket. -/
theorem FamilyBank.circuit_oneHot {bits n : ℕ} (L : FamilyBank bits n) (x : Qubits n)
    (hZero : x L.zero = false) (hHigh : ∀ i, restrictBasis (L.comp i) x bits = false)
    (hClean : ∀ i j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis (L.comp i) x j = false) :
    ∃ y, runLayered L.circuit (basisAmplitudes x) = basisAmplitudes y ∧
      ∀ i, y (flagWire bits (L.comp i)) =
        decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits (L.comp 0) x)).1 = i) := by
  obtain ⟨y, hY, hFlags, _, _⟩ := L.circuit_basis x hZero hHigh hClean
  refine ⟨y, hY, fun i => ?_⟩
  rw [hFlags i, L.commonTicket x i 0]

private theorem cvqcPrivate3_familyBank_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem FamilyBank.cvqcPrivate3_schedule_numInstr_le {bits n : ℕ} (L : FamilyBank bits n) (choices : List (Fin 121)) :
    numInstr (L.schedule choices) ≤ choices.length * (1050 * (8 * (bits + 1) + 3)) := by
  induction choices with
  | nil => simp [FamilyBank.schedule, numInstr]
  | cons i choices ih =>
    let cost := 1050 * (8 * (bits + 1) + 3)
    change numInstr (familyCircuit bits i (L.comp i) L.zero L.spare ++ L.schedule choices) ≤
      (choices.length + 1) * cost
    rw [cvqcPrivate3_familyBank_numInstr_append, Nat.add_mul, Nat.one_mul, Nat.add_comm (choices.length * cost) cost]
    have hCase : numInstr (familyCircuit bits i (L.comp i) L.zero L.spare) ≤ cost :=
      familyCircuit_numInstr_le bits i (L.comp i) L.zero L.spare
    exact Nat.add_le_add hCase ih

theorem FamilyBank.circuit_numInstr_le {bits n : ℕ} (L : FamilyBank bits n) :
    numInstr L.circuit ≤ 121 * (1050 * (8 * (bits + 1) + 3)) := by
  calc
    _ ≤ (List.finRange 121).length * (1050 * (8 * (bits + 1) + 3)) := L.cvqcPrivate3_schedule_numInstr_le _
    _ = _ := congrArg (fun k => k * (1050 * (8 * (bits + 1) + 3))) (List.length_finRange (n := 121))

theorem FamilyBank.circuit_valid {bits n : ℕ} (L : FamilyBank bits n) : ∀ l ∈ L.circuit, LayerOk l := by
  intro l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  exact familyCircuit_valid bits i (L.comp i) L.zero L.spare l hi


/-- Width for the concrete shared-ticket layout, including one comparison
box per family and two native synthesis auxiliaries. -/
def FamilyBank.width (bits : ℕ) : ℕ :=
  (bits + 1) + 121 * (2 * (bits + 1) + 3) + 2

private def cvqcPrivate3_splitComparison (bits : ℕ) :
    Fin (3 * (bits + 1) + 3) ≃ Fin (bits + 1) ⊕ Fin (2 * (bits + 1) + 3) :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

private abbrev cvqcPrivate3_BankAddress (bits : ℕ) :=
  (Fin (bits + 1) ⊕ (Fin 121 × Fin (2 * (bits + 1) + 3))) ⊕ Fin 2

private def cvqcPrivate3_bankAddress (bits : ℕ) : cvqcPrivate3_BankAddress bits ≃ Fin (FamilyBank.width bits) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

private def cvqcPrivate3_located (bits : ℕ) (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)) : cvqcPrivate3_BankAddress bits :=
  .inl ((cvqcPrivate3_splitComparison bits j).map id (fun k => (i, k)))

private theorem cvqcPrivate3_comparedTicket (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) (k : Fin (bits + 1))
    (h : cvqcPrivate3_splitComparison bits j = Sum.inl k) : j.val = k.val := by
  have hx := (cvqcPrivate3_splitComparison bits).symm_apply_apply j
  rw [h] at hx
  have he := congrArg Fin.val hx
  change k.val = j.val at he
  exact he.symm

private theorem cvqcPrivate3_comparedScratch (bits : ℕ) (j : Fin (3 * (bits + 1) + 3))
    (k : Fin (2 * (bits + 1) + 3)) (h : cvqcPrivate3_splitComparison bits j = Sum.inr k) :
    j.val = bits + 1 + k.val := by
  have hx := (cvqcPrivate3_splitComparison bits).symm_apply_apply j
  rw [h] at hx
  have he := congrArg Fin.val hx
  change bits + 1 + k.val = j.val at he
  exact he.symm

/-- The comparisons share ticket bits, and their workspaces occupy disjoint
contiguous banks in family order. -/
def FamilyBank.canonical (bits : ℕ) : FamilyBank bits (FamilyBank.width bits) where
  comp i :=
    { toFun := fun j => cvqcPrivate3_bankAddress bits (cvqcPrivate3_located bits i j)
      inj' := by
        intro a b h
        have he := Sum.inl.inj ((cvqcPrivate3_bankAddress bits).injective h)
        apply (cvqcPrivate3_splitComparison bits).injective
        cases ha : cvqcPrivate3_splitComparison bits a <;> cases hb : cvqcPrivate3_splitComparison bits b <;>
          simp_all only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
            Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq, true_and] }
  zero := cvqcPrivate3_bankAddress bits (.inr 0)
  spare := cvqcPrivate3_bankAddress bits (.inr 1)
  zeroOff _ _ h := Sum.inl_ne_inr ((cvqcPrivate3_bankAddress bits).injective h)
  spareOff _ _ h := Sum.inl_ne_inr ((cvqcPrivate3_bankAddress bits).injective h)
  zeroNeSpare h := (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj ((cvqcPrivate3_bankAddress bits).injective h))
  shared i k j hj := by
    change cvqcPrivate3_bankAddress bits (cvqcPrivate3_located bits i j) = cvqcPrivate3_bankAddress bits (cvqcPrivate3_located bits k j)
    cases h : cvqcPrivate3_splitComparison bits j with
    | inl q => simp [cvqcPrivate3_located, h]
    | inr q =>
      have hPos := cvqcPrivate3_comparedScratch bits j q h
      omega
  fresh i k hik j hj t h := by
    have hLoc : cvqcPrivate3_located bits k t = cvqcPrivate3_located bits i j := (cvqcPrivate3_bankAddress bits).injective h
    unfold cvqcPrivate3_located at hLoc
    cases hJ : cvqcPrivate3_splitComparison bits j with
    | inl q =>
      have hPos := cvqcPrivate3_comparedTicket bits j q hJ
      have hLt := q.isLt
      omega
    | inr q =>
      cases hT : cvqcPrivate3_splitComparison bits t
      · simp [hJ, hT] at hLoc
      · exact hik ((Prod.mk.inj (Sum.inr.inj (Sum.inl.inj
          (by simpa only [hJ, hT, Sum.map_inr] using hLoc)))).1.symm)

/-- The low input wires of the common ticket, excluding the clean high bit. -/
def FamilyBank.ticketWires {bits n : ℕ} (L : FamilyBank bits n) : Fin bits ↪ Fin n where
  toFun i := L.comp 0 ⟨i.val, by omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have he := (L.comp 0).injective h
    exact congrArg (fun z : Fin (3 * (bits + 1) + 3) => z.val) he

theorem FamilyBank.ticketWires_off_comparatorScratch {bits n : ℕ} (L : FamilyBank bits n)
    (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)) (hj : bits ≤ j.val) :
    L.comp i j ∉ Set.range L.ticketWires := by
  rintro ⟨k, hk⟩
  change L.comp 0 ⟨k.val, _⟩ = L.comp i j at hk
  rw [L.shared 0 i _ (Nat.le_of_lt k.isLt)] at hk
  have he := congrArg Fin.val ((L.comp i).injective hk)
  change k.val = j.val at he
  have hLt := k.isLt
  omega

/-- Preparing the shared ticket with Hadamards and measuring a family flag
has exactly the rounded family probability. -/
theorem FamilyBank.fair_flag_probability {bits n : ℕ} (L : FamilyBank bits n) (f : Option SourceDefectFamily) :
    let ψ := runLayered L.circuit (runLayered (NativeTapeTemplate.fairTapeCircuit L.ticketWires) (zeroState n))
    (∑ x : Qubits n, if x (flagWire bits (L.comp (sourceDefectFamilyIndex f))) then ‖ψ x‖ ^ 2 else 0) =
      (FiniteDyadicRounding.tickets (2 ^ bits) sourceDefectFamilyLaw none f : ℝ) / ((2 ^ bits : ℕ) : ℝ) := by
  classical
  let i := sourceDefectFamilyIndex f
  let event (x : Qubits n) := x (flagWire bits (L.comp i))
  let seed (a : Qubits bits) := Steane.replaceBits L.ticketWires (fun _ => false) a
  let chosen (t : Fin (2 ^ bits)) := sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket (2 ^ bits) t).1 = f
  have hInit (a : Qubits bits) (k : Fin 121) (j : ℕ) (hj : bits ≤ j) :
      restrictBasis (L.comp k) (seed a) j = false := by
    unfold restrictBasis
    split
    next h =>
      exact Steane.replaceBits_outside _ _ _ _
        (L.ticketWires_off_comparatorScratch k ⟨j, h⟩ hj)
    next => rfl
  have hRead (a : Qubits bits) : readTicket bits (L.comp 0) (seed a) = ticketEquiv bits a := by
    unfold readTicket
    change ticketOfBits bits (fun j => _) = ticketOfBits bits a
    congr 1
    funext j
    have hLt : j.val < 3 * (bits + 1) + 3 := by omega
    simp only [restrictBasis, dif_pos hLt]
    exact Steane.replaceBits_inside _ _ _ j
  have hOut (a : Qubits bits) :
      ∃ y, runLayered L.circuit (basisAmplitudes (seed a)) = basisAmplitudes y ∧
        y ∘ L.ticketWires = a ∧ (event y = true ↔ chosen (ticketEquiv bits a)) := by
    have hZeroOff : L.zero ∉ Set.range L.ticketWires := by
      rintro ⟨j, h⟩
      exact L.zeroOff 0 ⟨j.val, by omega⟩ h
    obtain ⟨y, hY, hFlags, hPres, _⟩ :=
      L.circuit_basis (seed a) (Steane.replaceBits_outside _ _ _ _ hZeroOff)
        (fun k => hInit a k _ le_rfl) (fun k j hj _ => hInit a k j (by omega))
    refine ⟨y, hY, ?_, ?_⟩
    · funext j
      change y (L.comp 0 ⟨j.val, _⟩) = a j
      rw [hPres 0 _ (Nat.le_of_lt j.isLt)]
      exact Steane.replaceBits_inside _ _ _ j
    · change y (flagWire bits (L.comp i)) = true ↔ _
      rw [hFlags i, L.commonTicket (seed a) i 0, hRead]
      simp only [decide_eq_true_eq, chosen]
      constructor
      · intro h
        exact (congrArg sourceDefectFamilyIndex.symm h).trans (Equiv.symm_apply_apply _ _)
      · intro h
        simpa only [Equiv.apply_symm_apply] using congrArg sourceDefectFamilyIndex h
  have hBranches (a : Qubits bits) :
      (∑ x : Qubits n, if event x then
        ‖runLayered L.circuit (basisAmplitudes (seed a)) x‖ ^ 2 else 0) =
        if chosen (ticketEquiv bits a) then (1 : ℝ) else 0 := by
    obtain ⟨y, hY, _, hEvent⟩ := hOut a
    rw [hY, Finset.sum_eq_single y]
    · simp [basisAmplitudes, hEvent]
    · intro x _ hx
      simp [basisAmplitudes, hx]
    · simp
  have hOrthogonal (a : Qubits bits) (x : Qubits n)
      (h : runLayered L.circuit (basisAmplitudes (seed a)) x ≠ 0) : x ∘ L.ticketWires = a := by
    obtain ⟨y, hY, hTicket, _⟩ := hOut a
    have hxy : x = y := by
      by_contra hne
      exact h (by simp [hY, basisAmplitudes, hne])
    rw [hxy, hTicket]
  dsimp only
  change (∑ x : Qubits n, if event x then _ else 0) = _
  rw [NativeTapeTemplate.fairTapeCircuit_event L.ticketWires L.circuit
    (fun x => x ∘ L.ticketWires) event hOrthogonal]
  change (2 ^ bits : ℝ)⁻¹ * (∑ a : Qubits bits, ∑ x : Qubits n, if event x then
    ‖runLayered L.circuit (basisAmplitudes (seed a)) x‖ ^ 2 else 0) = _
  simp_rw [hBranches]
  simp only [Finset.mul_sum, mul_ite, mul_zero, mul_one]
  have hSum := Equiv.sum_comp (ticketEquiv bits) (fun t => if chosen t then ((2 : ℝ) ^ bits)⁻¹ else 0)
  rw [hSum]
  have hMass := sourceDefectFamilyTicket_mass (2 ^ bits) f
  simpa only [chosen, one_div, Nat.cast_pow, Nat.cast_ofNat] using hMass

end QSampVerif.SourceMarkNativeTicket

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTicketSlot


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

/-- One retained slot supplies separate original mark and family
tickets and preserves both of them in the coherent private tape. -/
structure MarkFamilySlot (bits n : ℕ) where
  mark : Fin (3*(bits+1)+3) ↪ Fin n
  zero : Fin n
  spare : Fin n
  zeroOff : ∀ j, mark j ≠ zero
  spareOff : ∀ j, mark j ≠ spare
  zeroNeSpare : zero ≠ spare
  family : FamilyBank bits n
  familyOffMark : ∀ f j k, family.comp f j ≠ mark k
  familyZeroOffMark : ∀ k, mark k ≠ family.zero
  markZeroOffFamily : ∀ i j, family.comp i j ≠ zero

private def cvqcPrivate4_placedFamilyBank {bits k n : ℕ} (e : Fin k ↪ Fin n) (B : FamilyBank bits k) : FamilyBank bits n where
  comp i := (B.comp i).trans e
  zero := e B.zero
  spare := e B.spare
  zeroOff i j h := B.zeroOff i j (e.injective h)
  spareOff i j h := B.spareOff i j (e.injective h)
  zeroNeSpare h := B.zeroNeSpare (e.injective h)
  shared i j k h := congrArg e (B.shared i j k h)
  fresh i j hj k hk t h := B.fresh i j hj k hk t (e.injective h)

def MarkFamilySlot.width (bits : ℕ) : ℕ := (3*(bits+1)+5) + FamilyBank.width bits

/-- Allocate one mark block and one family block inside a reserved
injective portion of the original marked comparison arena. -/
def MarkFamilySlot.placed (bits : ℕ) {n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    MarkFamilySlot bits n := by
  let m := 3*(bits+1)+5
  let f := FamilyBank.width bits
  let whole : (Fin m ⊕ Fin f) ↪ Fin n := finSumFinEquiv.toEmbedding.trans e
  let left : Fin m ↪ Fin n := ⟨fun i => whole (.inl i),fun _ _ h => Sum.inl.inj (whole.injective h)⟩
  let right : Fin f ↪ Fin n := ⟨fun i => whole (.inr i),fun _ _ h => Sum.inr.inj (whole.injective h)⟩
  let mark : Fin (3*(bits+1)+3) ↪ Fin n := (Fin.castLEEmb (show 3*(bits+1)+3 ≤ m by omega)).trans left
  let zero : Fin m := ⟨3*(bits+1)+3,by dsimp only [m]; omega⟩
  let spare : Fin m := ⟨3*(bits+1)+4,by dsimp only [m]; omega⟩
  refine ⟨mark,left zero,left spare,?_,?_,?_,cvqcPrivate4_placedFamilyBank right (FamilyBank.canonical bits),?_,?_,?_⟩
  · intro j h
    have hv := congrArg Fin.val (left.injective h)
    change j.val = 3*(bits+1)+3 at hv
    omega
  · intro j h
    have hv := congrArg Fin.val (left.injective h)
    change j.val = 3*(bits+1)+4 at hv
    omega
  · intro h
    have hv := congrArg Fin.val (left.injective h)
    change 3*(bits+1)+3 = 3*(bits+1)+4 at hv
    omega
  · intro i j k h
    let B := FamilyBank.canonical bits
    let r : Fin f := B.comp i j
    let l := (Fin.castLEEmb (show 3*(bits+1)+3 ≤ m by omega)) k
    have he : whole (.inr r) = whole (.inl l) := h
    exact Sum.inr_ne_inl (whole.injective he)
  · intro j h
    let B := FamilyBank.canonical bits
    let l := (Fin.castLEEmb (show 3*(bits+1)+3 ≤ m by omega)) j
    have he : whole (.inl l) = whole (.inr B.zero) := h
    exact Sum.inl_ne_inr (whole.injective he)
  · intro i j h
    let B := FamilyBank.canonical bits
    let r : Fin f := B.comp i j
    have he : whole (.inr r) = whole (.inl zero) := h
    exact Sum.inr_ne_inl (whole.injective he)

def MarkFamilySlot.circuit {bits n : ℕ} (L : MarkFamilySlot bits n) (K d : ℕ) : Layered n :=
  markCircuit bits K d L.mark L.zero L.spare ++ L.family.circuit

theorem MarkFamilySlot.circuit_numInstr_le {bits n : ℕ} (L : MarkFamilySlot bits n) (K d : ℕ) :
    numInstr (L.circuit K d) ≤ 122 * (1050*(8*(bits+1)+3)) := by
  have hMark := markCircuit_numInstr_le bits K d L.mark L.zero L.spare
  have hFamily := L.family.circuit_numInstr_le
  simp only [MarkFamilySlot.circuit,numInstr,List.map_append,List.sum_append]
  change numInstr (markCircuit bits K d L.mark L.zero L.spare) + numInstr L.family.circuit ≤ _
  omega

def MarkFamilySlot.markRead {bits n : ℕ} (L : MarkFamilySlot bits n) : Fin n := flagWire bits L.mark

def MarkFamilySlot.familyRead {bits n : ℕ} (L : MarkFamilySlot bits n) : Fin 121 ↪ Fin n where
  toFun i := flagWire bits (L.family.comp i)
  inj' := by
    intro i j h
    by_contra hne
    let k : Fin (3*(bits+1)+3) := ⟨3*(bits+1)+2,by omega⟩
    have hk : bits < k.val := by change bits < 3*(bits+1)+2; omega
    exact L.family.fresh i j hne k hk k h.symm

/-- The protected wires in the marked prepass carry the exact output of
the two native comparators, with the reserve wires and the other source
setup coins preserved. -/
theorem MarkFamilySlot.circuit_basis {bits n : ℕ} (L : MarkFamilySlot bits n) (K d : ℕ)
    (hd : d ≤ K) (x : Qubits n)
    (hZero : x L.zero = false) (hFamZero : x L.family.zero = false)
    (hMarkHigh : restrictBasis L.mark x bits = false)
    (hMarkBlank : ∀ j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis L.mark x j = false)
    (hFamilyHigh : ∀ i, restrictBasis (L.family.comp i) x bits = false)
    (hFamilyBlank : ∀ i j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis (L.family.comp i) x j = false) :
    let a := (readTicket bits L.mark x,readTicket bits (L.family.comp 0) x)
    let bank := nativeSourceTicketDraw K d (2^bits) a
    ∃ y, runLayered (L.circuit K d) (basisAmplitudes x) = basisAmplitudes y ∧
      y L.markRead = bank.1 ∧
      (∀ j, y (L.familyRead j) = decide (sourceDefectFamilyIndex bank.2 = j)) ∧
      y ∘ markTicketWires bits L.mark = x ∘ markTicketWires bits L.mark ∧
      y ∘ L.family.ticketWires = x ∘ L.family.ticketWires ∧
      (∀ j, (∀ k, L.mark k ≠ j) → (∀ i k, L.family.comp i k ≠ j) → y j = x j) := by
  intro a bank
  obtain ⟨u,hU,hMark,hMarkKeep,hMarkOff⟩ := markCircuit_basis bits K d L.mark L.zero L.spare x
    L.zeroOff L.spareOff L.zeroNeSpare hZero hd hMarkHigh hMarkBlank
  have hRead (i : Fin 121) (j : ℕ) : restrictBasis (L.family.comp i) u j =
      restrictBasis (L.family.comp i) x j := by
    unfold restrictBasis
    split
    · exact hMarkOff _ (fun k => (L.familyOffMark i _ k).symm)
    · rfl
  have hTicket (i : Fin 121) : readTicket bits (L.family.comp i) u = readTicket bits (L.family.comp i) x :=
    congrArg (ticketOfBits bits) (funext fun j => hRead i j.val)
  obtain ⟨y,hY,hFamily,hFamilyKeep,hFamilyOff⟩ := L.family.circuit_basis u
    ((hMarkOff _ L.familyZeroOffMark).trans hFamZero)
    (fun i => (hRead i _).trans (hFamilyHigh i))
    (fun i j hj hj' => (hRead i j).trans (hFamilyBlank i j hj hj'))
  refine ⟨y,?_,?_,?_,?_,?_,fun j hm hf => (hFamilyOff j hf).trans (hMarkOff j hm)⟩
  · change runLayered (markCircuit bits K d L.mark L.zero L.spare ++ L.family.circuit) _ = _
    rw [show ∀ (U V : Layered n) ψ, runLayered (U++V) ψ = runLayered V (runLayered U ψ) from fun _ _ _ => List.foldl_append ..,
      hU,hY]
  · have hm := hFamilyOff L.markRead (fun i j => L.familyOffMark i j _)
    exact hm.trans (by simpa only [MarkFamilySlot.markRead,bank,a,nativeSourceTicketDraw,sourceMarkTicketCount_true] using hMark)
  · intro j
    change y (flagWire bits (L.family.comp j)) = _
    rw [hFamily j,hTicket j,L.family.commonTicket x j 0]
    simp only [bank,a,nativeSourceTicketDraw,Equiv.apply_symm_apply]
  · funext i
    have h := hFamilyOff (L.mark ⟨i.val,by omega⟩) (fun j k => L.familyOffMark j k _)
    exact h.trans (hMarkKeep ⟨i.val,by omega⟩)
  · funext i
    change y (L.family.comp 0 ⟨i.val,by omega⟩) = x (L.family.comp 0 ⟨i.val,by omega⟩)
    exact (hFamilyKeep 0 _ i.isLt.le).trans (hMarkOff _ (fun k => (L.familyOffMark 0 _ k).symm))

theorem MarkFamilySlot.placed_mark_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (k : Fin (3*(bits+1)+3)) : (MarkFamilySlot.placed bits e).mark k ∈ Set.range e :=
  ⟨finSumFinEquiv (.inl (Fin.castLE (by omega) k)),rfl⟩

theorem MarkFamilySlot.placed_family_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin 121) (k : Fin (3*(bits+1)+3)) : (MarkFamilySlot.placed bits e).family.comp i k ∈ Set.range e :=
  ⟨finSumFinEquiv (.inr ((FamilyBank.canonical bits).comp i k)),rfl⟩

theorem MarkFamilySlot.placed_zero_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    (MarkFamilySlot.placed bits e).zero ∈ Set.range e :=
  ⟨finSumFinEquiv (.inl ⟨3*(bits+1)+3,by omega⟩),rfl⟩

theorem MarkFamilySlot.placed_familyZero_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    (MarkFamilySlot.placed bits e).family.zero ∈ Set.range e :=
  ⟨finSumFinEquiv (.inr (FamilyBank.canonical bits).zero),rfl⟩

end QSampVerif.SourceMarkNativeTicket

end


