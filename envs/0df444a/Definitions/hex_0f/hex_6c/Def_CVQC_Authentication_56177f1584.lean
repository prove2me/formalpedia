-- Prove2me | Definitions.hex_0f.hex_6c.Def_CVQC_Authentication_56177f1584
-- name    : CVQC_Authentication_56177f1584
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:10:18.978177+00:00
-- url     : https://prove2.me/theorems/0f6c1bfd-b353-5cfe-93a6-4a588cdb5dda
-- title:
--   Tail bounds for trap measurements in the two checked bases
-- statement:
--   - **Trap Measurement Tail.** The two bases used in the checked trap-code readout.
--
--   The corresponding formal source files are [Lem_QSampVerif_TrapMeasurementTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapMeasurementTail.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapMeasurementTail.lean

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

import Definitions.hex_dd.hex_d4.Def_CVQC_Authentication_a603d9090f
import Definitions.hex_e1.hex_39.Def_CVQC_Authentication_2ec33d642b



set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

/-- The two bases used in the checked trap-code readout. -/
inductive MeasurementBasis
  | z
  | x

def MeasurementBasis.trapSlot : MeasurementBasis → Fin 3
  | .z => 1
  | .x => 2

/-- Only the pad component that flips measurement outcomes matters for the attack support. -/
def MeasurementBasis.flipMask {ι : Type*} (basis : MeasurementBasis) (p : Pad ι) : BinaryWord ι :=
  match basis with
  | .z => p.x
  | .x => p.z

def MeasurementBasis.flipSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : MeasurementBasis) (p : Pad ι) : Finset ι :=
  Finset.univ.filter (fun i => basis.flipMask p i ≠ 0)

def MeasurementBasis.unchecked {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : MeasurementBasis) : Finset (Fin 3 × ι) :=
  ((Finset.univ : Finset (Fin 3)).erase basis.trapSlot).product Finset.univ

theorem unchecked_card {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : MeasurementBasis) :
    (basis.unchecked : Finset (Fin 3 × ι)).card = 2 * Fintype.card ι := by
  simp [MeasurementBasis.unchecked, Finset.card_erase_of_mem (Finset.mem_univ basis.trapSlot)]

noncomputable def MeasurementBasis.decode (basis : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) : Option Bool :=
  match basis with
  | .z => decodeRawZ (strictDecZ (Steane.checks v)) π p raw
  | .x => decodeRawX (strictDecX (Steane.checks v)) π p raw

noncomputable def MeasurementBasis.amplitude {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (basis : MeasurementBasis) (ψ : BinaryWord ι → Ref → ℂ) : BinaryWord ι → Ref → ℂ :=
  match basis with
  | .z => ψ
  | .x => fourier ψ

/-- A Pauli changes Born weights only by a shift of the outcome in the measured basis. -/
theorem measurementBasis_pauli_norm {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (basis : MeasurementBasis) (error : Pad ι) (ψ : BinaryWord ι → Ref → ℂ) (raw : BinaryWord ι) (r : Ref) :
    ‖basis.amplitude (encrypt (Equiv.refl _) error ψ) raw r‖ =
      ‖basis.amplitude ψ (raw + basis.flipMask error) r‖ := by
  have hSign (a : ZMod 2) : ‖sign a‖ = 1 := by by_cases h : a = 0 <;> simp [sign, h]
  cases basis with
  | z => simp [MeasurementBasis.amplitude, MeasurementBasis.flipMask, encrypt, rawZIndex, hSign]
  | x => simp [MeasurementBasis.amplitude, MeasurementBasis.flipMask, fourier_encrypt, rawXIndex, hSign]

private theorem decode_zero_amplitude {Ref : Type*} (basis : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (r : Ref)
    (h : basis.decode v π p raw = none) :
    basis.amplitude (encrypt π p (encodeWithTraps v ψ)) raw r = 0 := by
  cases basis with
  | z =>
    change decodeRawZ (strictDecZ (Steane.checks v)) π p raw = none at h
    change encrypt π p (encodeWithTraps v ψ) raw r = 0
    rw [decodeRawZ_branch, h]
  | x =>
    change decodeRawX (strictDecX (Steane.checks v)) π p raw = none at h
    change fourier (encrypt π p (encodeWithTraps v ψ)) raw r = 0
    rw [decodeRawX_branch, h]

private theorem checked_trap_flipped (basis : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw error : Block (Fin (7 ^ v))) (i : Fin (7 ^ v))
    (hGood : basis.decode v π p raw ≠ none) (hError : error (π (basis.trapSlot, i)) ≠ 0) :
    basis.decode v π p (raw + error) = none := by
  classical
  have hShift (m : BinaryWord (Fin 3 × Fin (7 ^ v))) (t : Fin 3) :
      ((raw + error + m) (π (t, i))) = (raw + m) (π (t, i)) + error (π (t, i)) := by
    simp only [Pi.add_apply]
    abel
  cases basis with
  | z =>
    have hZero : zeroTraps (rawZIndex π p raw) := by
      by_contra h
      exact hGood (by simp [MeasurementBasis.decode, decodeRawZ, h])
    have hNoZero : ¬ zeroTraps (rawZIndex π p (raw + error)) := by
      intro h
      have hAt := h i
      change ((raw + error + p.x) (π (1, i))) = 0 at hAt
      rw [hShift, show (raw + p.x) (π (1, i)) = 0 from hZero i, zero_add] at hAt
      exact hError hAt
    simp [MeasurementBasis.decode, decodeRawZ, hNoZero]
  | x =>
    have hZero : plusPart (rawXIndex π p raw) = 0 := by
      by_contra h
      exact hGood (by simp [MeasurementBasis.decode, decodeRawX, h])
    have hNoZero : plusPart (rawXIndex π p (raw + error)) ≠ 0 := by
      intro h
      have hAt := congrFun h i
      change ((raw + error + p.z) (π (2, i))) = 0 at hAt
      rw [hShift, show (raw + p.z) (π (2, i)) = 0 from congrFun hZero i, zero_add] at hAt
      exact hError hAt
    simp [MeasurementBasis.decode, decodeRawX, hNoZero]

/-- The accepted mass of the literal Pauli attack followed by the checked decoder. -/
noncomputable def MeasurementBasis.attackedAcceptedMass {Ref : Type*} [Fintype Ref]
    (basis : MeasurementBasis) (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p error : Pad (Fin 3 × Fin (7 ^ v))) (ψ : Bool → Ref → ℂ) : ℝ :=
  ∑ raw, if basis.decode v π p raw = none then 0 else ∑ r,
    ‖basis.amplitude (encrypt (Equiv.refl _) error (encrypt π p (encodeWithTraps v ψ))) raw r‖ ^ 2

theorem attackedAcceptedMass_le {Ref : Type*} [Fintype Ref] (basis : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p error : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (μ : ℝ)
    (hLive : (∑ raw, ∑ r, ‖basis.amplitude (encrypt π p (encodeWithTraps v ψ)) raw r‖ ^ 2) ≤ μ) :
    basis.attackedAcceptedMass v π p error ψ ≤
      if (basis.flipSupport error).map π.symm.toEmbedding ⊆ basis.unchecked then μ else 0 := by
  classical
  let mask := basis.flipMask error
  have hUndo (raw : Block (Fin (7 ^ v))) : raw + mask + mask = raw := by
    funext i
    have h (b : ZMod 2) : b + b = 0 := by decide +revert
    simp only [Pi.add_apply, add_assoc, h, add_zero]
  unfold MeasurementBasis.attackedAcceptedMass
  rw [← Equiv.sum_comp (Equiv.addRight mask)]
  simp only [measurementBasis_pauli_norm]
  change (∑ raw, if basis.decode v π p (raw + mask) = none then 0 else
    ∑ r, ‖basis.amplitude (encrypt π p (encodeWithTraps v ψ)) (raw + mask + mask) r‖ ^ 2) ≤ _
  simp only [hUndo]
  split_ifs with hAvoid
  · refine (Finset.sum_le_sum fun raw _ => ?_).trans hLive
    split_ifs <;> first | rfl | positivity
  · obtain ⟨x, hx, hxFree⟩ := Finset.not_subset.mp hAvoid
    obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hx
    have ht : x.1 = basis.trapSlot := by
      simpa [MeasurementBasis.unchecked, Finset.mem_product] using hxFree
    have hLoc : y = π (basis.trapSlot, x.2) := by
      rw [show (basis.trapSlot, x.2) = x from Prod.ext ht.symm rfl, ← heq]
      exact (Equiv.apply_symm_apply π y).symm
    have hError : mask (π (basis.trapSlot, x.2)) ≠ 0 := by
      rw [← hLoc]
      exact (Finset.mem_filter.mp hy).2
    apply le_of_eq
    refine Finset.sum_eq_zero fun raw _ => ?_
    by_cases hRaw : basis.decode v π p raw = none
    · have hNone (r : Ref) : basis.amplitude (encrypt π p (encodeWithTraps v ψ)) raw r = 0 :=
        decode_zero_amplitude basis v π p ψ raw r hRaw
      split_ifs <;> simp [hNone]
    · rw [if_pos (checked_trap_flipped basis v π p raw mask x.2 hRaw hError)]

/-- The Section 9 high-weight bound for the checked encoded decoders and an actual Pauli
attack. The plaintext and the pad may vary with the secret permutation under the live
mass bound. The error masks are fixed independently of that permutation. -/
theorem highWeightTrapMeasurement_le {Ref : Type*} [Fintype Ref] (basis : MeasurementBasis)
    (v d : ℕ) (error : Pad (Fin 3 × Fin (7 ^ v))) (hWeight : d ≤ (basis.flipSupport error).card)
    (p : Equiv.Perm (Fin 3 × Fin (7 ^ v)) → Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Equiv.Perm (Fin 3 × Fin (7 ^ v)) → Bool → Ref → ℂ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hLive : ∀ π, (∑ raw, ∑ r, ‖basis.amplitude (encrypt π (p π) (encodeWithTraps v (ψ π))) raw r‖ ^ 2) ≤ μ) :
    (Fintype.card (Equiv.Perm (Fin 3 × Fin (7 ^ v))) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Fin 3 × Fin (7 ^ v)), basis.attackedAcceptedMass v π (p π) error (ψ π)) ≤
        μ * (2 / 3 : ℝ) ^ d := by
  rw [← Equiv.sum_comp (Equiv.symmEquiv (Fin 3 × Fin (7 ^ v)) (Fin 3 × Fin (7 ^ v)))]
  refine highWeightMeasurement_mass_le (V := Fin 3 × Fin (7 ^ v)) (7 ^ v) d
    (by simp) (basis.flipSupport error) basis.unchecked
    hWeight (by simpa only [Fintype.card_fin] using unchecked_card (ι := Fin (7 ^ v)) basis) μ hμ
    (fun π => basis.attackedAcceptedMass v π.symm (p π.symm) error (ψ π.symm)) ?_
  intro π
  simpa using (attackedAcceptedMass_le basis v π.symm (p π.symm) error (ψ π.symm) μ (hLive π.symm))

/-- The authentication error at one cut sums over all public-history and Pauli records.
The bound uses a common reference budget and the initial uniform permutation, so the
live states may reflect previous private acceptance checks. -/
theorem highWeightTrapMeasurement_family_le {J Ref : Type*} [Fintype J] [Fintype Ref]
    (v d : ℕ) (basis : J → MeasurementBasis) (error : J → Pad (Fin 3 × Fin (7 ^ v)))
    (hWeight : ∀ j, d ≤ ((basis j).flipSupport (error j)).card)
    (p : J → Equiv.Perm (Fin 3 × Fin (7 ^ v)) → Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : J → Equiv.Perm (Fin 3 × Fin (7 ^ v)) → Bool → Ref → ℂ)
    (μ : J → ℝ) (hNonneg : ∀ j, 0 ≤ μ j) (B : ℝ) (hBudget : ∑ j, μ j ≤ B)
    (hLive : ∀ j π, (∑ raw, ∑ r,
      ‖(basis j).amplitude (encrypt π (p j π) (encodeWithTraps v (ψ j π))) raw r‖ ^ 2) ≤ μ j) :
    (∑ j, (Fintype.card (Equiv.Perm (Fin 3 × Fin (7 ^ v))) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin 3 × Fin (7 ^ v)),
        (basis j).attackedAcceptedMass v π (p j π) (error j) (ψ j π)) ≤ B * (2 / 3 : ℝ) ^ d := by
  calc
    _ ≤ ∑ j, μ j * (2 / 3 : ℝ) ^ d := Finset.sum_le_sum fun j _ =>
      highWeightTrapMeasurement_le (basis j) v d (error j) (hWeight j) (p j) (ψ j)
        (μ j) (hNonneg j) (hLive j)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hBudget (by positivity)

end QSampVerif.TrapCode


