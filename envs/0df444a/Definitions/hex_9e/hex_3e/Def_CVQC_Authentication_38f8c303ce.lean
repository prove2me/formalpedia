-- Prove2me | Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
-- name    : CVQC_Authentication_38f8c303ce
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:19:15.932811+00:00
-- url     : https://prove2.me/theorems/9e3e1c0b-e208-5036-9841-aadfb9c33890
-- title:
--   Low-weight trap events and extended Pauli sign words
-- statement:
--   - **Trap Code Low Weight.** The measured key translation preserves the observed raw report. It changes only the mask for the measured basis.
--   - **Trap Code Pauli Frame.** A logical Pauli in the convention X^x Z^z, acting on a state with arbitrary reference.
--   - **Extended Pauli Matrices.** The actual one-qubit axes satisfy the conjugation relation of the formal group.
--   - **Trap Copy.** Trap and dummy plaintexts in the brickwork trap copy.
--
--   The corresponding formal source files are [Lem_QSampVerif_TrapCodeLowWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeLowWeight.lean), [Lem_QSampVerif_TrapCodePauliFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodePauliFrame.lean), [Lem_QSampVerif_ExtendedPauliMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliMatrices.lean), [Lem_QSampVerif_TrapCopy](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCopy.lean), [Lem_QSampVerif_ExtendedPauliCoordinateSigns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliCoordinateSigns.lean), [Lem_QSampVerif_ExtendedPauliSignWords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliSignWords.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeLowWeight.lean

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

import Definitions.hex_0f.hex_6c.Def_CVQC_Authentication_56177f1584
import Definitions.hex_e1.hex_39.Def_CVQC_Authentication_2ec33d642b
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_dd.hex_d4.Def_CVQC_Authentication_a603d9090f


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCodeLowWeight


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The measured key translation preserves the observed raw report. It changes only the
mask for the measured basis. -/
def MeasurementBasis.translateKey {ι : Type*} (B : MeasurementBasis) (e : Pad ι) (p : Pad ι) : Pad ι :=
  match B with
  | .z => ⟨p.x + e.x, p.z⟩
  | .x => ⟨p.x, p.z + e.z⟩

private theorem cvqcPrivate1_add_self_binary (a : ZMod 2) : a + a = 0 := by decide +revert

private theorem cvqcPrivate1_word_add_self_low {ι : Type*} (a : BinaryWord ι) : a + a = 0 :=
  funext fun i => cvqcPrivate1_add_self_binary (a i)

/-- A bijection on consumed pads, retaining the complete raw report and any spectator key. -/
def MeasurementBasis.translateKeyEquiv {ι : Type*} (B : MeasurementBasis) (e : Pad ι) : Equiv.Perm (Pad ι) :=
  Function.Involutive.toPerm (B.translateKey e) (by
    intro p
    cases p with
    | mk x z =>
      cases B <;> simp [MeasurementBasis.translateKey, add_assoc, cvqcPrivate1_word_add_self_low])

/-- The fixed physical error passes every check on valid words exactly when its unpermuted
flip avoids the measured traps and belongs to the inner check space. -/
def MeasurementBasis.undetectedFlip (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e : Pad (Fin 3 × Fin (7 ^ v))) : Prop :=
  let a := B.flipMask e ∘ π
  (∀ i, a (B.trapSlot, i) = 0) ∧ dataPart a ∈ Steane.checks v

private theorem cvqcPrivate1_strictDecZ_low_shift (v : ℕ) (y a : BinaryWord (Fin (7 ^ v))) (b : Bool)
    (h : strictDecZ (Steane.checks v) y = some b) (ha : Steane.binaryWeight a < 3 ^ v) :
    strictDecZ (Steane.checks v) (y + a) = if a ∈ Steane.checks v then some b else none := by
  let C := Steane.checks v
  have hPred (w : BinaryWord (Fin (7 ^ v))) :
      (∀ z ∈ C, z ⬝ᵥ w = 0) ↔ w ∈ binDual C := Iff.rfl
  change strictDecZ C y = some b at h
  unfold strictDecZ at h ⊢
  by_cases hy : y ∈ binDual C
  · rw [if_pos ((hPred y).2 hy)] at h
    have hB := Option.some.inj h
    have he : y + a ∈ binDual C ↔ a ∈ binDual C :=
      (binDual C).add_mem_iff_right hy
    by_cases hA : a ∈ binDual C
    · have hC : a ∈ C := by
        by_contra hn
        exact (not_le_of_gt ha) ((Steane.logical_binary_distance v).2 ⟨a, hA, hn, rfl⟩)
      rw [if_pos ((hPred (y + a)).2 (he.2 hA)), if_pos hC]
      have hZero : ((fun _ => (1 : ZMod 2)) ⬝ᵥ a) = 0 := by
        simpa [dotProduct] using ((Steane.mem_checks_iff v a).1 hC).2
      rw [dotProduct_add, hZero, add_zero, hB]
    · have hC : a ∉ C := fun hC => hA (Steane.checks_le_binDual v hC)
      rw [if_neg ((hPred (y + a)).not.mpr (he.not.mpr hA)), if_neg hC]
  · rw [if_neg ((hPred y).not.mpr hy)] at h
    cases h

private theorem cvqcPrivate1_strictDecX_eq_Z (v : ℕ) (y : BinaryWord (Fin (7 ^ v))) :
    strictDecX (Steane.checks v) y = strictDecZ (Steane.checks v) y := by
  unfold strictDecX strictDecZ
  rfl

private theorem cvqcPrivate1_dataPart_flipWeight_le (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e : Pad (Fin 3 × Fin (7 ^ v))) :
    Steane.binaryWeight (dataPart (B.flipMask e ∘ π)) ≤ (B.flipSupport e).card := by
  let f : Fin (7 ^ v) ↪ Fin 3 × Fin (7 ^ v) :=
    ⟨fun i => π (0, i), fun _ _ h => congrArg Prod.snd (π.injective h)⟩
  rw [Steane.binaryWeight, ← Finset.card_map f]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

private theorem cvqcPrivate1_flip_index (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) :
    ((raw + B.flipMask p) ∘ π) =
      ((raw + B.flipMask (B.translateKey e p)) ∘ π) + (B.flipMask e ∘ π) := by
  cases B <;> funext i <;>
    simp [MeasurementBasis.flipMask, MeasurementBasis.translateKey, Pi.add_apply,
      add_assoc, cvqcPrivate1_add_self_binary]

private theorem cvqcPrivate1_decode_some_trap_clear {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) (b : Bool) (h : B.decode v π p raw = some b) :
    ∀ j, ((raw + B.flipMask p) ∘ π) (B.trapSlot,j) = 0 := by
  cases B with
  | z =>
    have h' : (if zeroTraps (rawZIndex π p raw)
        then strictDecZ (Steane.checks v) (dataPart (rawZIndex π p raw)) else none) = some b := h
    by_cases hz : zeroTraps (rawZIndex π p raw)
    · exact hz
    · rw [if_neg hz] at h'
      cases h'
  | x =>
    let _ : Decidable (plusPart (rawXIndex π p raw) = 0) := Classical.propDecidable _
    have h' : (if plusPart (rawXIndex π p raw) = 0
        then strictDecX (Steane.checks v) (dataPart (rawXIndex π p raw)) else none) = some b := h
    by_cases hx : plusPart (rawXIndex π p raw) = 0
    · exact congrFun hx
    · rw [if_neg hx] at h'
      cases h'

/-- Two versions of the same original raw report cannot both satisfy
their physical trap checks when the translated flip hits a checked trap.
This criterion is independent of the total Pauli weight. -/
theorem MeasurementBasis.decode_translate_trap_zero {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) (b : Bool) (h : B.decode v π p raw = some b)
    (hTrap : ¬ (B.flipSupport e).map π.symm.toEmbedding ⊆ B.unchecked) :
    B.decode v π (B.translateKey e p) raw = none := by
  cases he : B.decode v π (B.translateKey e p) raw with
  | none => rfl
  | some c =>
    exfalso
    apply hTrap
    have h0 := cvqcPrivate1_decode_some_trap_clear B π p raw b h
    have h1 := cvqcPrivate1_decode_some_trap_clear B π (B.translateKey e p) raw c he
    have hx (j : Fin (7 ^ v)) : B.flipMask e (π (B.trapSlot,j)) = 0 := by
      have hz := congrFun (cvqcPrivate1_flip_index B v π e p raw) (B.trapSlot,j)
      change ((raw + B.flipMask p) ∘ π) (B.trapSlot,j) =
        ((raw + B.flipMask (B.translateKey e p)) ∘ π) (B.trapSlot,j) + B.flipMask e (π (B.trapSlot,j)) at hz
      rw [h0 j,h1 j,zero_add] at hz
      exact hz.symm
    intro x hx'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx'
    change π.symm j ∈ ((Finset.univ : Finset (Fin 3)).erase B.trapSlot).product Finset.univ
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,Finset.mem_univ _⟩
    intro hslot
    have hj' := (Finset.mem_filter.mp hj).2
    apply hj'
    have ha := hx (π.symm j).2
    have hPair : (B.trapSlot,(π.symm j).2) = π.symm j := Prod.ext hslot.symm rfl
    rw [hPair,Equiv.apply_symm_apply] at ha
    exact ha

/-- At a report valid under the translated consumed key, the original low-weight attack
either preserves the same logical bit or rejects. The choice is independent of the report. -/
theorem MeasurementBasis.decode_lowWeight {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) (b : Bool) (hLow : (B.flipSupport e).card < 3 ^ v)
    (h : B.decode v π (B.translateKey e p) raw = some b) :
    B.decode v π p raw = if B.undetectedFlip v π e then some b else none := by
  let y := (raw + B.flipMask (B.translateKey e p)) ∘ π
  let a := B.flipMask e ∘ π
  have hRaw : (raw + B.flipMask p) ∘ π = y + a := cvqcPrivate1_flip_index B v π e p raw
  have hWeight : Steane.binaryWeight (dataPart a) < 3 ^ v :=
    (cvqcPrivate1_dataPart_flipWeight_le B v π e).trans_lt hLow
  let clear (w : Block (Fin (7 ^ v))) := ∀ i, w (B.trapSlot, i) = 0
  have hK (p' : Pad (Fin 3 × Fin (7 ^ v))) :
      B.decode v π p' raw =
        if clear ((raw + B.flipMask p') ∘ π) then
          strictDecZ (Steane.checks v) (dataPart ((raw + B.flipMask p') ∘ π)) else none := by
    cases B with
    | z =>
      unfold MeasurementBasis.decode decodeRawZ
      exact if_congr Iff.rfl rfl rfl
    | x =>
      unfold MeasurementBasis.decode decodeRawX
      letI : Decidable (plusPart (rawXIndex π p' raw) = 0) := Classical.propDecidable _
      exact if_congr funext_iff (cvqcPrivate1_strictDecX_eq_Z v _) rfl
  rw [hK] at h
  change (if clear y then strictDecZ (Steane.checks v) (dataPart y) else none) = some b at h
  by_cases ht : clear y
  · rw [if_pos ht] at h
    have hCheck : clear (y + a) ↔ clear a := by
      exact forall_congr' fun j => by
        change y (B.trapSlot, j) + a (B.trapSlot, j) = 0 ↔ _
        rw [ht j, zero_add]
    rw [hK, hRaw]
    have hData : dataPart (y + a) = dataPart y + dataPart a := rfl
    have hUndetect : B.undetectedFlip v π e ↔ clear a ∧ dataPart a ∈ Steane.checks v := Iff.rfl
    by_cases ha : clear a
    · rw [if_pos (hCheck.2 ha), hData, cvqcPrivate1_strictDecZ_low_shift v (dataPart y) (dataPart a) b h hWeight]
      simp only [hUndetect, ha, true_and]
    · rw [if_neg (hCheck.not.mpr ha), if_neg (hUndetect.not.mpr (fun h => ha h.1))]
  · rw [if_neg ht] at h
    cases h

/-- The removed Pauli contributes this branch phase. It has no effect on the retained
density, even when the measured block is entangled with a reference. -/
def MeasurementBasis.reportPhase {ι : Type*} [Fintype ι] (B : MeasurementBasis)
    (e p : Pad ι) (raw : BinaryWord ι) : ℂ :=
  match B with
  | .z => sign (e.z ⬝ᵥ (raw + e.x))
  | .x => sign ((raw ⬝ᵥ e.x) + (e.z ⬝ᵥ p.x))

theorem MeasurementBasis.reportPhase_unit {ι : Type*} [Fintype ι] (B : MeasurementBasis)
    (e p : Pad ι) (raw : BinaryWord ι) :
    B.reportPhase e p raw * star (B.reportPhase e p raw) = 1 := by
  have h (a : ZMod 2) : sign a * star (sign a) = 1 := by
    by_cases h : a = 0 <;> simp [sign, h]
  cases B <;> exact h _

/-- Translate the consumed key through the actual Pauli, keeping the same raw report. -/
theorem MeasurementBasis.amplitude_translateKey {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (B : MeasurementBasis) (π : Equiv.Perm ι) (e p : Pad ι)
    (φ : BinaryWord ι → Ref → ℂ) (raw : BinaryWord ι) (r : Ref) :
    B.amplitude (encrypt (Equiv.refl _) e (encrypt π p φ)) raw r =
      B.reportPhase e p raw * B.amplitude (encrypt π (B.translateKey e p) φ) raw r := by
  cases B
  · have h : raw + e.x + p.x = raw + (p.x + e.x) := by abel
    simp only [MeasurementBasis.amplitude, MeasurementBasis.reportPhase, MeasurementBasis.translateKey,
      encrypt, rawZIndex, Function.comp_id, Equiv.coe_refl, h]
  · have h : raw + e.z + p.z = raw + (p.z + e.z) := by abel
    simp only [MeasurementBasis.amplitude, MeasurementBasis.reportPhase,
      MeasurementBasis.translateKey, fourier_encrypt, rawXIndex, Equiv.coe_refl,
      Function.comp_id, h, add_dotProduct, sign_add]
    ring

private theorem MeasurementBasis.cvqcPrivate1_amplitude_of_rejected {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (r : Ref)
    (h : B.decode v π p raw = none) :
    B.amplitude (encrypt π p (encodeWithTraps v ψ)) raw r = 0 := by
  cases B
  · change decodeRawZ (strictDecZ (Steane.checks v)) π p raw = none at h
    change encrypt π p (encodeWithTraps v ψ) raw r = 0
    rw [decodeRawZ_branch, h]
  · change decodeRawX (strictDecX (Steane.checks v)) π p raw = none at h
    change fourier (encrypt π p (encodeWithTraps v ψ)) raw r = 0
    rw [decodeRawX_branch, h]

/-- The fine raw record is kept in the attacked and honest executions. For a low-weight
Pauli its decoded branch density is precisely the honest raw-record branch with the
translated consumed key, or zero if the fixed flip fails the checks. -/
theorem MeasurementBasis.rawDensity_lowWeight {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (b : Bool) (r s : Ref)
    (hLow : (B.flipSupport e).card < 3 ^ v) :
    let attacked := B.amplitude (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) raw
    let p' := B.translateKey e p
    let honest := B.amplitude (encrypt π p' (encodeWithTraps v ψ)) raw
    (if B.decode v π p raw = some b then attacked r * star (attacked s) else 0) =
      if B.undetectedFlip v π e ∧ B.decode v π p' raw = some b then honest r * star (honest s) else 0 := by
  dsimp only
  let p' := B.translateKey e p
  let f := B.amplitude (encrypt π p' (encodeWithTraps v ψ)) raw
  let z := B.reportPhase e p raw
  have hz := B.reportPhase_unit e p raw
  have he : (z * f r) * star (z * f s) = f r * star (f s) := by
    rw [star_mul]
    calc
      _ = (z * star z) * (f r * star (f s)) := by ring
      _ = _ := by rw [hz, one_mul]
  simp only [B.amplitude_translateKey]
  change (if B.decode v π p raw = some b then (z * f r) * star (z * f s) else 0) =
    if B.undetectedFlip v π e ∧ B.decode v π p' raw = some b then f r * star (f s) else 0
  rw [he]
  cases hd : B.decode v π p' raw with
  | none =>
    have hr : f r = 0 := B.cvqcPrivate1_amplitude_of_rejected v π p' ψ raw r hd
    simp [hr]
  | some t =>
    have hdec := B.decode_lowWeight π e p raw t hLow hd
    by_cases hOk : B.undetectedFlip v π e <;>
      simp [hdec, hOk]


/-- The two independently uniform binary masks comprise the entire pad register. -/
def padComponents (ι : Type*) : BinaryWord ι × BinaryWord ι ≃ Pad ι where
  toFun x := ⟨x.1, x.2⟩
  invFun p := (p.x, p.z)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Subnormalized retained density for one prescribed raw report and decoded bit. -/
noncomputable def MeasurementBasis.decodedDensity {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (φ : Block (Fin (7 ^ v)) → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (b : Bool) (r s : Ref) : ℂ :=
  if B.decode v π p raw = some b then B.amplitude φ raw r * star (B.amplitude φ raw s) else 0

/-- Averaging only the consumed pad gives the same complete retained raw-record
instrument as the identity Pauli if the fixed low-weight flip passes. -/
theorem MeasurementBasis.sumDecodedDensity_lowWeight {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (b : Bool) (r s : Ref)
    (hLow : (B.flipSupport e).card < 3 ^ v) :
    (∑ xy : Block (Fin (7 ^ v)) × Block (Fin (7 ^ v)),
      let p := padComponents _ xy
      B.decodedDensity v π p (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) raw b r s) =
      if B.undetectedFlip v π e then
        ∑ xy : Block (Fin (7 ^ v)) × Block (Fin (7 ^ v)),
          let p := padComponents _ xy
          B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) raw b r s
      else 0 := by
  let I := Fin 3 × Fin (7 ^ v)
  let z : Pad I → ℂ := fun p => B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) raw b r s
  let t := (padComponents I).trans ((B.translateKeyEquiv e).trans (padComponents I).symm)
  have h (p : Pad I) :
      B.decodedDensity v π p (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) raw b r s =
        if B.undetectedFlip v π e then z (B.translateKey e p) else 0 := by
    dsimp only [z, MeasurementBasis.decodedDensity]
    rw [B.rawDensity_lowWeight v π e p ψ raw b r s hLow]
    by_cases h : B.undetectedFlip v π e <;> simp only [h, true_and, false_and, if_true, if_false]
  simp only [h]
  by_cases hdet : B.undetectedFlip v π e
  · simp only [hdet, if_true]
    exact Equiv.sum_comp t (fun xy => z (padComponents I xy))
  · simp [hdet]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCodePauliFrame


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- A logical Pauli in the convention X^x Z^z, acting on a state with arbitrary reference. -/
noncomputable def logicalFrame {Ref : Type*} (x z : Bool) (ψ : Bool → Ref → ℂ)
    (a : Bool) (r : Ref) : ℂ :=
  (if z && xor a x then -1 else 1) * ψ (xor a x) r

/-- Apply a Pauli mask to every data coordinate and none of the traps. -/
def dataMask {ι : Type*} (b : Bool) : Block ι :=
  fun j => if j.1 = 0 ∧ b = true then 1 else 0

/-- Move the logical-frame mask into its corresponding physical ciphertext coordinates. -/
def logicalPhysicalMask {ι : Type*} (π : Equiv.Perm (Fin 3 × ι)) (b : Bool) : Block ι :=
  dataMask b ∘ π.symm

/-- Update only the physical data positions of the trap-code key. -/
def absorbLogicalFrame {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (p : Pad (Fin 3 × ι)) (x z : Bool) : Pad (Fin 3 × ι) :=
  ⟨p.x + logicalPhysicalMask π x, p.z + logicalPhysicalMask π z⟩

private theorem cvqcPrivate2_encodeWithTraps_coset {Ref : Type*} (v : ℕ)
    (ψ : Bool → Ref → ℂ) (a : Block (Fin (7 ^ v))) (r : Ref) :
    encodeWithTraps v ψ a r =
      if zeroTraps a ∧ dataPart a ∈ binDual (Steane.checks v) then
        plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          ψ (CSS.logicalParity (dataPart a)) r else 0 := by
  unfold encodeWithTraps
  by_cases ht : zeroTraps a
  · by_cases hc : dataPart a ∈ binDual (Steane.checks v)
    · simp only [ht, hc, true_and, if_true, CSS.logicalState_amplitude, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, mul_assoc]
    · simp [ht, hc, CSS.logicalState_amplitude]
  · simp [ht]

private theorem cvqcPrivate2_zeroTraps_add_dataMask {ι : Type*} (a : Block ι) (x : Bool) :
    zeroTraps (a + dataMask x) ↔ zeroTraps a := by
  simp [zeroTraps, dataMask]

private theorem cvqcPrivate2_dataPart_add_dataMask {ι : Type*} (a : Block ι) (x : Bool) :
    dataPart (a + dataMask x) = dataPart a + (fun _ => if x then 1 else 0) := by
  funext i
  simp [dataPart, dataMask]

private theorem cvqcPrivate2_dataMask_dual (v : ℕ) (a : Block (Fin (7 ^ v))) (x : Bool) :
    dataPart (a + dataMask x) ∈ binDual (Steane.checks v) ↔
      dataPart a ∈ binDual (Steane.checks v) := by
  rw [cvqcPrivate2_dataPart_add_dataMask]
  cases x
  · simp only [Bool.false_eq_true, if_false, ← Pi.zero_def, add_zero]
  · exact (binDual (Steane.checks v)).add_mem_iff_left (Steane.allOnes_is_logical v).1

private theorem cvqcPrivate2_logicalParity_add_uniform (v : ℕ)
    (a : BinaryWord (Fin (7 ^ v))) (x : Bool) :
    CSS.logicalParity (a + fun _ => if x then 1 else 0) = xor (CSS.logicalParity a) x := by
  cases x
  · simp only [Bool.false_eq_true, if_false, ← Pi.zero_def, add_zero, Bool.xor_false]
  · have h (s : ZMod 2) : decide (s + 1 = 1) = xor (decide (s = 1)) true := by decide +revert
    change decide ((∑ i : Fin (7 ^ v), (a + (fun _ => 1 : BinaryWord (Fin (7 ^ v)))) i) = 1) =
      xor (decide ((∑ i, a i) = 1)) true
    simpa [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_pow,
      show (7 : ZMod 2) = 1 by decide] using h (∑ i, a i)

private theorem cvqcPrivate2_dataMask_dot {ι : Type*} [Fintype ι] (z : Bool) (a : Block ι) :
    dataMask z ⬝ᵥ a = if z then ∑ i, dataPart a i else 0 := by
  cases z <;>
    simp [dataMask, dataPart, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]

private theorem cvqcPrivate2_dataMask_phase {ι : Type*} [Fintype ι] (z : Bool) (a : Block ι)
    :
    sign (dataMask z ⬝ᵥ a) =
      if z && decide ((∑ i, dataPart a i) = 1) then -1 else 1 := by
  rw [cvqcPrivate2_dataMask_dot]
  have hs (s : ZMod 2) : sign s = if s = 1 then -1 else 1 := by
    have hb : s = 0 ∨ s = 1 := by decide +revert
    rcases hb with rfl | rfl <;> simp
  cases z <;> simp [hs]

private theorem cvqcPrivate2_encodeWithTraps_frame {Ref : Type*} (v : ℕ) (x z : Bool)
    (ψ : Bool → Ref → ℂ) (a : Block (Fin (7 ^ v))) (r : Ref) :
    encodeWithTraps v (logicalFrame x z ψ) a r =
      encrypt (Equiv.refl (Fin 3 × Fin (7 ^ v))) ⟨dataMask x, dataMask z⟩
        (encodeWithTraps v ψ) a r := by
  unfold encrypt
  change encodeWithTraps v (logicalFrame x z ψ) a r =
    sign (dataMask z ⬝ᵥ (a + dataMask x)) * encodeWithTraps v ψ (a + dataMask x) r
  rw [cvqcPrivate2_encodeWithTraps_coset, cvqcPrivate2_encodeWithTraps_coset, cvqcPrivate2_zeroTraps_add_dataMask, cvqcPrivate2_dataMask_dual]
  by_cases ht : zeroTraps a ∧ dataPart a ∈ binDual (Steane.checks v)
  · simp only [if_pos ht]
    have hpar :
        CSS.logicalParity (dataPart (a + dataMask x)) = xor (CSS.logicalParity (dataPart a)) x := by
      rw [cvqcPrivate2_dataPart_add_dataMask, cvqcPrivate2_logicalParity_add_uniform]
    have hphase : sign (dataMask z ⬝ᵥ (a + dataMask x)) =
        if z && CSS.logicalParity (dataPart (a + dataMask x)) then -1 else 1 :=
      cvqcPrivate2_dataMask_phase z (a + dataMask x)
    rw [hphase, hpar]
    unfold logicalFrame
    ring
  · simp [ht]

private theorem cvqcPrivate2_physicalMask_unpermute {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (x : Bool) : logicalPhysicalMask π x ∘ π = dataMask x := by
  funext i
  simp [logicalPhysicalMask]

private theorem cvqcPrivate2_dotProduct_logicalPhysicalMask {ι : Type*} [Fintype ι]
    (π : Equiv.Perm (Fin 3 × ι)) (z : Bool) (a : Block ι) :
    logicalPhysicalMask π z ⬝ᵥ a = dataMask z ⬝ᵥ (a ∘ π) := by
  unfold dotProduct
  rw [← Equiv.sum_comp π]
  simp [logicalPhysicalMask]

/-- The verifier can absorb a logical Pauli into its key. Its only amplitude effect outside
the specified encrypted output is a global phase from the physical Pauli product. -/
theorem encrypt_encodeWithTraps_frame {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (x z : Bool) (ψ : Bool → Ref → ℂ) (a : Block (Fin (7 ^ v))) (r : Ref) :
    encrypt π p (encodeWithTraps v (logicalFrame x z ψ)) a r =
      sign (p.z ⬝ᵥ logicalPhysicalMask π x) *
        encrypt π (absorbLogicalFrame π p x z) (encodeWithTraps v ψ) a r := by
  have he : encodeWithTraps v (logicalFrame x z ψ) =
      encrypt (Equiv.refl _) ⟨dataMask x, dataMask z⟩ (encodeWithTraps v ψ) := by
    funext b t
    exact cvqcPrivate2_encodeWithTraps_frame v x z ψ b t
  rw [he]
  unfold encrypt
  let dx := logicalPhysicalMask π x
  let dz := logicalPhysicalMask π z
  let w := a + p.x
  change sign (p.z ⬝ᵥ w) *
      (sign (dataMask z ⬝ᵥ (w ∘ π + dataMask x)) *
        encodeWithTraps v ψ (w ∘ π + dataMask x) r) =
    sign (p.z ⬝ᵥ dx) *
      (sign ((p.z + dz) ⬝ᵥ (a + (p.x + dx))) *
        encodeWithTraps v ψ ((a + (p.x + dx)) ∘ π) r)
  have hw : a + (p.x + dx) = w + dx := (add_assoc a p.x dx).symm
  have hp : (w + dx) ∘ π = w ∘ π + dataMask x := by
    funext i
    simp [dx, logicalPhysicalMask]
  have hdouble (u : ZMod 2) : u + u = 0 := by decide +revert
  have hexp : (p.z ⬝ᵥ w) + dz ⬝ᵥ (w + dx) =
      (p.z ⬝ᵥ dx) + (p.z + dz) ⬝ᵥ (w + dx) := by
    rw [add_dotProduct, dotProduct_add p.z w dx, ← add_assoc (p.z ⬝ᵥ dx),
      add_left_comm (p.z ⬝ᵥ dx) (p.z ⬝ᵥ w), hdouble, add_zero]
  rw [hw, hp, ← mul_assoc, ← mul_assoc, ← sign_add, ← sign_add, ← hp,
    ← cvqcPrivate2_dotProduct_logicalPhysicalMask]
  exact congrArg (fun t => sign t * encodeWithTraps v ψ ((w + dx) ∘ π) r) hexp

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliMatrices


set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

private theorem cvqcPrivate3_pauliX_square : pauliX * pauliX = 1 := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]

private theorem cvqcPrivate3_pauliY_square : pauliY * pauliY = 1 := by
  ext a b
  cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply, Complex.I_mul_I]

private theorem cvqcPrivate3_pauliZ_square : pauliZ * pauliZ = 1 := by
  ext a b
  cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply]

private theorem cvqcPrivate3_y_x_anticommute : pauliY * pauliX = -(pauliX * pauliY) := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, pauliY, Matrix.mul_apply]

theorem x_z_anticommute : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, pauliZ, Matrix.mul_apply]

private theorem cvqcPrivate3_y_z_anticommute : pauliZ * pauliY = -(pauliY * pauliZ) := by
  ext a b
  cases a <;> cases b <;> simp [pauliY, pauliZ, Matrix.mul_apply]

theorem g_z_anticommute : pauliZ * sourceAxisG = -(sourceAxisG * pauliZ) := by
  simp only [sourceAxisG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    x_z_anticommute, cvqcPrivate3_y_z_anticommute, ← neg_add, smul_neg]

private theorem cvqcPrivate3_scale_squared : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]

theorem g_square : sourceAxisG * sourceAxisG = 1 := by
  have h : (pauliY + pauliX) * (pauliY + pauliX) = (1 : Matrix Bool Bool ℂ) + 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, cvqcPrivate3_pauliY_square, cvqcPrivate3_pauliX_square, cvqcPrivate3_y_x_anticommute]
    abel
  rw [sourceAxisG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, cvqcPrivate3_scale_squared]
  module

theorem derived_y : Complex.I • (pauliX * pauliZ) = pauliY := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

/-- The actual one-qubit axes satisfy the conjugation relation of the formal group. -/
theorem g_conjugates_x : sourceAxisG * pauliX * sourceAxisG = Complex.I • (pauliX * pauliZ) := by
  have hXX : (pauliY * pauliX) * pauliX = pauliY := by rw [Matrix.mul_assoc, cvqcPrivate3_pauliX_square, Matrix.mul_one]
  have hYX : (pauliY * pauliX) * pauliY = -pauliX := by
    rw [cvqcPrivate3_y_x_anticommute, Matrix.neg_mul, Matrix.mul_assoc, cvqcPrivate3_pauliY_square, Matrix.mul_one]
  have h : ((pauliY + pauliX) * pauliX) * (pauliY + pauliX) = pauliY + pauliY := by
    simp only [Matrix.mul_add, Matrix.add_mul, hXX, hYX, cvqcPrivate3_pauliX_square, Matrix.one_mul]
    abel
  rw [sourceAxisG, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, cvqcPrivate3_scale_squared, derived_y]
  module

theorem derived_f : Complex.I • (sourceAxisG * pauliZ) = sourceAxisF := by
  ext a b
  cases a <;> cases b <;>
    simp [sourceAxisG, sourceAxisF, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;>
    linear_combination (Complex.I_sq) * (↑(Real.sqrt 2) : ℂ)⁻¹

private def cvqcPrivate3_bitGate (U : Matrix Bool Bool ℂ) (b : Bool) : Matrix Bool Bool ℂ := if b then U else 1

private theorem cvqcPrivate3_bitGate_mul (U : Matrix Bool Bool ℂ) (hU : U * U = 1) (b c : Bool) :
    cvqcPrivate3_bitGate U b * cvqcPrivate3_bitGate U c = cvqcPrivate3_bitGate U (xor b c) := by
  cases b <;> cases c <;> simp [cvqcPrivate3_bitGate, hU]

private def cvqcPrivate3_minusSign (b : Bool) : ℂ := if b then -1 else 1

private theorem cvqcPrivate3_z_through_x (z x : Bool) :
    cvqcPrivate3_bitGate pauliZ z * cvqcPrivate3_bitGate pauliX x = cvqcPrivate3_minusSign (z && x) • (cvqcPrivate3_bitGate pauliX x * cvqcPrivate3_bitGate pauliZ z) := by
  cases z <;> cases x <;> simp [cvqcPrivate3_bitGate, cvqcPrivate3_minusSign, x_z_anticommute]

private theorem cvqcPrivate3_z_through_g (z g : Bool) :
    cvqcPrivate3_bitGate pauliZ z * cvqcPrivate3_bitGate sourceAxisG g =
      cvqcPrivate3_minusSign (z && g) • (cvqcPrivate3_bitGate sourceAxisG g * cvqcPrivate3_bitGate pauliZ z) := by
  cases z <;> cases g <;> simp [cvqcPrivate3_bitGate, cvqcPrivate3_minusSign, g_z_anticommute]

private def cvqcPrivate3_gThroughXPhase (b : Bool) : ℂ := if b then -Complex.I else 1

private theorem cvqcPrivate3_g_through_x (g x : Bool) :
    cvqcPrivate3_bitGate sourceAxisG g * cvqcPrivate3_bitGate pauliX x = cvqcPrivate3_gThroughXPhase (g && x) •
      (cvqcPrivate3_bitGate pauliX x * cvqcPrivate3_bitGate sourceAxisG g * cvqcPrivate3_bitGate pauliZ (g && x)) := by
  have h : sourceAxisG * pauliX = (-Complex.I) • (pauliX * sourceAxisG * pauliZ) := by
    calc
      _ = (sourceAxisG * pauliX * sourceAxisG) * sourceAxisG := by
        rw [Matrix.mul_assoc (sourceAxisG * pauliX), g_square, Matrix.mul_one]
      _ = _ := by
        rw [g_conjugates_x, Matrix.smul_mul, Matrix.mul_assoc pauliX, g_z_anticommute, Matrix.mul_neg,
          smul_neg, ← neg_smul, ← Matrix.mul_assoc]
  cases g <;> cases x <;> simp [cvqcPrivate3_bitGate, cvqcPrivate3_gThroughXPhase, h]

/-- The defining matrices for the three exponents of one normal-form letter. -/
noncomputable def letterOperator (a : ExtendedPauliLetter) : Matrix Bool Bool ℂ :=
  cvqcPrivate3_bitGate pauliX a.x * cvqcPrivate3_bitGate sourceAxisG a.g * cvqcPrivate3_bitGate pauliZ a.z

theorem letterOperator_identity : letterOperator ExtendedPauliLetter.identity = 1 := by
  simp [letterOperator, cvqcPrivate3_bitGate, ExtendedPauliLetter.identity]

theorem letterOperator_unitary (a : ExtendedPauliLetter) : (letterOperator a)ᴴ * letterOperator a = 1 := by
  have hX : pauliXᴴ = pauliX := by
    ext x y
    cases x <;> cases y <;> simp [pauliX]
  have hZ : pauliZᴴ = pauliZ := by
    ext x y
    cases x <;> cases y <;> simp [pauliZ]
  have hG : sourceAxisGᴴ = sourceAxisG := by
    ext x y
    cases x <;> cases y <;> simp [sourceAxisG, pauliX, pauliY, Complex.real_smul, Complex.conj_ofReal]
  have hMul (U V : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
    calc
      _ = Vᴴ * ((Uᴴ * U) * V) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, hV]
  unfold letterOperator
  apply hMul
  · apply hMul
    · cases a.x <;> simp [cvqcPrivate3_bitGate, hX, cvqcPrivate3_pauliX_square]
    · cases a.g <;> simp [cvqcPrivate3_bitGate, hG, g_square]
  · cases a.z <;> simp [cvqcPrivate3_bitGate, hZ, cvqcPrivate3_pauliZ_square]

/-- The central powers in the defining representation. -/
noncomputable def centralCoefficient (p : ZMod 4) : ℂ := Complex.I ^ p.val

private theorem cvqcPrivate3_i_four : Complex.I ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]
  norm_num

theorem centralCoefficient_add (p q : ZMod 4) :
    centralCoefficient (p + q) = centralCoefficient p * centralCoefficient q := by
  rw [centralCoefficient, ZMod.val_add, ← pow_eq_pow_mod (p.val + q.val) cvqcPrivate3_i_four, pow_add]
  rfl

private theorem cvqcPrivate3_letter_phase (a b : ExtendedPauliLetter) :
    (cvqcPrivate3_minusSign (a.z && b.x) * cvqcPrivate3_minusSign (a.z && b.g)) *
        (cvqcPrivate3_gThroughXPhase (a.g && b.x) * cvqcPrivate3_minusSign (a.g && b.x && b.g)) =
      centralCoefficient (a.phaseTwist b) := by
  rcases a with ⟨ax, ag, az⟩
  rcases b with ⟨bx, bg, bz⟩
  cases ag <;> cases az <;> cases bx <;> cases bg <;>
    norm_num [cvqcPrivate3_minusSign, cvqcPrivate3_gThroughXPhase, centralCoefficient, ExtendedPauliLetter.phaseTwist,
      ZMod.val_natCast, show (2 : ZMod 4).val = 2 by decide, show (3 : ZMod 4).val = 3 by decide,
      show (4 : ZMod 4).val = 0 by decide, show (5 : ZMod 4).val = 1 by decide,
      show (9 : ZMod 4).val = 1 by decide, pow_succ, Complex.I_mul_I]

/-- The physical matrices realize the exact multiplication table, including
the central cocycle retained by the extended Pauli normal form. -/
theorem letterOperator_mul (a b : ExtendedPauliLetter) :
    letterOperator a * letterOperator b = centralCoefficient (a.phaseTwist b) • letterOperator (a.product b) := by
  let X := cvqcPrivate3_bitGate pauliX
  let G := cvqcPrivate3_bitGate sourceAxisG
  let Z := cvqcPrivate3_bitGate pauliZ
  let d := a.g && b.x
  let c := cvqcPrivate3_minusSign (a.z && b.x) * cvqcPrivate3_minusSign (a.z && b.g)
  let e := cvqcPrivate3_gThroughXPhase d * cvqcPrivate3_minusSign (d && b.g)
  have hFirst : Z a.z * (X b.x * G b.g) = c • (X b.x * G b.g * Z a.z) := by
    rw [← Matrix.mul_assoc, cvqcPrivate3_z_through_x, Matrix.smul_mul, Matrix.mul_assoc,
      cvqcPrivate3_z_through_g, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
  have hSecond : G a.g * (X b.x * G b.g) = e • (X b.x * (G a.g * G b.g) * Z d) := by
    rw [← Matrix.mul_assoc, cvqcPrivate3_g_through_x, Matrix.smul_mul, Matrix.mul_assoc,
      cvqcPrivate3_z_through_g, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [X, G, Z, d, Matrix.mul_assoc]
  change (X a.x * G a.g * Z a.z) * (X b.x * G b.g * Z b.z) = _
  calc
    _ = X a.x * G a.g * (Z a.z * (X b.x * G b.g)) * Z b.z := by simp only [Matrix.mul_assoc]
    _ = c • (X a.x * (G a.g * (X b.x * G b.g)) * Z a.z * Z b.z) := by
      rw [hFirst, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc]
    _ = (c * e) • ((X a.x * X b.x) * (G a.g * G b.g) * ((Z d * Z a.z) * Z b.z)) := by
      rw [hSecond, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      congr 1
      simp only [Matrix.mul_assoc]
    _ = _ := by
      have hz : xor (xor d a.z) b.z = xor (xor a.z b.z) d := by
        cases d <;> cases a.z <;> cases b.z <;> decide
      rw [cvqcPrivate3_letter_phase a b]
      simp only [X, G, Z, cvqcPrivate3_bitGate_mul pauliX cvqcPrivate3_pauliX_square, cvqcPrivate3_bitGate_mul sourceAxisG g_square,
        cvqcPrivate3_bitGate_mul pauliZ cvqcPrivate3_pauliZ_square, hz, ExtendedPauliLetter.product, letterOperator]
      rfl

private noncomputable def cvqcPrivate3_tensorLetters {n : ℕ} (L : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ := Matrix.of fun x y => ∏ i, L i (x i) (y i)

private theorem cvqcPrivate3_tensorLetters_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    cvqcPrivate3_tensorLetters A * cvqcPrivate3_tensorLetters B = cvqcPrivate3_tensorLetters fun i => A i * B i := by
  ext x y
  simp only [cvqcPrivate3_tensorLetters, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

private theorem cvqcPrivate3_tensorLetters_one (n : ℕ) : cvqcPrivate3_tensorLetters (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [cvqcPrivate3_tensorLetters]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private theorem cvqcPrivate3_tensorLetters_smul {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix Bool Bool ℂ) :
    cvqcPrivate3_tensorLetters (fun i => c i • A i) = (∏ i, c i) • cvqcPrivate3_tensorLetters A := by
  ext x y
  simp only [cvqcPrivate3_tensorLetters, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private theorem cvqcPrivate3_centralCoefficient_sum {ι : Type*} [Fintype ι] (p : ι → ZMod 4) :
    centralCoefficient (∑ i, p i) = ∏ i, centralCoefficient (p i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [centralCoefficient]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, centralCoefficient_add, ih]

/-- The tensor-product defining representation of the extended Pauli group. -/
noncomputable def definingRepresentation {n : ℕ} (a : ExtendedPauli n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  centralCoefficient a.phase • cvqcPrivate3_tensorLetters fun i => letterOperator (a.word i)

theorem definingRepresentation_one (n : ℕ) : definingRepresentation (1 : ExtendedPauli n) = 1 := by
  change centralCoefficient 0 • cvqcPrivate3_tensorLetters (fun _ : Fin n => letterOperator ExtendedPauliLetter.identity) = 1
  simp [centralCoefficient, letterOperator_identity, cvqcPrivate3_tensorLetters_one]

theorem definingRepresentation_mul {n : ℕ} (a b : ExtendedPauli n) :
    definingRepresentation (a * b) = definingRepresentation a * definingRepresentation b := by
  simp only [definingRepresentation, mul_phase, mul_word, centralCoefficient_add, cvqcPrivate3_centralCoefficient_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, cvqcPrivate3_tensorLetters_mul, letterOperator_mul, cvqcPrivate3_tensorLetters_smul]
  congr 1
  ring

theorem definingRepresentation_unitary {n : ℕ} (a : ExtendedPauli n) :
    (definingRepresentation a)ᴴ * definingRepresentation a = 1 := by
  have hScalar : centralCoefficient a.phase * star (centralCoefficient a.phase) = 1 := by
    have hNorm : ‖centralCoefficient a.phase‖ = 1 := by simp [centralCoefficient, norm_pow]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
    norm_num
  have hAdj (A : Fin n → Matrix Bool Bool ℂ) :
      (cvqcPrivate3_tensorLetters A)ᴴ = cvqcPrivate3_tensorLetters fun i => (A i)ᴴ := by
    ext x y
    simp only [cvqcPrivate3_tensorLetters, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  simp only [definingRepresentation, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hScalar, one_smul, hAdj, cvqcPrivate3_tensorLetters_mul, letterOperator_unitary, cvqcPrivate3_tensorLetters_one]

theorem definingRepresentation_central {n : ℕ} (p : ZMod 4) :
    definingRepresentation (central n p) = centralCoefficient p • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  simp [definingRepresentation, central, letterOperator_identity, cvqcPrivate3_tensorLetters_one]

private noncomputable def cvqcPrivate3_letterBase (a : ExtendedPauliLetter) : ℂ :=
  if a.g then (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) else 1

private def cvqcPrivate3_letterRatio (a : ExtendedPauliLetter) : ℂ :=
  (if a.g then -Complex.I else 1) * cvqcPrivate3_minusSign a.z

private theorem cvqcPrivate3_letterBase_ne_zero (a : ExtendedPauliLetter) : cvqcPrivate3_letterBase a ≠ 0 := by
  have hS : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))
  have hI : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
  cases hg : a.g <;> simp [cvqcPrivate3_letterBase, hg, hS, hI]

private theorem cvqcPrivate3_letter_entry (a : ExtendedPauliLetter) (x y : Bool) :
    letterOperator a x y = if x = xor (xor a.x a.g) y then
      cvqcPrivate3_letterBase a * (if y then cvqcPrivate3_letterRatio a else 1) else 0 := by
  rcases a with ⟨a, g, z⟩
  cases a <;> cases g <;> cases z <;> cases x <;> cases y <;>
    simp [letterOperator, cvqcPrivate3_bitGate, sourceAxisG, pauliX, pauliY, pauliZ, cvqcPrivate3_letterBase, cvqcPrivate3_letterRatio,
      cvqcPrivate3_minusSign, Matrix.mul_apply, Complex.real_smul, Complex.ofReal_inv] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem cvqcPrivate3_letterRatio_eq_one (a : ExtendedPauliLetter) (h : cvqcPrivate3_letterRatio a = 1) :
    a.g = false ∧ a.z = false := by
  rcases a with ⟨_, g, z⟩
  have hre := congrArg Complex.re h
  cases g <;> cases z <;> norm_num [cvqcPrivate3_letterRatio, cvqcPrivate3_minusSign] at hre <;> exact ⟨rfl, rfl⟩

/-- The defining representation is faithful. Support identifies each wire's
binary shift, and the phase ratio on a single excited coordinate identifies G and Z. -/
theorem definingRepresentation_injective (n : ℕ) :
    Function.Injective (definingRepresentation (n := n)) := by
  have hKernel (a : ExtendedPauli n) (ha : definingRepresentation a = 1) : a = 1 := by
    let zero : Qubits n := fun _ => false
    let shift (y : Qubits n) : Qubits n := fun i => xor (xor (a.word i).x (a.word i).g) (y i)
    let base := centralCoefficient a.phase * ∏ i, cvqcPrivate3_letterBase (a.word i)
    have hEntry (y : Qubits n) : definingRepresentation a (shift y) y =
        base * ∏ i, if y i then cvqcPrivate3_letterRatio (a.word i) else 1 := by
      simp only [definingRepresentation, cvqcPrivate3_tensorLetters, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, cvqcPrivate3_letter_entry, shift, if_true, Finset.prod_mul_distrib, base, mul_assoc]
    have hAtZero : definingRepresentation a (shift zero) zero = base := by
      simpa only [zero, Bool.false_eq_true, if_false, Finset.prod_const_one, mul_one] using hEntry zero
    have hBase : base ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ Complex.I_ne_zero
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => cvqcPrivate3_letterBase_ne_zero _
    have hZero : shift zero = zero := by
      by_contra h
      rw [ha, Matrix.one_apply_ne h] at hAtZero
      exact hBase hAtZero.symm
    have hAtOne : base = 1 := by simpa only [ha, hZero, Matrix.one_apply_eq] using hAtZero.symm
    have hShift (y : Qubits n) : shift y = y := by
      funext i
      have hi := congrFun hZero i
      change xor (xor (a.word i).x (a.word i).g) false = false at hi
      change xor (xor (a.word i).x (a.word i).g) (y i) = y i
      simp only [Bool.xor_false] at hi
      rw [hi, Bool.false_xor]
    have hLetter (i : Fin n) : a.word i = ExtendedPauliLetter.identity := by
      let y := Function.update zero i true
      have hProduct : (∏ j, if y j then cvqcPrivate3_letterRatio (a.word j) else 1) = cvqcPrivate3_letterRatio (a.word i) := by
        rw [Finset.prod_eq_single i]
        · simp [y]
        · intro j _ hj
          simp [y, zero, Function.update_of_ne hj]
        · simp
      have hRatio := hEntry y
      rw [hProduct, hShift y, ha, Matrix.one_apply_eq, hAtOne, one_mul] at hRatio
      obtain ⟨hg, hz⟩ := cvqcPrivate3_letterRatio_eq_one (a.word i) hRatio.symm
      have hx := congrFun hZero i
      change xor (xor (a.word i).x (a.word i).g) false = false at hx
      simp only [hg, Bool.xor_false] at hx
      cases hw : a.word i with
      | mk x g z =>
        rw [hw] at hx hg hz
        change x = false at hx
        change g = false at hg
        change z = false at hz
        subst x
        subst g
        subst z
        rfl
    have hPhase : centralCoefficient a.phase = 1 := by
      have h := congrFun (congrFun ha zero) zero
      simp only [definingRepresentation, hLetter, letterOperator_identity, cvqcPrivate3_tensorLetters_one,
        Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h
      exact h
    have hp : a.phase = 0 := by
      generalize a.phase = p at hPhase ⊢
      fin_cases p
      · rfl
      · change Complex.I ^ 1 = 1 at hPhase
        have h := congrArg Complex.re hPhase
        norm_num at h
      · change Complex.I ^ 2 = 1 at hPhase
        rw [Complex.I_sq] at hPhase
        norm_num at hPhase
      · change Complex.I ^ 3 = 1 at hPhase
        rw [pow_succ, Complex.I_sq, neg_one_mul] at hPhase
        have h := congrArg Complex.re hPhase
        norm_num at h
    exact ExtendedPauli.ext hp (funext hLetter)
  intro a b hab
  have h : definingRepresentation (a * b⁻¹) = 1 := by
    rw [definingRepresentation_mul, hab, ← definingRepresentation_mul, mul_inv_cancel, definingRepresentation_one]
  exact mul_inv_eq_one.mp (hKernel _ h)

end QSampVerif.ExtendedPauli

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCopy


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms
open scoped Matrix Kronecker

/-- Trap and dummy plaintexts in the brickwork trap copy. -/
noncomputable def vertexKet (isTrap : Bool) : Bool → ℂ :=
  if isTrap then equatorialState 0 else fun b => if b then 0 else 1

def pairKet (u v : Bool → ℂ) : Bool × Bool → ℂ := fun p => u p.1 * v p.2

noncomputable def edgeKet (leftTrap : Bool) : Bool × Bool → ℂ :=
  pairKet (vertexKet leftTrap) (vertexKet (!leftTrap))

private theorem cvqcPrivate4_pair_mulVec (A B : Matrix Bool Bool ℂ) (u v : Bool → ℂ) :
    (A ⊗ₖ B) *ᵥ pairKet u v = pairKet (A *ᵥ u) (B *ᵥ v) := by
  funext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, pairKet, Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Each graph edge links a trap and a dummy, so the plaintext gate acts trivially. -/
theorem controlledZ_edgeKet (d : Bool) :
    controlled pauliZ *ᵥ edgeKet d = edgeKet d := by
  funext ⟨a, b⟩
  cases d <;> cases a <;> cases b <;>
    simp [edgeKet, pairKet, vertexKet, controlled, pauliZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- After the literal encrypted CZ, the updated pads encrypt the same trap plaintext.
The phase is independent of the basis components of the input. -/
theorem encryptedCZ_edgeKet (d : Bool) (x y : ZMod 2) (t u : ZMod 8) :
    let k := updateCZ x t y u
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ edgeKet d) =
        ω • ((padXT k.1 k.2.1 ⊗ₖ padXT k.2.2.1 k.2.2.2) *ᵥ edgeKet d) := by
  let k := updateCZ x t y u
  obtain ⟨ω, hNorm, hEnc⟩ := encryptedCZ_pad_order x y t u
  refine ⟨ω, hNorm, ?_⟩
  rw [Matrix.mulVec_mulVec, hEnc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, controlledZ_edgeKet]

/-- The horizontal trap-copy step with the paper's masked phase, before the raw report. -/
noncomputable def horizontalCiphertext (d : Bool) (x y r : ZMod 2) (t u : ZMod 8) : Bool × Bool → ℂ :=
  let k := updateCZ x t y u
  ((hadamard * gateT ^ (teleportInstruction 0 k.1 k.2.1 r).val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
    (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ edgeKet d))

private theorem cvqcPrivate4_masked_outcome_phase_eq (x r : ZMod 2) (t : ZMod 8) :
    teleportInstruction 0 x t r = (if x = 0 then -t else t) + 4 * (r.val : ZMod 8) := by
  revert x r t
  decide

/-- The raw outcome has exactly the masked plaintext branch. The surviving endpoint
keeps its CZ-updated pad and its original trap or dummy plaintext. -/
theorem horizontalCiphertext_branch (d : Bool) (x y r : ZMod 2) (t u : ZMod 8) :
    let k := updateCZ x t y u
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ b q,
      horizontalCiphertext d x y r t u (b, q) =
        ω * ((pauliX ^ r.val * pauliZ ^ k.1.val * hadamard) *ᵥ vertexKet d) b *
          (padXT k.2.2.1 k.2.2.2 *ᵥ vertexKet (!d)) q := by
  let k := updateCZ x t y u
  obtain ⟨a, ha, hCZ⟩ := encryptedCZ_edgeKet d x y t u
  obtain ⟨e, he, hH⟩ := teleportInstruction_pad 0 k.2.1 k.1 r
  have hOp :
      (hadamard * gateT ^ (teleportInstruction 0 k.1 k.2.1 r).val) * padXT k.1 k.2.1 =
        e • (pauliX ^ r.val * pauliZ ^ k.1.val * hadamard) := by
    simpa only [ZMod.val_zero, pow_zero, Matrix.mul_one, Matrix.mul_assoc] using hH
  refine ⟨a * e, by simp [ha, he], fun b q => ?_⟩
  change (((hadamard * gateT ^ (teleportInstruction 0 k.1 k.2.1 r).val) ⊗ₖ
    (1 : Matrix Bool Bool ℂ)) *ᵥ (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ edgeKet d))) (b, q) = _
  rw [hCZ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hOp]
  change (_ • ((_ ⊗ₖ _) *ᵥ pairKet (vertexKet d) (vertexKet (!d)))) (b, q) = _
  rw [cvqcPrivate4_pair_mulVec]
  simp only [pairKet, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

theorem hadamard_trapKet : hadamard *ᵥ vertexKet true = vertexKet false := by
  funext b
  have hR : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hC : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast hR
  let s := (Real.sqrt 2 : ℂ)⁻¹
  have hs : s * s + s * s = 1 := by
    change (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1
    rw [← pow_two, ← two_mul, inv_pow, hC]
    norm_num
  cases b with
  | false =>
    have hTwo : 2 * (s * s) = 1 := by rw [two_mul, hs]
    simpa [hadamard, vertexKet, equatorialState, Matrix.mulVec, dotProduct, s] using hTwo
  | true => simp [hadamard, vertexKet, equatorialState, Matrix.mulVec, dotProduct]

private theorem cvqcPrivate4_trap_one_raw_outcome (r x : ZMod 2) (b : Bool) :
    ((pauliX ^ r.val * pauliZ ^ x.val * hadamard) *ᵥ vertexKet true) b =
      if b = decide (r = 1) then (1 : ℂ) else 0 := by
  have hBits : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  rw [← Matrix.mulVec_mulVec, hadamard_trapKet]
  rcases hBits r with rfl | rfl <;> rcases hBits x with rfl | rfl <;> cases b <;>
    simp [ZMod.val_one, pauliX, pauliZ, vertexKet, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- An honest measured trap has report `r` exactly. The verifier's recovered bit is zero,
while the retained ciphertext is unchanged except for its updated pad and a phase. -/
theorem horizontalCiphertext_trap_wrong_zero (x y r : ZMod 2) (t u : ZMod 8) (b q : Bool)
    (h : b ≠ decide (r = 1)) : horizontalCiphertext true x y r t u (b, q) = 0 := by
  obtain ⟨ω, _, hRaw⟩ := horizontalCiphertext_branch true x y r t u
  rw [hRaw, cvqcPrivate4_trap_one_raw_outcome, if_neg h, mul_zero, zero_mul]

theorem horizontalCiphertext_trap_live_norm (x y r : ZMod 2) (t u : ZMod 8) (q : Bool) :
    let k := updateCZ x t y u
    ‖horizontalCiphertext true x y r t u (decide (r = 1), q)‖ =
      ‖(padXT k.2.2.1 k.2.2.2 *ᵥ vertexKet false) q‖ := by
  obtain ⟨ω, hNorm, hRaw⟩ := horizontalCiphertext_branch true x y r t u
  rw [hRaw, cvqcPrivate4_trap_one_raw_outcome, if_pos rfl, mul_one, norm_mul, hNorm, one_mul]
  rfl

/-- The public checkerboard color on the row and column coordinates. -/
def brickColor {m L : ℕ} (x : Fin m × Fin L) : Bool := decide ((x.1.val + x.2.val) % 2 = 1)

/-- Both nearest-neighbor directions in the brickwork graph cross the color classes. -/
theorem brickColor_neighbor {m L : ℕ} (x y : Fin m × Fin L)
    (h : (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨ (x.2 = y.2 ∧ x.1.val + 1 = y.1.val)) :
    brickColor x ≠ brickColor y := by
  have hParity : x.1.val + x.2.val + 1 = y.1.val + y.2.val := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · simp only [h₁]; omega
    · simp only [h₂]; omega
  unfold brickColor
  by_cases hx : (x.1.val + x.2.val) % 2 = 1
  · have hy : (y.1.val + y.2.val) % 2 ≠ 1 := by omega
    simp [hx, hy]
  · have hy : (y.1.val + y.2.val) % 2 = 1 := by omega
    simp [hx, hy]

/-- A fixed flip anywhere on the measured trap color rejects that color. This is the
per-copy accept predicate after the Pauli history has been isolated. -/
def acceptsTrapColor {V : Type*} [DecidableEq V] (measured : Finset V)
    (color flip : V → Bool) (d : Bool) : Prop :=
  ∀ v ∈ measured, color v = d → flip v = false

open Classical in
theorem trapColor_average_le_half {V : Type*} [DecidableEq V] (measured : Finset V)
    (color flip : V → Bool) (hFlip : ∃ v ∈ measured, flip v = true) :
    (1 / 2 : ℝ) * (∑ d : Bool, if acceptsTrapColor measured color flip d then (1 : ℝ) else 0) ≤ 1 / 2 := by
  classical
  obtain ⟨v, hv, h⟩ := hFlip
  have hReject : ¬ acceptsTrapColor measured color flip (color v) := by
    intro hAcc
    exact Bool.noConfusion (h.symm.trans (hAcc v hv rfl))
  cases hColor : color v <;> rw [hColor] at hReject <;> simp only [Fintype.sum_bool, if_neg hReject, add_zero, zero_add] <;>
    split_ifs <;> norm_num

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliCoordinateSigns


set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The exact relations of the three represented axes at one coordinate.
The fourth matrix is the represented central generator. -/
structure ExactCoordinateAxes (D : Type*) [Fintype D] [DecidableEq D] where
  x : Matrix D D ℂ
  z : Matrix D D ℂ
  g : Matrix D D ℂ
  phase : Matrix D D ℂ
  x_square : x * x = 1
  z_square : z * z = 1
  g_square : g * g = 1
  x_adjoint : xᴴ = x
  g_adjoint : gᴴ = g
  z_x : z * x = -(x * z)
  z_g : z * g = -(g * z)
  g_x_g : g * x * g = phase * (x * z)
  phase_x : Commute phase x

namespace ExactCoordinateAxes

variable (A : ExactCoordinateAxes D)

noncomputable def y : Matrix D D ℂ := A.phase * (A.x * A.z)

private theorem cvqcPrivate5_y_as_conjugation : A.y = A.g * A.x * A.g := A.g_x_g.symm

private theorem cvqcPrivate5_y_square : A.y * A.y = 1 := by
  rw [A.cvqcPrivate5_y_as_conjugation]
  calc
    _ = A.g * (A.x * ((A.g * A.g) * (A.x * A.g))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [A.g_square, Matrix.one_mul, ← Matrix.mul_assoc A.x A.x, A.x_square, Matrix.one_mul, A.g_square]

private theorem cvqcPrivate5_y_adjoint : A.yᴴ = A.y := by
  rw [A.cvqcPrivate5_y_as_conjugation]
  simp only [Matrix.conjTranspose_mul, A.g_adjoint, A.x_adjoint, Matrix.mul_assoc]

private theorem cvqcPrivate5_y_x : A.y * A.x = -(A.x * A.y) := by
  unfold y
  calc
    _ = A.phase * (A.x * (A.z * A.x)) := by simp only [Matrix.mul_assoc]
    _ = -(A.phase * (A.x * (A.x * A.z))) := by rw [A.z_x, Matrix.mul_neg, Matrix.mul_neg]
    _ = _ := by rw [← Matrix.mul_assoc A.x A.phase, ← A.phase_x.eq, Matrix.mul_assoc]

private theorem cvqcPrivate5_y_z : A.y * A.z = -(A.z * A.y) := by
  rw [A.cvqcPrivate5_y_as_conjugation]
  calc
    _ = A.g * (A.x * (A.g * A.z)) := by simp only [Matrix.mul_assoc]
    _ = -(A.g * (A.x * (A.z * A.g))) := by
      rw [A.z_g, Matrix.mul_neg, Matrix.mul_neg, neg_neg]
    _ = -(A.z * (A.g * (A.x * A.g))) := by
      have hx : A.x * A.z = -(A.z * A.x) := by rw [A.z_x, neg_neg]
      have hg : A.g * A.z = -(A.z * A.g) := by rw [A.z_g, neg_neg]
      calc
        _ = A.g * (A.z * (A.x * A.g)) := by
          rw [← Matrix.mul_assoc A.x A.z, hx, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = _ := by rw [← Matrix.mul_assoc A.g A.z, hg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The canonical G factor in the conjugation sector selected by the
represented central generator. -/
noncomputable def canonicalG : Matrix D D ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (A.y + A.x)

noncomputable def canonicalF : Matrix D D ℂ := A.phase * (A.canonicalG * A.z)

/-- The commuting sign at the coordinate is the ratio of the actual G
factor and the canonical G axis. -/
noncomputable def axisSign : Matrix D D ℂ := A.canonicalG * A.g

private theorem cvqcPrivate5_axisScale_square : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using congrArg Complex.ofReal h

theorem canonicalG_square : A.canonicalG * A.canonicalG = 1 := by
  have h : (A.y + A.x) * (A.y + A.x) = (1 : Matrix D D ℂ) + 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, A.cvqcPrivate5_y_square, A.x_square, A.cvqcPrivate5_y_x]
    abel
  rw [canonicalG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cvqcPrivate5_axisScale_square, h]
  module

theorem canonicalG_adjoint : A.canonicalGᴴ = A.canonicalG := by
  simp [canonicalG, Matrix.conjTranspose_smul, A.cvqcPrivate5_y_adjoint, A.x_adjoint]

private theorem cvqcPrivate5_g_x : A.g * A.x = A.y * A.g := by
  rw [A.cvqcPrivate5_y_as_conjugation, Matrix.mul_assoc (A.g * A.x), A.g_square, Matrix.mul_one]

private theorem cvqcPrivate5_g_y : A.g * A.y = A.x * A.g := by
  rw [A.cvqcPrivate5_y_as_conjugation]
  calc
    _ = (A.g * A.g) * (A.x * A.g) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [A.g_square, Matrix.one_mul]

private theorem cvqcPrivate5_g_canonicalG : Commute A.g A.canonicalG := by
  show A.g * A.canonicalG = A.canonicalG * A.g
  simp only [canonicalG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, A.cvqcPrivate5_g_x, A.cvqcPrivate5_g_y]
  rw [add_comm]

private theorem cvqcPrivate5_canonicalG_y : A.canonicalG * A.y = A.x * A.canonicalG := by
  simp only [canonicalG, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, A.cvqcPrivate5_y_square, A.x_square]
  rw [add_comm]

private theorem cvqcPrivate5_canonicalG_z : A.canonicalG * A.z = -(A.z * A.canonicalG) := by
  have h : A.x * A.z = -(A.z * A.x) := by rw [A.z_x, neg_neg]
  simp only [canonicalG, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, A.cvqcPrivate5_y_z, h, ← neg_add, smul_neg]

theorem axisSign_adjoint : A.axisSignᴴ = A.axisSign := by
  simp only [axisSign, Matrix.conjTranspose_mul, A.canonicalG_adjoint, A.g_adjoint]
  exact A.cvqcPrivate5_g_canonicalG.eq

theorem axisSign_square : A.axisSign * A.axisSign = 1 := by
  unfold axisSign
  calc
    _ = A.canonicalG * ((A.g * A.canonicalG) * A.g) := by simp only [Matrix.mul_assoc]
    _ = (A.canonicalG * A.canonicalG) * (A.g * A.g) := by rw [A.cvqcPrivate5_g_canonicalG.eq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [A.canonicalG_square, A.g_square, Matrix.mul_one]

theorem axisSign_commutes_x : Commute A.axisSign A.x := by
  show A.axisSign * A.x = A.x * A.axisSign
  simp only [axisSign, Matrix.mul_assoc, A.cvqcPrivate5_g_x]
  rw [← Matrix.mul_assoc A.canonicalG, A.cvqcPrivate5_canonicalG_y, Matrix.mul_assoc]

theorem axisSign_commutes_z : Commute A.axisSign A.z := by
  show A.axisSign * A.z = A.z * A.axisSign
  have hg : A.g * A.z = -(A.z * A.g) := by rw [A.z_g, neg_neg]
  rw [axisSign, Matrix.mul_assoc, hg, Matrix.mul_neg, ← Matrix.mul_assoc,
    A.cvqcPrivate5_canonicalG_z, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem axisSign_commutes_g : Commute A.axisSign A.g := by
  exact A.cvqcPrivate5_g_canonicalG.symm.mul_left (Commute.refl _)

theorem canonicalG_commutes_of (M : Matrix D D ℂ) (hx : Commute A.x M)
    (hz : Commute A.z M) (hp : Commute A.phase M) : Commute A.canonicalG M := by
  have hy : Commute A.y M := hp.mul_left (hx.mul_left hz)
  show A.canonicalG * M = M * A.canonicalG
  simp only [canonicalG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hx.eq, hy.eq]

theorem axisSign_commutes_of (M : Matrix D D ℂ) (hx : Commute A.x M)
    (hz : Commute A.z M) (hg : Commute A.g M) (hp : Commute A.phase M) : Commute A.axisSign M :=
  (A.canonicalG_commutes_of M hx hz hp).mul_left hg

theorem g_factorization : A.g = A.canonicalG * A.axisSign := by
  rw [axisSign, ← Matrix.mul_assoc, A.canonicalG_square, Matrix.one_mul]

theorem f_factorization : A.phase * (A.g * A.z) = A.canonicalF * A.axisSign := by
  conv_lhs => rw [A.g_factorization]
  rw [canonicalF, Matrix.mul_assoc A.canonicalG A.axisSign, A.axisSign_commutes_z.eq]
  simp only [Matrix.mul_assoc]

end ExactCoordinateAxes

variable {n : ℕ}

/-- The mask selecting a single coordinate of an extended Pauli word. -/
def axisMask (j : Fin n) : Qubits n := fun i => decide (i = j)

theorem commute_of_disjoint_support (u v : ExtendedPauli n)
    (h : ∀ i, u.word i = ExtendedPauliLetter.identity ∨ v.word i = ExtendedPauliLetter.identity) :
    Commute u v := by
  show u * v = v * u
  have hp : (∑ i, ExtendedPauliLetter.phaseTwist (u.word i) (v.word i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with hu | hv
    · rw [hu, ExtendedPauliLetter.identity_phaseTwist]
    · rw [hv, ExtendedPauliLetter.phaseTwist_identity]
  have hq : (∑ i, ExtendedPauliLetter.phaseTwist (v.word i) (u.word i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with hu | hv
    · rw [hu, ExtendedPauliLetter.phaseTwist_identity]
    · rw [hv, ExtendedPauliLetter.identity_phaseTwist]
  apply ExtendedPauli.ext
  · simp only [ExtendedPauli.mul_phase, hp, hq, add_zero, add_comm]
  · funext i
    rw [ExtendedPauli.mul_word, ExtendedPauli.mul_word]
    rcases h i with hu | hv
    · rw [hu, ExtendedPauliLetter.identity_product, ExtendedPauliLetter.product_identity]
    · rw [hv, ExtendedPauliLetter.identity_product, ExtendedPauliLetter.product_identity]

private theorem cvqcPrivate5_axisMask_and_self (j : Fin n) :
    (fun i => axisMask j i && axisMask j i) = axisMask j := by
  funext i
  exact Bool.and_self _

private theorem cvqcPrivate5_axisMask_xor_self (j : Fin n) :
    (fun i => xor (axisMask j i) (axisMask j i)) = (fun _ => false) := by
  funext i
  exact Bool.xor_self _

private theorem cvqcPrivate5_axisMask_sum (j : Fin n) (k : ℕ) :
    (∑ i, ((k * (axisMask j i).toNat : ℕ) : ZMod 4)) = k := by
  rw [Finset.sum_eq_single j]
  · simp [axisMask]
  · intro i _ hi
    simp [axisMask, hi]
  · simp

private theorem cvqcPrivate5_axisMask_weight (j : Fin n) : (∑ i, ((axisMask j i).toNat : ZMod 4)) = 1 := by
  simpa using cvqcPrivate5_axisMask_sum j 1

private theorem cvqcPrivate5_word_square_x (j : Fin n) : xWord (axisMask j) * xWord (axisMask j) = 1 := by
  rw [xWord_mul, cvqcPrivate5_axisMask_xor_self]
  rfl

private theorem cvqcPrivate5_word_square_z (j : Fin n) : zWord (axisMask j) * zWord (axisMask j) = 1 := by
  rw [zWord_mul, cvqcPrivate5_axisMask_xor_self]
  rfl

private theorem cvqcPrivate5_word_square_g (j : Fin n) : gWord (axisMask j) * gWord (axisMask j) = 1 := by
  rw [gWord_mul, cvqcPrivate5_axisMask_xor_self]
  rfl

/-- Every matrix representation on the negative central sector supplies
the exact axes and the local G/F sign. -/
noncomputable def representedCoordinateAxes (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j : Fin n) :
    ExactCoordinateAxes D where
  x := ρ (xWord (axisMask j))
  z := ρ (zWord (axisMask j))
  g := ρ (gWord (axisMask j))
  phase := ρ (central n 1)
  x_square := by rw [← map_mul, cvqcPrivate5_word_square_x, map_one]
  z_square := by rw [← map_mul, cvqcPrivate5_word_square_z, map_one]
  g_square := by rw [← map_mul, cvqcPrivate5_word_square_g, map_one]
  x_adjoint := by rw [hAdj, inv_eq_of_mul_eq_one_right (cvqcPrivate5_word_square_x j)]
  g_adjoint := by rw [hAdj, inv_eq_of_mul_eq_one_right (cvqcPrivate5_word_square_g j)]
  z_x := by
    rw [← map_mul, zWord_mul_xWord]
    simp only [Bool.and_self, cvqcPrivate5_axisMask_sum, Nat.cast_ofNat, map_mul, hCentral, Matrix.neg_mul, Matrix.one_mul]
  z_g := by
    rw [← map_mul, zWord_mul_gWord]
    simp only [Bool.and_self, cvqcPrivate5_axisMask_sum, Nat.cast_ofNat, map_mul, hCentral, Matrix.neg_mul, Matrix.one_mul]
  g_x_g := by
    rw [← map_mul, ← map_mul, gWord_conjugates_xWord, cvqcPrivate5_axisMask_and_self]
    simp only [Bool.and_self, cvqcPrivate5_axisMask_weight, map_mul]
  phase_x := by
    show ρ (central n 1) * ρ (xWord (axisMask j)) = ρ (xWord (axisMask j)) * ρ (central n 1)
    rw [← map_mul, ← map_mul, central_commutes]

/-- The local X, Z and G generators. -/
def coordinateGenerator (j : Fin n) (i : Fin 3) : ExtendedPauli n :=
  ![xWord (axisMask j), zWord (axisMask j), gWord (axisMask j)] i

theorem coordinateGenerator_support (j : Fin n) (i : Fin 3) (l : Fin n) (h : l ≠ j) :
    (coordinateGenerator j i).word l = ExtendedPauliLetter.identity := by
  fin_cases i <;> simp [coordinateGenerator, xWord, zWord, gWord, axisMask, h, ExtendedPauliLetter.identity]

theorem coordinateGenerators_commute (j k : Fin n) (h : j ≠ k) (p q : Fin 3) :
    Commute (coordinateGenerator j p) (coordinateGenerator k q) := by
  apply commute_of_disjoint_support
  intro i
  by_cases hi : i = j
  · exact Or.inr (coordinateGenerator_support k q i (hi.trans_ne h))
  · exact Or.inl (coordinateGenerator_support j p i hi)

private theorem cvqcPrivate5_map_commute (ρ : ExtendedPauli n →* Matrix D D ℂ) {a b : ExtendedPauli n}
    (h : Commute a b) : Commute (ρ a) (ρ b) := by
  show ρ a * ρ b = ρ b * ρ a
  rw [← map_mul, ← map_mul, h.eq]

theorem representedAxisSign_commutes_generator (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j k : Fin n) (p : Fin 3) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign (ρ (coordinateGenerator k p)) := by
  by_cases h : j = k
  · subst k
    fin_cases p
    · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_x
    · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_z
    · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_g
  · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_of _
      (cvqcPrivate5_map_commute ρ (coordinateGenerators_commute j k h 0 p))
      (cvqcPrivate5_map_commute ρ (coordinateGenerators_commute j k h 1 p))
      (cvqcPrivate5_map_commute ρ (coordinateGenerators_commute j k h 2 p))
      (cvqcPrivate5_map_commute ρ (central_commutes 1 (coordinateGenerator k p)))

theorem representedAxisSign_commutes_central (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j : Fin n) (p : ZMod 4) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign (ρ (central n p)) := by
  exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_of _
    (cvqcPrivate5_map_commute ρ (central_commutes p (xWord (axisMask j))).symm)
    (cvqcPrivate5_map_commute ρ (central_commutes p (zWord (axisMask j))).symm)
    (cvqcPrivate5_map_commute ρ (central_commutes p (gWord (axisMask j))).symm)
    (cvqcPrivate5_map_commute ρ (central_commutes p (central n 1)).symm)

theorem representedAxisSigns_commute (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j k : Fin n) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign
      (representedCoordinateAxes ρ hAdj hCentral k).axisSign := by
  exact ((representedCoordinateAxes ρ hAdj hCentral k).axisSign_commutes_of _
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 0).symm
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 1).symm
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 2).symm
    (representedAxisSign_commutes_central ρ hAdj hCentral j 1).symm).symm

theorem representedAxisSign_commutes_canonicalG (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j k : Fin n) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign
      (representedCoordinateAxes ρ hAdj hCentral k).canonicalG := by
  exact ((representedCoordinateAxes ρ hAdj hCentral k).canonicalG_commutes_of _
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 0).symm
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 1).symm
    (representedAxisSign_commutes_central ρ hAdj hCentral j 1).symm).symm

end QSampVerif.ExtendedPauli

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ExtendedPauliSignWords


set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

private def cvqcPrivate6_coordinateProductOn {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M) : M :=
  (l.map f).prod

private theorem cvqcPrivate6_coordinateProduct_commutes {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M)
    (m : M) (hm : ∀ i, Commute m (f i)) : Commute m (cvqcPrivate6_coordinateProductOn l f) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih => exact (hm i).mul_right ih

private theorem cvqcPrivate6_coordinateProduct_mul {ι M : Type*} [Monoid M] (l : List ι) (f g : ι → M)
    (h : ∀ i j, Commute (g i) (f j)) :
    cvqcPrivate6_coordinateProductOn l (fun i => f i * g i) = cvqcPrivate6_coordinateProductOn l f * cvqcPrivate6_coordinateProductOn l g := by
  induction l with
  | nil => simp [cvqcPrivate6_coordinateProductOn]
  | cons i l ih =>
    have hi := cvqcPrivate6_coordinateProduct_commutes l f (g i) (h i)
    change (f i * g i) * cvqcPrivate6_coordinateProductOn l (fun j => f j * g j) =
      (f i * cvqcPrivate6_coordinateProductOn l f) * (g i * cvqcPrivate6_coordinateProductOn l g)
    rw [ih]
    calc
      _ = f i * ((g i * cvqcPrivate6_coordinateProductOn l f) * cvqcPrivate6_coordinateProductOn l g) := by simp only [mul_assoc]
      _ = _ := by rw [hi.eq]; simp only [mul_assoc]

private theorem cvqcPrivate6_coordinateProduct_adjoint {ι : Type*} (l : List ι) (f : ι → Matrix D D ℂ)
    (hAdj : ∀ i, (f i)ᴴ = f i) (hComm : ∀ i j, Commute (f i) (f j)) :
    (cvqcPrivate6_coordinateProductOn l f)ᴴ = cvqcPrivate6_coordinateProductOn l f := by
  induction l with
  | nil => simp [cvqcPrivate6_coordinateProductOn]
  | cons i l ih =>
    change (f i * cvqcPrivate6_coordinateProductOn l f)ᴴ = f i * cvqcPrivate6_coordinateProductOn l f
    rw [Matrix.conjTranspose_mul, hAdj, ih]
    exact (cvqcPrivate6_coordinateProduct_commutes l f (f i) (hComm i)).symm.eq

private def cvqcPrivate6_maskedFactor {ι M : Type*} [One M] (f : ι → M) (a : ι → Bool) (j : ι) : M :=
  if a j then f j else 1

private theorem cvqcPrivate6_maskedFactor_commutes {ι M : Type*} [Monoid M] (f g : ι → M) (a b : ι → Bool)
    (h : ∀ i j, Commute (f i) (g j)) (i j : ι) :
    Commute (cvqcPrivate6_maskedFactor f a i) (cvqcPrivate6_maskedFactor g b j) := by
  cases ha : a i <;> cases hb : b j <;> simp only [cvqcPrivate6_maskedFactor, ha, hb, if_true, if_false, Bool.false_eq_true]
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact h i j

private theorem cvqcPrivate6_maskedProduct_commutes {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M)
    (a : ι → Bool) (m : M) (h : ∀ i, Commute m (f i)) :
    Commute m (cvqcPrivate6_coordinateProductOn l (cvqcPrivate6_maskedFactor f a)) := by
  apply cvqcPrivate6_coordinateProduct_commutes
  intro i
  unfold cvqcPrivate6_maskedFactor
  split
  · exact h i
  · exact Commute.one_right _

private theorem cvqcPrivate6_groupWord_productOn (w : Qubits n → ExtendedPauli n)
    (hZero : w (fun _ => false) = 1)
    (hMul : ∀ a b, w a * w b = w (fun i => xor (a i) (b i)))
    (l : List (Fin n)) (hNodup : l.Nodup) (a : Qubits n) :
    cvqcPrivate6_coordinateProductOn l (cvqcPrivate6_maskedFactor (fun j => w (axisMask j)) a) =
      w (fun j => if j ∈ l then a j else false) := by
  induction l with
  | nil => simp [cvqcPrivate6_coordinateProductOn, hZero]
  | cons j l ih =>
    obtain ⟨hNot, hTail⟩ := List.nodup_cons.mp hNodup
    change cvqcPrivate6_maskedFactor (fun i => w (axisMask i)) a j *
      cvqcPrivate6_coordinateProductOn l (cvqcPrivate6_maskedFactor (fun i => w (axisMask i)) a) =
        w (fun i => if i ∈ j :: l then a i else false)
    rw [ih hTail]
    cases ha : a j
    · simp only [cvqcPrivate6_maskedFactor, ha, Bool.false_eq_true, if_false, one_mul]
      congr 1
      funext i
      by_cases hi : i = j
      · subst i
        simp [hNot, ha]
      · simp [hi]
    · simp only [cvqcPrivate6_maskedFactor, ha, if_true, hMul]
      congr 1
      funext i
      by_cases hi : i = j
      · subst i
        simp [hNot, ha, axisMask]
      · simp [hi, axisMask]

private theorem cvqcPrivate6_coordinateProduct_map (ρ : ExtendedPauli n →* Matrix D D ℂ) (l : List (Fin n))
    (f : Fin n → ExtendedPauli n) :
    ρ (cvqcPrivate6_coordinateProductOn l f) = cvqcPrivate6_coordinateProductOn l (fun i => ρ (f i)) := by
  induction l with
  | nil => exact map_one ρ
  | cons i l ih =>
    change ρ (f i * cvqcPrivate6_coordinateProductOn l f) = ρ (f i) * cvqcPrivate6_coordinateProductOn l (fun i => ρ (f i))
    rw [map_mul, ih]

private def cvqcPrivate6_generatorOnMask (p : Fin 3) (a : Qubits n) : ExtendedPauli n := ![xWord a, zWord a, gWord a] p

private theorem cvqcPrivate6_generatorOnMask_xor (p : Fin 3) (a b : Qubits n) :
    cvqcPrivate6_generatorOnMask p a * cvqcPrivate6_generatorOnMask p b = cvqcPrivate6_generatorOnMask p (fun i => xor (a i) (b i)) := by
  fin_cases p
  · exact xWord_mul a b
  · exact zWord_mul a b
  · exact gWord_mul a b

private theorem cvqcPrivate6_generatorOnMask_zero (p : Fin 3) : cvqcPrivate6_generatorOnMask p (fun _ : Fin n => false) = 1 := by
  fin_cases p <;> rfl

private theorem cvqcPrivate6_representedGenerator_product (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (p : Fin 3) (a : Qubits n) :
    ρ (cvqcPrivate6_generatorOnMask p a) =
      cvqcPrivate6_coordinateProductOn (List.finRange n) (cvqcPrivate6_maskedFactor (fun i => ρ (coordinateGenerator i p)) a) := by
  have h := cvqcPrivate6_groupWord_productOn (cvqcPrivate6_generatorOnMask p) (cvqcPrivate6_generatorOnMask_zero p) (cvqcPrivate6_generatorOnMask_xor p)
    (List.finRange n) (List.nodup_finRange n) a
  simp only [List.mem_finRange, if_true] at h
  rw [← h, cvqcPrivate6_coordinateProduct_map]
  apply congrArg (cvqcPrivate6_coordinateProductOn (List.finRange n))
  funext i
  cases ha : a i <;> simp [cvqcPrivate6_maskedFactor, ha, coordinateGenerator, cvqcPrivate6_generatorOnMask]

section Representation

variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

private noncomputable abbrev cvqcPrivate6_axes (i : Fin n) := representedCoordinateAxes ρ hAdj hCentral i

/-- The represented sign word formed by multiplying the commuting signs on
the selected coordinates. -/
noncomputable def axisSignWord (a : Qubits n) : Matrix D D ℂ :=
  cvqcPrivate6_coordinateProductOn (List.finRange n) (cvqcPrivate6_maskedFactor (fun i => (cvqcPrivate6_axes ρ hAdj hCentral i).axisSign) a)

/-- The canonical G part, before the independently represented sign word. -/
noncomputable def canonicalGWord (a : Qubits n) : Matrix D D ℂ :=
  cvqcPrivate6_coordinateProductOn (List.finRange n) (cvqcPrivate6_maskedFactor (fun i => (cvqcPrivate6_axes ρ hAdj hCentral i).canonicalG) a)

noncomputable def canonicalFWord (a : Qubits n) : Matrix D D ℂ :=
  ρ (central n (hammingWeight a)) * (canonicalGWord ρ hAdj hCentral a * ρ (zWord a))

theorem axisSignWord_one : axisSignWord ρ hAdj hCentral (fun _ => false) = 1 := by
  change cvqcPrivate6_coordinateProductOn (List.finRange n) (fun _ => (1 : Matrix D D ℂ)) = 1
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => exact (one_mul (cvqcPrivate6_coordinateProductOn l (fun _ => (1 : Matrix D D ℂ)))).trans ih

/-- Sign words form an exact representation of the additive binary mask group. -/
theorem axisSignWord_mul (a b : Qubits n) :
    axisSignWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral b =
      axisSignWord ρ hAdj hCentral (fun i => xor (a i) (b i)) := by
  let S := fun i => (cvqcPrivate6_axes ρ hAdj hCentral i).axisSign
  let L := List.finRange n
  have hComm := cvqcPrivate6_maskedFactor_commutes S S b a (representedAxisSigns_commute ρ hAdj hCentral)
  change cvqcPrivate6_coordinateProductOn L (cvqcPrivate6_maskedFactor S a) * cvqcPrivate6_coordinateProductOn L (cvqcPrivate6_maskedFactor S b) = _
  rw [← cvqcPrivate6_coordinateProduct_mul L _ _ hComm]
  apply congrArg (cvqcPrivate6_coordinateProductOn L)
  funext i
  cases ha : a i <;> cases hb : b i <;>
    simp [cvqcPrivate6_maskedFactor, ha, hb, S, ExactCoordinateAxes.axisSign_square]

theorem axisSignWord_adjoint (a : Qubits n) :
    (axisSignWord ρ hAdj hCentral a)ᴴ = axisSignWord ρ hAdj hCentral a := by
  unfold axisSignWord
  apply cvqcPrivate6_coordinateProduct_adjoint
  · intro i
    unfold cvqcPrivate6_maskedFactor
    split
    · exact (cvqcPrivate6_axes ρ hAdj hCentral i).axisSign_adjoint
    · exact Matrix.conjTranspose_one
  · exact cvqcPrivate6_maskedFactor_commutes _ _ a a (representedAxisSigns_commute ρ hAdj hCentral)

theorem axisSignWord_eq_list (a : Qubits n) :
    axisSignWord ρ hAdj hCentral a = ((List.finRange n).map fun i =>
      if a i then (cvqcPrivate6_axes ρ hAdj hCentral i).axisSign else 1).prod := rfl

theorem axisSignWord_square (a : Qubits n) :
    axisSignWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral a = 1 := by
  rw [axisSignWord_mul]
  have h : (fun i => xor (a i) (a i)) = fun _ => false := by
    funext i
    cases a i <;> rfl
  rw [h, axisSignWord_one]

theorem representedAxisSign_commutes_word (j : Fin n) (g : ExtendedPauli n) :
    Commute (cvqcPrivate6_axes ρ hAdj hCentral j).axisSign (ρ g) := by
  have hAny (p : Fin 3) (a : Qubits n) :
      Commute (cvqcPrivate6_axes ρ hAdj hCentral j).axisSign (ρ (cvqcPrivate6_generatorOnMask p a)) := by
    rw [cvqcPrivate6_representedGenerator_product]
    exact cvqcPrivate6_maskedProduct_commutes _ _ a _ (fun i => representedAxisSign_commutes_generator ρ hAdj hCentral j i p)
  have hX : Commute (cvqcPrivate6_axes ρ hAdj hCentral j).axisSign (ρ (xWord (fun i => (g.word i).x))) := hAny 0 _
  have hG : Commute (cvqcPrivate6_axes ρ hAdj hCentral j).axisSign (ρ (gWord (fun i => (g.word i).g))) := hAny 2 _
  have hZ : Commute (cvqcPrivate6_axes ρ hAdj hCentral j).axisSign (ρ (zWord (fun i => (g.word i).z))) := hAny 1 _
  have hP := representedAxisSign_commutes_central ρ hAdj hCentral j g.phase
  have he := congrArg ρ (normalForm g)
  simp only [map_mul] at he
  rw [← he]
  exact ((hP.mul_right hX).mul_right hG).mul_right hZ

theorem axisSignWord_commutes_rep (a : Qubits n) (g : ExtendedPauli n) :
    Commute (axisSignWord ρ hAdj hCentral a) (ρ g) := by
  unfold axisSignWord
  exact (cvqcPrivate6_maskedProduct_commutes _ _ a _ (fun i => (representedAxisSign_commutes_word ρ hAdj hCentral i g).symm)).symm

theorem axisSignWord_commutes_canonicalGWord (a b : Qubits n) :
    Commute (axisSignWord ρ hAdj hCentral a) (canonicalGWord ρ hAdj hCentral b) := by
  unfold canonicalGWord
  apply cvqcPrivate6_maskedProduct_commutes
  intro j
  unfold axisSignWord
  exact (cvqcPrivate6_maskedProduct_commutes _ _ a _
    (fun i => (representedAxisSign_commutes_canonicalG ρ hAdj hCentral i j).symm)).symm

theorem axisSignWord_commutes_canonicalFWord (a b : Qubits n) :
    Commute (axisSignWord ρ hAdj hCentral a) (canonicalFWord ρ hAdj hCentral b) := by
  unfold canonicalFWord
  exact (axisSignWord_commutes_rep ρ hAdj hCentral a (central n (hammingWeight b))).mul_right
    ((axisSignWord_commutes_canonicalGWord ρ hAdj hCentral a b).mul_right
      (axisSignWord_commutes_rep ρ hAdj hCentral a (zWord b)))

/-- Split any represented G parity into its canonical axis word and the
additive sign word on the same mask. -/
theorem gWord_factorization (a : Qubits n) :
    ρ (gWord a) = canonicalGWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral a := by
  let G := fun i => (cvqcPrivate6_axes ρ hAdj hCentral i).canonicalG
  let S := fun i => (cvqcPrivate6_axes ρ hAdj hCentral i).axisSign
  let L := List.finRange n
  have hPairs := cvqcPrivate6_maskedFactor_commutes S G a a (representedAxisSign_commutes_canonicalG ρ hAdj hCentral)
  change ρ (cvqcPrivate6_generatorOnMask 2 a) = cvqcPrivate6_coordinateProductOn L (cvqcPrivate6_maskedFactor G a) * cvqcPrivate6_coordinateProductOn L (cvqcPrivate6_maskedFactor S a)
  rw [cvqcPrivate6_representedGenerator_product, ← cvqcPrivate6_coordinateProduct_mul L _ _ hPairs]
  apply congrArg (cvqcPrivate6_coordinateProductOn L)
  funext i
  cases ha : a i
  · simp [cvqcPrivate6_maskedFactor, ha]
  · simp only [cvqcPrivate6_maskedFactor, ha, if_true]
    exact (cvqcPrivate6_axes ρ hAdj hCentral i).g_factorization

/-- The same sign word appears in the F parity. F is the represented normal
form with exponents phase |a|, X=0, G=a and Z=a. -/
theorem fWord_factorization (a : Qubits n) :
    ρ (central n (hammingWeight a) * gWord a * zWord a) =
      canonicalFWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral a := by
  rw [map_mul, map_mul, gWord_factorization ρ hAdj hCentral a, canonicalFWord]
  simp only [Matrix.mul_assoc]
  rw [(axisSignWord_commutes_rep ρ hAdj hCentral a (zWord a)).eq]

end Representation

end QSampVerif.ExtendedPauli

end


