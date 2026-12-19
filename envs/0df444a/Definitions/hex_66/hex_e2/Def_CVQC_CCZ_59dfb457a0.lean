-- Prove2me | Definitions.hex_66.hex_e2.Def_CVQC_CCZ_59dfb457a0
-- name    : CVQC_CCZ_59dfb457a0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:13:29.730796+00:00
-- url     : https://prove2.me/theorems/66e2e36f-3bc6-53de-8be7-ac06a6d7205e
-- title:
--   CCZ Native Layer High Mass
-- statement:
--   - **CCZ Native Layer High Mass.** Complete native accepted trace at a fixed outer history, summed over all actual strict decoded refinements and compatible hidden words and averaged over both original terminal pad banks.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLayerHighMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerHighMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerHighMass.lean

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

import Definitions.hex_72.hex_0b.Def_CVQC_CCZ_3057feb8a3
import Definitions.hex_f8.hex_40.Def_CVQC_CCZ_0e375c6865



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 780000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical ComplexOrder

private abbrev T := 14*10
private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DeadPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 T

private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 T

/-- Complete native accepted trace at a fixed outer history, summed over
all actual strict decoded refinements and compatible hidden words and
averaged over both original terminal pad banks. -/
noncomputable def nativeUseLayerAcceptedTrace {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) : ℝ :=
  ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
    let ψ := nativeUseLayerCanonicalBranch v split tr π raw b q y (fun a r => aux r * η a)
    ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
      ∑ l : LivePads v, ∑ d : DeadPads v,
        nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ))

/-- A checked trap hit at the first high-weight original packet makes
the total terminal trace of the actual layer vanish. -/
theorem nativeUseLayerAcceptedTrace_caught {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ)
    (j : Fin (14*59)) (hFirst : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = some j)
    (hTrap : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j) :
    nativeUseLayerAcceptedTrace v split tr π raw q η aux G = 0 := by
  unfold nativeUseLayerAcceptedTrace
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro y _
  change ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
      (∑ l : LivePads v, ∑ d : DeadPads v, nativePlainMass (G *ᵥ
        (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ
          nativeUseLayerCanonicalBranch v split tr π raw b q y (fun a r => aux r * η a)))) = 0
  have hZero : nativeUseLayerCanonicalBranch v split tr π raw b q y (fun a r => aux r * η a) = 0 :=
    nativeUseLayerPlain_firstHigh_trap_zero v split tr π raw b (nativeUseLayerLoadMagic _) q j hFirst hTrap y
  simp only [hZero,Matrix.mulVec_zero,nativePlainMass,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero,mul_zero]

/-- The high-weight accepted trace of the actual physical fourteen-use
layer is bounded by the collective ciphertext reference budget times the
original first-packet trap factor. No pointwise live-state assumption is
needed. An upstream failed preparation can already claim its own bucket. -/
theorem nativeUseLayerAcceptedTrace_firstHigh_le {J : ℕ} {H Ref Out : Type*}
    [Fintype H] [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : H → Fin 14 → UseRawRecord v) (q : H → Masks v) (prep : H → Option (Fin J))
    (η : H → NativeUseLayerData → ℂ) (aux : H → Ref → ℂ)
    (G : H → Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ)
    (hInput : ∀ r, ∑ a, ‖η r a‖ ^ 2 ≤ 1)
    (μ : ℝ) (hBudget : (∑ r, refMass (nativeUseLayerTerminalReference v split tr (aux r)) (G r)) ≤ μ) :
    let table r := nativeUseLayerTapeTable v (q r)
    let bucket r := nativeUseContinuationBucket v split (table r) (prep r)
    (∑ j : Fin (14*59), ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v),
        if bucket r = some (.inr j) then nativeUseLayerAcceptedTrace v split tr π (raw r) (q r) (η r) (aux r) (G r) else 0) ≤
      (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  dsimp only
  let table r := nativeUseLayerTapeTable v (q r)
  let budget r := refMass (nativeUseLayerTerminalReference v split tr (aux r)) (G r)
  let mass (r : H) (π : Equiv.Perm (Positions v)) (_ : Unit) :=
    nativeUseLayerAcceptedTrace v split tr π (raw r) (q r) (η r) (aux r) (G r)
  have hNonneg (r : H) : 0 ≤ budget r := by
    have hPos := nativeUseLayerTerminalReference_posSemidef v split tr (aux r)
    exact (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same (G r)).trace_nonneg).1
  have hCut (j : Fin (14*59)) (r : H) (π : Equiv.Perm (Positions v))
      (hb : nativeUseContinuationBucket v split (table r) (prep r) = some (.inr j)) :
      (∑ o : Unit, mass r π o) ≤
        if (nativeUsePacketSupport v split (table r) j).map π.symm.toEmbedding ⊆
          nativeUsePacketUnchecked v split j then budget r else 0 := by
    simp only [Fintype.sum_unique]
    split
    · have h := nativeUseLayerCanonicalBranch_referenceBudget v split tr π (raw r) (q r) (η r) (aux r) (G r)
      dsimp only at h
      exact h.trans ((mul_le_mul_of_nonneg_right (hInput r) (hNonneg r)).trans_eq (one_mul _))
    next hTrap =>
      have hFirst : nativeUseFirstHighPacket v split (table r) = some j := by
        cases hp : prep r with
        | some p => simp [nativeUseContinuationBucket,hp] at hb
        | none => simpa [nativeUseContinuationBucket,hp] using hb
      exact (nativeUseLayerAcceptedTrace_caught v split tr π (raw r) (q r) (η r) (aux r) (G r)
        j hFirst hTrap).le
  have h := nativeUseContinuation_firstHigh_mass_le v split table prep μ (fun _ => budget)
    (fun _ => hNonneg) (fun _ => hBudget) mass hCut
  simpa only [mass,Fintype.sum_unique] using h

end QSampVerif.CCZInjection


