-- Prove2me | Definitions.hex_4e.hex_db.Def_CVQC_CCZ_d3c28599d7
-- name    : CVQC_CCZ_d3c28599d7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:14:56.023297+00:00
-- url     : https://prove2.me/theorems/4edb592e-6023-52fc-8103-b95f24bc7865
-- title:
--   CCZ One Bad Injection Reference
-- statement:
--   - **CCZ One Bad Injection Reference.** Complete accepted injection-layer mass for arbitrary flagged magic, original strict raw records and both original terminal pad banks.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadInjectionReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadInjectionReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadInjectionReference.lean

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

import Definitions.hex_3f.hex_b5.Def_CVQC_CCZ_485c49caa0



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical ComplexOrder

private abbrev T := 14*10
private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DeadPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 T
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 T

/-- Complete accepted injection-layer mass for arbitrary flagged magic,
original strict raw records and both original terminal pad banks. -/
noncomputable def nativeUseOneBadInjectionAcceptedTrace {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : Masks v) (magic : CoordinateTriple v → ℂ)
    (φ : CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) : ℝ :=
  let η := nativeUseOneBadBareInput v bad magic (fun a d r => aux r * φ a d ())
  ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
    let ψ := nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y η
    ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
      ∑ l : LivePads v, ∑ d : DeadPads v,
        nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ))

/-- Per-history domination at a first relevant high injection location.
At a checked trap hit the actual coherent branch vanishes, and on the
other permutations its mass is bounded by the same ciphertext reference.
The flagged injection's arbitrary earlier history is retained. -/
theorem nativeUseOneBadInjection_firstHigh_ref_le {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : Masks v) (magic : CoordinateTriple v → ℂ)
    (φ : CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ)
    (syn : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn decoder = some (.inl j))
    (hInput : nativePlainMass (nativeUseOneBadBareInput v bad magic φ) ≤ 1) :
    nativeUseOneBadInjectionAcceptedTrace v split tr π raw bad q magic φ aux G ≤
      if (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn decoder (.inl j)).map π.symm.toEmbedding ⊆
        (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked then
        refMass (nativeUseLayerTerminalReference v split tr aux) G else 0 := by
  let η := nativeUseOneBadBareInput v bad magic φ
  let φ' := fun (a : CoordinateTriple v) (d : NativeUseOtherData bad) (r : Ref) => aux r * φ a d ()
  have hPos : 0 ≤ refMass (nativeUseLayerTerminalReference v split tr aux) G := by
    exact (RCLike.nonneg_iff.mp ((nativeUseLayerTerminalReference_posSemidef v split tr aux).mul_mul_conjTranspose_same G).trace_nonneg).1
  split
  · have hBudget := nativeUseLayerArbitraryLoadedBranch_referenceBudget v split tr π raw q η aux G
    dsimp only at hBudget
    unfold nativeUseOneBadInjectionAcceptedTrace
    have hRef := funext (nativeUseOneBadBareInput_mulRef v bad magic φ aux)
    rw [hRef]
    exact hBudget.trans ((mul_le_mul_of_nonneg_right hInput hPos).trans_eq (one_mul _))
  next hTrap =>
    have hHit : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j.1).map π.symm.toEmbedding ⊆
        nativeUsePacketUnchecked v split j.1 := hTrap
    have hZero : nativeUseOneBadInjectionAcceptedTrace v split tr π raw bad q magic φ aux G = 0 := by
      unfold nativeUseOneBadInjectionAcceptedTrace
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro y _
      have hBranch : nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y
          (nativeUseOneBadBareInput v bad magic φ') = 0 := by
        let I := CoordinateTriple v × NativeUseOtherData bad
        let z (a : I) := nativeUseOneBadInputColumns v split tr b bad
          (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2
        let u (a : I) := φ' a.1 a.2
        have hg (i : Fin 14) (hi : i ≠ bad) (a : I) :
            NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage 0 i) (z a i) :=
          nativeUseOneBadInputColumns_good v split tr b bad magic a i hi
        unfold nativeUseLayerArbitraryLoadedBranch
        rw [nativeUseOneBadBareInput_loads]
        exact nativeUseLayerPlain_oneBad_firstHighInjection_zero (Ref := Ref) (I := I)
          v split tr π raw b bad q syn decoder j hFirst hHit y z u hg
      change ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
        (∑ l : LivePads v, ∑ d : DeadPads v, nativePlainMass (G *ᵥ
          (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y
            (nativeUseOneBadBareInput v bad magic φ')))) = 0
      simp only [hBranch,Matrix.mulVec_zero,nativePlainMass,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero,mul_zero]
    exact hZero.le

end QSampVerif.CCZInjection


