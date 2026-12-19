-- Prove2me | Definitions.hex_c2.hex_a3.Def_CVQC_CCZ_8337951794
-- name    : CVQC_CCZ_8337951794
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:04:26.865944+00:00
-- url     : https://prove2.me/theorems/c2a3749b-7041-5b7d-b0cc-cb1c22c06d3d
-- title:
--   CCZ One Bad Layer Bare Reference
-- statement:
--   - **CCZ One Bad Layer Bare Reference.** The complete original loaded branch with arbitrary bare working and retired data, allowing an arbitrary flagged physical injection.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadLayerBareReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadLayerBareReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadLayerBareReference.lean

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



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1150000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical ComplexOrder

private abbrev T := 14*10
private abbrev Bank (v : ℕ) := Fin (14*3+14*6) → Report v
private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DeadPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 T
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 T

/-- The complete original loaded branch with arbitrary bare working
and retired data, allowing an arbitrary flagged physical injection. -/
noncomputable def nativeUseLayerArbitraryLoadedBranch {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Masks v) (y : Outcomes v split tr π raw b) (φ : NativeUseLayerBareRegister v 0 Ref → ℂ) :
    NativeUseLayerRegister v split tr T Ref → ℂ :=
  loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
    (nativeUseLayerDecodedPrepareAt v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 T q y
    (nativeUseLayerFutureTensor v split tr b 0 φ)

/-- The exact arbitrary loaded branch still preserves a separate
ciphertext reference tensor, including past malformed plaintext. -/
theorem nativeUseLayerArbitraryLoadedBranch_mulRef {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Masks v) (y : Outcomes v split tr π raw b) (p : R → S) (f : R → ℂ)
    (φ : NativeUseLayerBareRegister v 0 S → ℂ) :
    nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y
      (fun a => f a.2 * φ (nativeUseLayerBareMapRef v 0 p a)) =
      fun x => f x.2 * nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y φ
        (nativeUseLayerMapRef v split tr T p x) := by
  let mask := nativeUseLayerTapeMask v q
  have hMask : nativeUseLayerTapeFlipMatches v mask 0 T q := nativeUseLayerTapeMask_matches v q
  unfold nativeUseLayerArbitraryLoadedBranch
  rw [nativeUseLayerPlain_futureTensor v split tr π raw b mask 0 T (by decide) q hMask,
    nativeUseLayerPlain_futureTensor v split tr π raw b mask 0 T (by decide) q hMask,nativeUseLayerBareSuffix_mulRef]
  funext x
  exact nativeUseLayerFutureTensor_mulRef v split tr b T p f _ x

/-- Exact normalized terminal-pad average of one compatible branch,
including arbitrary flagged bare input. The scalar live mass appears
separately from the original ciphertext reference budget. -/
theorem nativeUseLayerArbitraryLoadedBranch_referenceMass {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Masks v) (y : Outcomes v split tr π raw b) (η : NativeUseLayerBareRegister v 0 Unit → ℂ)
    (aux : Ref → ℂ) (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) :
    let φ := fun a : NativeUseLayerBareRegister v 0 Ref => aux a.2 * η (nativeUseLayerBareMapRef v 0 (fun _ => ()) a)
    let ψ := nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y φ
    let β := nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y η
    ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
      (∑ l : LivePads v, ∑ d : DeadPads v, let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π l d
        nativePlainMass (G *ᵥ (P *ᵥ ψ))) =
      nativePlainMass β * refMass (nativeUseLayerTerminalReference v split tr aux) G := by
  dsimp only
  let φ := fun a : NativeUseLayerBareRegister v 0 Ref => aux a.2 * η (nativeUseLayerBareMapRef v 0 (fun _ => ()) a)
  let ψ := nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y φ
  let β := nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y η
  let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
  let E₀ := nativeUseLayerTerminalFlatEquiv v split tr Unit
  let u (a : Bank v) := β (E₀.symm (a,()))
  have hRef : ψ = (fun p : Bank v × Ref => u p.1 * aux p.2) ∘ E := by
    have h := nativeUseLayerArbitraryLoadedBranch_mulRef v split tr π raw b q y (fun _ : Ref => ()) aux η
    funext x
    have hMap : nativeUseLayerMapRef v split tr T (fun _ : Ref => ()) x = E₀.symm ((E x).1,()) := by
      apply E₀.injective
      rw [Equiv.apply_symm_apply]
      rcases x with ⟨pack,ref⟩; rfl
    have hOther : (E x).2 = x.2 := by rcases x with ⟨pack,ref⟩; rfl
    change ψ x = u (E x).1 * aux (E x).2
    calc
      ψ x = aux x.2 * β (nativeUseLayerMapRef v split tr T (fun _ : Ref => ()) x) := congrFun h x
      _ = _ := by rw [hMap,hOther]; exact mul_comm _ _
  have hMass : nativePlainMass u = nativePlainMass β := by
    unfold nativePlainMass
    rw [← E₀.symm.sum_comp (fun x => ‖β x‖ ^ 2),Fintype.sum_prod_type]
    simp only [Fintype.sum_unique,u]
  have hAvg := nativeUseLayerTerminalPadMatrix_referenceMass v split tr π u aux G
  dsimp only at hAvg
  rw [← hRef,hMass] at hAvg
  exact hAvg

/-- The exact original native injection instrument is uniformly
dominated by the ciphertext reference even with arbitrary flagged bare
input. The input mass appears as its only separate multiplier. -/
theorem nativeUseLayerArbitraryLoadedBranch_referenceBudget {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerBareRegister v 0 Unit → ℂ)
    (aux : Ref → ℂ) (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) :
    let φ := fun a : NativeUseLayerBareRegister v 0 Ref => aux a.2 * η (nativeUseLayerBareMapRef v 0 (fun _ => ()) a)
    (∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      let ψ := nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y φ
      ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
        ∑ l : LivePads v, ∑ d : DeadPads v,
          nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ))) ≤
      nativePlainMass η * refMass (nativeUseLayerTerminalReference v split tr aux) G := by
  dsimp only
  simp only [nativeUseLayerArbitraryLoadedBranch_referenceMass,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ ?_
  · exact nativeUseLayerPhysical_loadedMass_le v split tr π raw q η
  · have hPos := nativeUseLayerTerminalReference_posSemidef v split tr aux
    exact (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same G).trace_nonneg).1

end QSampVerif.CCZInjection


