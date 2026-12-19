-- Prove2me | Definitions.hex_72.hex_0b.Def_CVQC_CCZ_3057feb8a3
-- name    : CVQC_CCZ_3057feb8a3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:02:19.35063+00:00
-- url     : https://prove2.me/theorems/720b9949-9f17-56ca-85bd-7f46dc28ad6a
-- title:
--   CCZ Native Layer Reference Budget
-- statement:
--   - **CCZ Native Layer Reference Budget.** The literal compatible physical clear branch under one complete original Fourier tape. Both actual decoder refinements and hidden words remain explicit.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLayerReferenceBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerReferenceBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerReferenceBudget.lean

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

import Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572
import Definitions.hex_1e.hex_41.Def_CVQC_CCZ_b3c900b9dc
import Mathlib.LinearAlgebra.Matrix.Kronecker



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical ComplexOrder

private abbrev T := 14*10
private abbrev Bank (v : ℕ) := Fin (14*3+14*6) → Report v
private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DeadPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 T

private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 T

/-- The literal compatible physical clear branch under one complete
original Fourier tape. Both actual decoder refinements and hidden words
remain explicit. -/
noncomputable def nativeUseLayerCanonicalBranch {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Masks v) (y : Outcomes v split tr π raw b) (φ : NativeUseLayerData → Ref → ℂ) :
    NativeUseLayerRegister v split tr T Ref → ℂ :=
  loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
    (nativeUseLayerDecodedPrepareAt v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 T q y
    (nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ))

private theorem terminalFlat_map {R S : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (p : R → S) (x : NativeUseLayerRegister v split tr T R) :
    nativeUseLayerTerminalFlatEquiv v split tr S (nativeUseLayerMapRef v split tr T p x) =
      ((nativeUseLayerTerminalFlatEquiv v split tr R x).1,p x.2) := by
  rcases x with ⟨pack,ref⟩
  rfl

private theorem terminalFlat_ref {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr T Ref) : (nativeUseLayerTerminalFlatEquiv v split tr Ref x).2 = x.2 := by
  rcases x with ⟨pack,ref⟩
  rfl

/-- The exact normalized ciphertext reference in the original physical
terminal basis. Only the auxiliary ket is carried across the twirl. -/
noncomputable def nativeUseLayerTerminalReference {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : Ref → ℂ) :
    Matrix (NativeUseLayerRegister v split tr T Ref) (NativeUseLayerRegister v split tr T Ref) ℂ :=
  let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
  (liveReference (Bank v) (amplitudeDensity aux)).submatrix E E

theorem nativeUseLayerTerminalReference_posSemidef {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (aux : Ref → ℂ) :
    (nativeUseLayerTerminalReference v split tr aux).PosSemidef := by
  unfold nativeUseLayerTerminalReference liveReference
  apply Matrix.PosSemidef.submatrix
  apply Matrix.PosSemidef.kronecker _ (Matrix.posSemidef_vecMulVec_self_star aux)
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The physical fixed-branch acceptance mass, averaged over both sets of
original terminal pads, factors exactly into its live branch norm and the
same reference budget for every choice of decoded and hidden records. -/
theorem nativeUseLayerCanonicalBranch_referenceMass {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Masks v) (y : Outcomes v split tr π raw b) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) :
    let φ := fun a r => aux r * η a
    let ψ := nativeUseLayerCanonicalBranch v split tr π raw b q y φ
    let β := nativeUseLayerCanonicalBranch v split tr π raw b q y (fun a (_ : Unit) => η a)
    ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
      (∑ l : LivePads v, ∑ d : DeadPads v, let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π l d
        nativePlainMass (G *ᵥ (P *ᵥ ψ))) =
      nativePlainMass β * refMass (nativeUseLayerTerminalReference v split tr aux) G := by
  dsimp only
  let φ := fun a r => aux r * η a
  let ψ := nativeUseLayerCanonicalBranch v split tr π raw b q y φ
  let β := nativeUseLayerCanonicalBranch v split tr π raw b q y (fun a (_ : Unit) => η a)
  let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
  let E₀ := nativeUseLayerTerminalFlatEquiv v split tr Unit
  let u (a : Bank v) := β (E₀.symm (a,()))
  have hRef : ψ = (fun p : Bank v × Ref => u p.1 * aux p.2) ∘ E := by
    have h := nativeUseLayerPhysical_canonical_mulRef v split tr π raw b q (fun _ : Ref => ()) aux
      (fun a (_ : Unit) => η a) y
    funext x
    have hMap : nativeUseLayerMapRef v split tr T (fun _ : Ref => ()) x = E₀.symm ((E x).1,()) := by
      apply E₀.injective
      rw [Equiv.apply_symm_apply]
      exact terminalFlat_map v split tr (fun _ : Ref => ()) x
    change ψ x = u (E x).1 * aux (E x).2
    calc
      ψ x = aux x.2 * β (nativeUseLayerMapRef v split tr T (fun _ : Ref => ()) x) := congrFun h x
      _ = _ := by rw [hMap,terminalFlat_ref]; exact mul_comm _ _
  have hMass : nativePlainMass u = nativePlainMass β := by
    unfold nativePlainMass
    rw [← E₀.symm.sum_comp (fun x => ‖β x‖ ^ 2),Fintype.sum_prod_type]
    simp only [Fintype.sum_unique,u]
  have hAvg := nativeUseLayerTerminalPadMatrix_referenceMass v split tr π u aux G
  dsimp only at hAvg
  rw [← hRef,hMass] at hAvg
  exact hAvg

/-- For any original raw history and Fourier tape, averaging the actual
terminal pad and then summing all decoded refinements and compatible
hidden words costs at most one outer reference budget per unit of input
mass. The bound is uniform over the shared secret trap permutation. -/
theorem nativeUseLayerCanonicalBranch_referenceBudget {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) :
    let φ := fun a r => aux r * η a
    (∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      let ψ := nativeUseLayerCanonicalBranch v split tr π raw b q y φ
      ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
        ∑ l : LivePads v, ∑ d : DeadPads v,
          nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ))) ≤
      (∑ a, ‖η a‖ ^ 2) * refMass (nativeUseLayerTerminalReference v split tr aux) G := by
  dsimp only
  simp only [nativeUseLayerCanonicalBranch_referenceMass,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ ?_
  · have h := nativeUseLayerPhysical_canonicalMass_le v split tr π raw q (fun a (_ : Unit) => η a)
    dsimp only at h
    rw [nativeUseLayerBareEncode_loadMagic_mass] at h
    simpa only [nativeUseLayerCanonicalBranch,Fintype.sum_unique] using h
  · have hPos := nativeUseLayerTerminalReference_posSemidef v split tr aux
    exact (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same G).trace_nonneg).1

end QSampVerif.CCZInjection


