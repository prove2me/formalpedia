-- Prove2me | Definitions.hex_1e.hex_41.Def_CVQC_CCZ_b3c900b9dc
-- name    : CVQC_CCZ_b3c900b9dc
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:17:30.031569+00:00
-- url     : https://prove2.me/theorems/1e4148e2-f9e4-58f7-aa63-d78d1d2478da
-- title:
--   CCZ Native Terminal Twirl Mass
-- statement:
--   - **CCZ Native Terminal Twirl Mass.** Tracing one factor of a product amplitude retains the other density with the squared norm of the traced amplitude.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeTerminalTwirlMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTerminalTwirlMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTerminalTwirlMass.lean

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

import Definitions.hex_3e.hex_a6.Def_CVQC_CCZ_c4f88b1f57
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev Bank (v : ℕ) := Fin (14*3+14*6) → Report v
private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DeadPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- Tracing one factor of a product amplitude retains the other density
with the squared norm of the traced amplitude. -/
theorem traceExtracted_tensorAmplitude {A R : Type*} [Fintype A] (u : A → ℂ) (aux : R → ℂ) :
    traceExtracted (amplitudeDensity (fun p : A × R => u p.1 * aux p.2)) =
      ((nativePlainMass u : ℝ) : ℂ) • amplitudeDensity aux := by
  have hNorm (a : A) : u a * star (u a) = ((‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  ext r s
  change (∑ a, (u a * aux r) * star (u a * aux s)) =
    ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) * (aux r * star (aux s))
  rw [Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← hNorm,star_mul]
  ring

private theorem liveReference_realScale {A R : Type*} [Fintype A] [DecidableEq A]
    (c : ℝ) (X : Matrix R R ℂ) :
    liveReference A ((c : ℂ) • X) = (c : ℂ) • liveReference A X := by
  rw [liveReference,Matrix.kronecker_smul]
  rfl

/-- The original terminal pads convert the mass of any factorizable branch
under its outer ciphertext operator into the exact common reference mass
times the branch's live plaintext weight. -/
theorem nativeUseLayerTerminalPadMatrix_referenceMass {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (u : Bank v → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr (14*10) Ref) ℂ) :
    let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
    let χ := (fun p : Bank v × Ref => u p.1 * aux p.2) ∘ E
    ((Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹) *
      (∑ l : LivePads v, ∑ d : DeadPads v, let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π l d
        nativePlainMass (G *ᵥ (P *ᵥ χ))) =
      nativePlainMass u * refMass ((liveReference (Bank v) (amplitudeDensity aux)).submatrix E E) G := by
  dsimp only
  let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
  let χ := (fun p : Bank v × Ref => u p.1 * aux p.2) ∘ E
  let ρ := amplitudeDensity χ
  let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π
  let a := (Fintype.card (LivePads v) : ℝ)⁻¹ * (Fintype.card (DeadPads v) : ℝ)⁻¹
  let S := (a : ℂ) • ∑ l : LivePads v, ∑ d : DeadPads v, P l d * ρ * (P l d)ᴴ
  have hTerm (l : LivePads v) (d : DeadPads v) :
      nativePlainMass (G *ᵥ (P l d *ᵥ χ)) = refMass (P l d * ρ * (P l d)ᴴ) G := by
    rw [Matrix.mulVec_mulVec]
    change (∑ b, ‖((G * P l d) *ᵥ χ) b‖ ^ 2) = _
    rw [← refMass_ket]
    simp only [refMass,ρ,amplitudeDensity,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hAverage : S = (liveReference (Bank v) (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
    unfold S a
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    exact nativeUseLayerTerminalPadMatrix_twirl v split tr π ρ
  have hPlain : ρ.submatrix E.symm E.symm = amplitudeDensity (fun p : Bank v × Ref => u p.1 * aux p.2) := by
    ext p q
    simp only [ρ,χ,amplitudeDensity,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Function.comp_apply,Equiv.apply_symm_apply]
  change a * (∑ l : LivePads v, ∑ d : DeadPads v, nativePlainMass (G *ᵥ (P l d *ᵥ χ))) = _
  simp only [hTerm, ← refMass_sum, ← refMass_realScale]
  change refMass S G = _
  rw [hAverage,hPlain,traceExtracted_tensorAmplitude,liveReference_realScale]
  have hScale := congrFun (congrFun (Matrix.submatrix_smul (nativePlainMass u : ℂ)
    (liveReference (Bank v) (amplitudeDensity aux))) E) E
  rw [hScale]
  change refMass ((nativePlainMass u : ℂ) • (liveReference (Bank v) (amplitudeDensity aux)).submatrix E E) G = _
  rfl

end QSampVerif.CCZInjection


