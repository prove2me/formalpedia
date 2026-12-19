-- Prove2me | Definitions.hex_7d.hex_3d.Def_CVQC_CCZ_e23cf4aabb
-- name    : CVQC_CCZ_e23cf4aabb
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:15:41.336232+00:00
-- url     : https://prove2.me/theorems/7d3d0a0a-883d-5be7-a40d-b9f07f4facec
-- title:
--   CCZ Native Layer Outer Budget
-- statement:
--   - **CCZ Native Layer Outer Budget.** One chronological public report and its separate hidden Fourier index.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLayerOuterBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerOuterBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerOuterBudget.lean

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

import Definitions.hex_07.hex_46.Def_CVQC_CCZ_78d45d4dc3
import Definitions.hex_60.hex_dc.Def_CVQC_CCZ_ef83d89df7
import Definitions.hex_66.hex_e2.Def_CVQC_CCZ_59dfb457a0



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical ComplexOrder

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- One chronological public report and its separate hidden Fourier index. -/
abbrev NativeUseLayerOuterCut (v k : ℕ) := (W v k × W v k) × W v k

private def ununit (A : Type*) : A ≃ A × Unit where
  toFun a := (a,())
  invFun x := x.1
  left_inv _ := rfl
  right_inv := by rintro ⟨_,⟨⟩⟩; rfl

private def flattenLive (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerLive v split tr N ≃ (Fin (14*3+14*6) → Report v) :=
  (ununit _).trans ((nativeUseLayerTerminalFlatEquiv v split tr Unit).trans (ununit _).symm)

private theorem flattenLive_apply {Ref : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (a : NativeUseLayerLive v split tr N) (r : Ref) :
    nativeUseLayerTerminalFlatEquiv v split tr Ref (a,r) = (flattenLive v split tr a,r) := by
  rfl

/-- The canonical physical reference at any original cut, independent
of secret pads, decoded settings and the shared permutation. -/
noncomputable def nativeUseLayerLiveReference {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (aux : Ref → ℂ) :
    Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ :=
  liveReference (NativeUseLayerLive v split tr k) (amplitudeDensity aux)

theorem nativeUseLayerLiveReference_posSemidef {Ref : Type*} [Fintype Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (aux : Ref → ℂ) :
    (nativeUseLayerLiveReference v split tr k aux).PosSemidef := by
  unfold nativeUseLayerLiveReference liveReference
  apply Matrix.PosSemidef.kronecker _ (Matrix.posSemidef_vecMulVec_self_star aux)
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The reference propagated by the physical outer schedule at its final
cut is exactly the reference obtained by averaging both original pad banks. -/
theorem nativeUseLayerTerminalReference_eq_liveReference {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (aux : Ref → ℂ) :
    nativeUseLayerTerminalReference v split tr aux = nativeUseLayerLiveReference v split tr N aux := by
  ext ⟨a,r⟩ ⟨b,s⟩
  let F := flattenLive v split tr
  have hCard := Fintype.card_congr F
  simp only [nativeUseLayerTerminalReference,nativeUseLayerLiveReference,Matrix.submatrix_apply,
    flattenLive_apply,liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,
    hCard]
  by_cases h : a = b
  · subst b
    simp
  · have hF : flattenLive v split tr a ≠ flattenLive v split tr b := fun hf => h (F.injective hf)
    simp only [if_neg h,if_neg hF]

/-- The literal unpadded public ciphertext gate at each active cut transports
the maximum-entropy physical reference to the next reference and the new
uniform measured word, even for an arbitrary private auxiliary ket. -/
theorem nativeUseLayerPrepareAt_reference {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : Ref → ℂ) (k : ℕ) (hk : k < N) :
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr k
    Pᴴ * P = 1 ∧
      P * nativeUseLayerLiveReference v split tr k aux * Pᴴ =
        extendMeasuredReference (nativeUseLayerGroupWidth v k) (nativeUseLayerLiveReference v split tr (k+1) aux) := by
  dsimp only
  refine ⟨(nativeUseLayerPrepareAt_unitary v split tr k hk).1,?_⟩
  rw [nativeUseLayerPrepareAt_transport]
  let Q := nativeUseLayerCorePrepare v split tr k
  have hQ : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := nativeUseLayerCorePrepare_unitary v split tr k hk
  let dWord : DecidableEq (W v k) := inferInstance
  let dNext : DecidableEq (NativeUseLayerLive v split tr (k+1)) := inferInstance
  let dProd := @instDecidableEqProd (W v k) (NativeUseLayerLive v split tr (k+1)) dWord dNext
  have hQ₂ : Q * Qᴴ = (@Matrix.one (W v k × NativeUseLayerLive v split tr (k+1)) ℂ dProd
      Complex.instZero Complex.instOne).one := by
    rw [hQ.2]
    exact congrArg (fun d => (@Matrix.one (W v k × NativeUseLayerLive v split tr (k+1)) ℂ d
      Complex.instZero Complex.instOne).one) (Subsingleton.elim _ _)
  have h := loadedRound_reference_transport (m := nativeUseLayerGroupWidth v k)
    (L₀ := NativeUseLayerLive v split tr k) (L := NativeUseLayerLive v split tr (k+1))
    (S := Ref) Q ⟨hQ.1,hQ₂⟩ (amplitudeDensity aux)
  exact h.2

/-- The complete adaptive physical outer history preserves the initial
reference budget at all 140 cuts, with the exact terminal reference of
the accepted logical branch. The malicious operator may depend on every
prior raw report. -/
theorem nativeUseLayerOuter_collectiveReferenceBudget {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < N → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    (∑ h : ∀ i : Fin N, NativeUseLayerOuterCut v i,
      refMass (nativeUseLayerTerminalReference v split tr aux) (physicalRawOuterOperator m V P M initial N h)) ≤
      refMass (nativeUseLayerLiveReference v split tr 0 aux) initial := by
  dsimp only
  rw [nativeUseLayerTerminalReference_eq_liveReference]
  exact physicalRawOuterOperator_collective_budget (nativeUseLayerGroupWidth v)
    (fun k => NativeUseLayerRegister v split tr k Ref) (nativeUseLayerPrepareAt v split tr) M initial
    (fun k => nativeUseLayerLiveReference v split tr k aux) N
    (fun k hk => (nativeUseLayerPrepareAt_reference v split tr aux k hk).1) hM
    (fun k _ => nativeUseLayerLiveReference_posSemidef v split tr (k+1) aux)
    (fun k hk => (nativeUseLayerPrepareAt_reference v split tr aux k hk).2)

end QSampVerif.CCZInjection


