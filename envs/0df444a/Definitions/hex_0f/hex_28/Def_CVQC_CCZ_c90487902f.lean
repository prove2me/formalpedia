-- Prove2me | Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
-- name    : CVQC_CCZ_c90487902f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T15:49:48.631043+00:00
-- url     : https://prove2.me/theorems/0f2819c1-f5e0-5600-a971-e1fdc2d28bb8
-- title:
--   CCZ Native Placed Trap Rejection
-- statement:
--   - **CCZ Native Placed Trap Rejection.** Moving the clear canonical branch through the loading addresses preserves the exact factorization into the next resource and coherent working state.
--   - **CCZ Native Raw Table.** Record the original Hadamard, controlled and direct packets in actual local consumed-word coordinates.
--   - **CCZ Discarded Pad Average.** Flatten the discarded physical packet bank with no wire reordering within any packet.
--   - **CCZ Native Loaded Spectators.** Change only the separately retained reference in a loaded input.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativePlacedTrapRejection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedTrapRejection.lean), [Lem_QSampVerif_CCZNativeRawTable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRawTable.lean), [Lem_QSampVerif_CCZDiscardedPadAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZDiscardedPadAverage.lean), [Lem_QSampVerif_CCZNativeLoadedSpectators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLoadedSpectators.lean), [Lem_QSampVerif_CCZNativePacketTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePacketTwirl.lean), [Lem_QSampVerif_CCZNativeReadMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeReadMass.lean), [Lem_QSampVerif_CCZNativeControllerTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeControllerTape.lean), [Lem_QSampVerif_CCZNativePlacedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedReference.lean), [Lem_QSampVerif_CCZNativeDecodedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeDecodedReference.lean), [Lem_QSampVerif_CCZNativeLayerProductStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerProductStep.lean), [Lem_QSampVerif_CCZNativeLayerProductReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerProductReplay.lean), [Lem_QSampVerif_CCZNativeLayerTrapRejection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerTrapRejection.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedTrapRejection.lean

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

import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedTrapRejection


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate1_W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private theorem cvqcPrivate1_lowerWidth (s : Fin 11) : (nativeUseLowerCount s / 2) * 2 = nativeUseLowerCount s := by
  fin_cases s <;> decide

private theorem cvqcPrivate1_loadedWidth (s : Fin 10) : nativeUseWorkingCount s.castSucc =
    nativeUseLoadedWorkingCount (nativeUseLayerGroup s) := by
  fin_cases s <;> rfl

private theorem cvqcPrivate1_prelude_mulRef {A B : Type*} (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → B → ℂ) (proj : A → B) (g : A → ℂ) :
    nativeUseClearLogicalPrelude s (fun a r => g r * φ a (proj r)) =
      fun a r => g r * nativeUseClearLogicalPrelude s φ a (proj r) := by
  fin_cases s <;> rfl

private theorem cvqcPrivate1_nativeUseClearBoundary_prelude {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    nativeUseCutPreludeMatrix (Ref := Ref) v split tr s *ᵥ nativeUseClearBoundary v split tr b s.castSucc φ =
      nativeUseClearBoundary v split tr b s.castSucc (nativeUseClearLogicalPrelude s φ) := by
  let n := nativeUseWorkingCount s.castSucc
  let A := NativeUseResourceTail v split tr s (10-s) ×
    (RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref)
  let p (x : A) := x.2.2
  let g (x : A) := nativeUseClearResourceTail v split tr b s (10-s) x.1 *
    nativeUseClearLower v tr (nativeUseLowerCount s.castSucc / 2)
      (x.2.1 ∘ (finCongr (cvqcPrivate1_lowerWidth s.castSucc)))
  let lift (ψ : Qubits n → Ref → ℂ) (a : Qubits n) (r : A) := g r * ψ a (p r)
  have hEnc (ψ : Qubits n → Ref → ℂ) :
      nativeUseClearBoundary v split tr b s.castSucc ψ =
        fun x : NativeUseRegister v split tr s.castSucc Ref =>
          encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (lift ψ) x.1 x.2 := by
    funext x
    exact (encodeRegister_mulRef v n (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ p g x.1 x.2).symm
  rw [hEnc φ, nativeUseCutPreludeMatrix_encoded, hEnc]
  have h := cvqcPrivate1_prelude_mulRef s φ p g
  change nativeUseClearLogicalPrelude s (lift φ) = lift (nativeUseClearLogicalPrelude s φ) at h
  rw [h]

private theorem cvqcPrivate1_loadedBankFactor {A Ref : Type*} (v n : ℕ) (φ : Qubits n → Ref → ℂ)
    (p : A → Ref) (g : A → ℂ) (a : RegisterBasis v n) (r : A)
    (fresh tail lower : ℂ) (h : g r = tail*lower) :
    (fresh*tail)*lower*encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a (p r) =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun d z => g z * φ d (p z)) a r * fresh := by
  rw [encodeRegister_mulRef, h]
  ring

private noncomputable def cvqcPrivate1_nativeUseCutFocusedLogical {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (a : Qubits (nativeUseLoadedWorkingCount (nativeUseLayerGroup s))) (r : NativeUseCutSpectators v split tr s Ref) : ℂ :=
  nativeUseCutSpectatorCoeff v split tr b s r * φ (cast (congrArg Qubits (cvqcPrivate1_loadedWidth s).symm) a) r.2.2

/-- Moving the clear canonical branch through the loading addresses preserves
the exact factorization into the next resource and coherent working state. -/
theorem nativeUseClearBoundary_loaded {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    nativeUseClearBoundary v split tr b s.castSucc φ ∘ (nativeUseCutLoadEquiv v split tr s Ref).symm =
      nativeUseLoadedClearState v split tr b (nativeUseLayerGroup s)
        (cvqcPrivate1_nativeUseCutFocusedLogical v split tr b s φ) := by
  funext x
  fin_cases s
  · exact cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (0 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (0 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · have h := cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (1 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (1 : Fin 10)) x.1 x.2 (1:ℂ) _ _ rfl
    exact h.trans (mul_one _)
  · exact cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (2 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (2 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · exact cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (3 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (3 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · exact cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (4 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (4 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · have h := cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (5 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (5 : Fin 10)) x.1 x.2 (1:ℂ) _ _ rfl
    exact h.trans (mul_one _)
  · exact cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (6 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (6 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · have h := cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (7 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (7 : Fin 10)) x.1 x.2 (1:ℂ) _ _ rfl
    exact h.trans (mul_one _)
  · exact cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (8 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (8 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl
  · exact cvqcPrivate1_loadedBankFactor v _ φ (fun r : NativeUseCutSpectators v split tr (9 : Fin 10) Ref => r.2.2) (nativeUseCutSpectatorCoeff v split tr b (9 : Fin 10)) x.2.1 x.2.2 _ _ _ rfl

/-- The original addressed physical cut gives zero on the clear encoded
input whenever the shifted compatible row hits any measured trap. -/
theorem nativeUseClearStep_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (q : cvqcPrivate1_W v s × cvqcPrivate1_W v s) (w : cvqcPrivate1_W v s)
    (hW : w ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ
      nativeUseClearBoundary v split tr b s.castSucc φ) = 0 := by
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) (w+q.1)
  let ψ := nativeUseClearBoundary v split tr b s.castSucc φ
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  have hSlice : T * U = Fᴴ * (T * C) := nativeUsePlacedDecodedPrepare_slice v split tr π s b (w+q.1)
  have hZero : T *ᵥ (C *ᵥ ψ) = 0 := by
    funext x
    change (measuredWordSlice (w+q.1) *ᵥ (C *ᵥ ψ)) x = 0
    rw [nativeMeasuredWordSlice_mulVec]
    unfold C ψ
    rw [nativeUsePlacedClearPrepare_route_mulVec, cvqcPrivate1_nativeUseClearBoundary_prelude, nativeUseClearBoundary_loaded]
    exact nativeUseLoaded_trap_zero v split tr π b (nativeUseLayerGroup s)
      (cvqcPrivate1_nativeUseCutFocusedLogical v split tr b s (nativeUseClearLogicalPrelude s φ)) w q hW hTrap
      ((nativeUseCutSurvivorEquiv v split tr s Ref).symm x)
  change T *ᵥ (U *ᵥ ψ) = 0
  rw [Matrix.mulVec_mulVec, hSlice, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZero, Matrix.mulVec_zero]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRawTable


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate2_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev cvqcPrivate2_G (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private def cvqcPrivate2_oneBellWord (v : ℕ) : BellRecord v ≃ cvqcPrivate2_G v (.hadamard 0) :=
  (Equiv.funUnique (Fin 1) (BellRecord v)).symm.trans (packBellWords v 1)

/-- Record the original Hadamard, controlled and direct packets in actual
local consumed-word coordinates. -/
def nativeUseRawGroupEquiv (v : ℕ) : UseRawRecord v ≃ (∀ g : NativeUseGroup, cvqcPrivate2_G v g) where
  toFun raw g := match g with
    | .hadamard j => cvqcPrivate2_oneBellWord v (raw.1 j)
    | .controlled j => packBellWords v 8 (raw.2.1 j)
    | .direct j => useReportWord v (raw.2.2 j)
  invFun w :=
    (fun j => (cvqcPrivate2_oneBellWord v).symm (w (.hadamard j)),
      fun j => (packBellWords v 8).symm (w (.controlled j)),
      fun j => (useReportWord v).symm (w (.direct j)))
  left_inv raw := by
    rcases raw with ⟨h,c,d⟩
    simp only [Equiv.symm_apply_apply]
  right_inv w := by
    funext g
    cases g <;> simp only [Equiv.apply_symm_apply]

private noncomputable def cvqcPrivate2_localAddress : Fin (14*10) ≃ Fin 14 × NativeUseGroup :=
  (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin (14*10)).symm.trans
    ((Equiv.refl (Fin 14)).prodCongr nativeUseGroupEquiv)

private theorem cvqcPrivate2_address_group (k : Fin (14*10)) :
    (cvqcPrivate2_localAddress.symm.symm k).2 = nativeUseLayerGroup (nativeUseLayerAddress k).2 := by
  rw [Equiv.symm_symm]
  change nativeUseGroupEquiv (nativeUseLayerAddress k).2 =
    nativeUseGroupEquiv (Fin.ofNat 10 (nativeUseLayerAddress k).2.val)
  apply congrArg nativeUseGroupEquiv
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (nativeUseLayerAddress k).2.isLt).symm

private theorem cvqcPrivate2_rawGroup_cast (v : ℕ) (raw : UseRawRecord v) {g h : NativeUseGroup} (e : g = h) :
    cast (congrArg (cvqcPrivate2_G v) e) (nativeUseRawGroupEquiv v raw g) = nativeUseRawGroupEquiv v raw h := by
  cases e
  rfl

private def cvqcPrivate2_uncurryLocal (v : ℕ) : (Fin 14 → ∀ g : NativeUseGroup, cvqcPrivate2_G v g) ≃
    (∀ a : Fin 14 × NativeUseGroup, cvqcPrivate2_G v a.2) where
  toFun x a := x a.1 a.2
  invFun x i g := x (i,g)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The complete original raw reports are exactly the public word table
on the 140 chronological addressed physical groups. -/
noncomputable def nativeUseLayerRawTableEquiv (v : ℕ) :
    (Fin 14 → UseRawRecord v) ≃ (∀ i : Fin (14*10), cvqcPrivate2_W v i) :=
  (Equiv.piCongrRight (fun _ : Fin 14 => nativeUseRawGroupEquiv v)).trans
    ((cvqcPrivate2_uncurryLocal v).trans
      ((Equiv.piCongrLeft' (fun a : Fin 14 × NativeUseGroup => cvqcPrivate2_G v a.2) cvqcPrivate2_localAddress.symm).trans
        (Equiv.piCongrRight fun k =>
          (Equiv.cast (congrArg (cvqcPrivate2_G v) (cvqcPrivate2_address_group k))).trans (nativeUseLayerWordEquiv v k).symm)))

/-- Read the addressed native group's raw word from the chronological
layer table in that group's original local coordinates. -/
theorem nativeUseLayerRawTableEquiv_local (v : ℕ) (raw : Fin 14 → UseRawRecord v) (k : Fin (14*10)) :
    nativeUseLayerWordEquiv v k (nativeUseLayerRawTableEquiv v raw k) =
      nativeUseRawGroupEquiv v (raw (nativeUseLayerAddress k).1) (nativeUseLayerGroup (nativeUseLayerAddress k).2) := by
  let E := nativeUseLayerWordEquiv v k
  let i := (nativeUseLayerAddress k).1
  change E (E.symm (cast (congrArg (cvqcPrivate2_G v) (cvqcPrivate2_address_group k))
    (nativeUseRawGroupEquiv v (raw i) (cvqcPrivate2_localAddress.symm.symm k).2))) = _
  rw [E.apply_symm_apply,cvqcPrivate2_rawGroup_cast v (raw i) (cvqcPrivate2_address_group k)]

private theorem cvqcPrivate2_loadedNativeUseRound_raw_group {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord) (g : NativeUseGroup) :
    (loadedNativeUseRound (Out := Unit) (Ref := Ref) v split tr π g raw b 0).raw =
      nativeUseRawGroupEquiv v raw g := by
  cases g <;> rfl

private noncomputable instance cvqcPrivate2_instFintypeNativeUseLayerSpectators {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- Each raw word in the public table is the exact word of the original
loaded physical verifier, for every private permutation and refinement. -/
theorem nativeUseLayerRawTableEquiv_original (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    nativeUseLayerRawTableEquiv v raw k = nativeUseLayerOriginalRawAt v split tr π raw b k := by
  unfold nativeUseLayerOriginalRawAt
  rw [dif_pos k.isLt]
  let s := (nativeUseLayerAddress k).2
  let i := (nativeUseLayerAddress k).1
  let g := nativeUseLayerGroup s
  let R := NativeUseCutSpectators v split tr s (NativeUseLayerSpectators v split tr k Unit)
  change (nativeUseLayerWordEquiv v k).symm
      (cast (congrArg (cvqcPrivate2_G v) (cvqcPrivate2_address_group k)) (nativeUseRawGroupEquiv v (raw i) (cvqcPrivate2_localAddress.symm.symm k).2)) =
    (nativeUseLayerWordEquiv v k).symm
      (loadedNativeUseRound (Ref := R) (Out := Unit) v split tr π g (raw i) (b i) 0).raw
  rw [cvqcPrivate2_rawGroup_cast v (raw i) (cvqcPrivate2_address_group k)]
  exact congrArg (nativeUseLayerWordEquiv v k).symm
    (cvqcPrivate2_loadedNativeUseRound_raw_group (Ref := R) v split tr π (raw i) (b i) g).symm

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZDiscardedPadAverage


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate3_Width (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate3_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate3_PacketBank (v n : ℕ) := Fin n → Report v
private abbrev cvqcPrivate3_PadBank (v n : ℕ) := Fin n → Report v × Report v

/-- Flatten the discarded physical packet bank with no wire reordering
within any packet. -/
def discardedPacketWord (v n : ℕ) : cvqcPrivate3_PacketBank v n ≃ cvqcPrivate3_Word (n * cvqcPrivate3_Width v) where
  toFun p j :=
    let i := (finProdFinEquiv : Fin n × Fin (cvqcPrivate3_Width v) ≃ Fin (n * cvqcPrivate3_Width v)).symm j
    useReportWord v (p i.1) i.2
  invFun w j := (useReportWord v).symm (fun i => w (finProdFinEquiv (j,i)))
  left_inv p := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv w := by
    funext j
    simp only [Prod.eta, Equiv.apply_symm_apply]

private theorem cvqcPrivate3_discardedPacketWord_add (v n : ℕ) (p q : cvqcPrivate3_PacketBank v n) :
    discardedPacketWord v n (p+q) = discardedPacketWord v n p + discardedPacketWord v n q := rfl

private theorem cvqcPrivate3_discardedPacketWord_dot (v n : ℕ) (p q : cvqcPrivate3_PacketBank v n) :
    discardedPacketWord v n p ⬝ᵥ discardedPacketWord v n q = ∑ i, p i ⬝ᵥ q i := by
  let e : Fin n × Fin (cvqcPrivate3_Width v) ≃ Fin (n * cvqcPrivate3_Width v) := finProdFinEquiv
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => (discardedPacketWord v n p) j * (discardedPacketWord v n q) j),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [discardedPacketWord, Equiv.coe_fn_mk, e, Equiv.symm_apply_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun j => p i j * q i j)

/-- The independently sampled pairs of original X and Z masks on these
discarded packets are exactly a single independent full Pauli pad. -/
def discardedPadEquiv (v n : ℕ) : cvqcPrivate3_PadBank v n ≃ cvqcPrivate3_Word (n*cvqcPrivate3_Width v) × cvqcPrivate3_Word (n*cvqcPrivate3_Width v) where
  toFun k := (discardedPacketWord v n (fun j => (k j).1),discardedPacketWord v n (fun j => (k j).2))
  invFun p j := ((discardedPacketWord v n).symm p.1 j,(discardedPacketWord v n).symm p.2 j)
  left_inv k := by funext j; simp only [Equiv.symm_apply_apply, Prod.eta]
  right_inv p := by simp only [Equiv.apply_symm_apply, Prod.eta]

/-- The literal pad operator of the discarded lower packets before averaging. -/
noncomputable def discardedPacketPadMatrix (v n : ℕ) (k : cvqcPrivate3_PadBank v n) :
    Matrix (cvqcPrivate3_PacketBank v n) (cvqcPrivate3_PacketBank v n) ℂ :=
  let b := discardedPadEquiv v n k
  (binaryPad b.1 b.2).submatrix (discardedPacketWord v n) (discardedPacketWord v n)

private theorem cvqcPrivate3_sign_sum {I : Type*} [Fintype I] (x : I → ZMod 2) :
    PauliBinary.sign (∑ i, x i) = ∏ i, PauliBinary.sign (x i) := by
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, PauliBinary.sign_add, ih]

theorem discardedPacketPadMatrix_apply (v n : ℕ) (k : cvqcPrivate3_PadBank v n)
    (ψ : cvqcPrivate3_PacketBank v n → ℂ) (out : cvqcPrivate3_PacketBank v n) :
    (discardedPacketPadMatrix v n k *ᵥ ψ) out =
      applyPacketPads (Equiv.refl _) (fun i => padComponents (Positions v) (k i))
        (fun x (_ : Unit) => ψ x) out () := by
  change (∑ x : cvqcPrivate3_PacketBank v n, (if discardedPacketWord v n x =
      discardedPacketWord v n out + discardedPacketWord v n (fun i => (k i).1)
    then PauliBinary.sign (discardedPacketWord v n (fun i => (k i).2) ⬝ᵥ discardedPacketWord v n x)
    else 0) * ψ x) = _
  rw [← cvqcPrivate3_discardedPacketWord_add]
  simp only [(discardedPacketWord v n).injective.eq_iff, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, cvqcPrivate3_discardedPacketWord_dot, cvqcPrivate3_sign_sum]
  rfl

/-- Deleting the original lower-track pad keys replaces the entire discarded
packet bank with an independent maximally mixed state, before the outer
ciphertext residual acts. This holds on all joint input operators. -/
theorem discardedPacketPadMatrix_average {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (ρ : Matrix (cvqcPrivate3_PacketBank v n × Ref) (cvqcPrivate3_PacketBank v n × Ref) ℂ) :
    (Fintype.card (cvqcPrivate3_PadBank v n) : ℂ)⁻¹ •
      (∑ k : cvqcPrivate3_PadBank v n, let P := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
        P * ρ * Pᴴ) =
      Matrix.of fun x y => if x.1 = y.1 then (Fintype.card (cvqcPrivate3_PacketBank v n) : ℂ)⁻¹ *
        ∑ a : cvqcPrivate3_PacketBank v n, ρ (a,x.2) (a,y.2)
      else 0 := by
  let E := discardedPadEquiv v n
  let W := discardedPacketWord v n
  let e := W.prodCongr (Equiv.refl Ref)
  let τ := ρ.submatrix e.symm e.symm
  let average := fun (k : cvqcPrivate3_Word (n*cvqcPrivate3_Width v) × cvqcPrivate3_Word (n*cvqcPrivate3_Width v)) =>
    let P := binaryPad k.1 k.2 ⊗ₖ (1 : Matrix Ref Ref ℂ)
    P * τ * Pᴴ
  have hρ : ρ = τ.submatrix e e := by
    simp [τ, Matrix.submatrix_submatrix]
  have hf (k : cvqcPrivate3_PadBank v n) :
      (discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ *
        (discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ))ᴴ = (average (E k)).submatrix e e := by
    let P := binaryPad (E k).1 (E k).2 ⊗ₖ (1 : Matrix Ref Ref ℂ)
    change P.submatrix e e * ρ * (P.submatrix e e)ᴴ = (P * τ * Pᴴ).submatrix e e
    rw [hρ, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp_rw [hf]
  have hs := Equiv.sum_comp E (fun k => (average k).submatrix e e)
  rw [hs, Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul, ← pow_two, ← one_div,
    Fintype.sum_prod_type]
  have hAvg := pauli_one_time_pad_secrecy τ
  ext a b
  have hEntry := congrArg (fun M => M (e a) (e b)) hAvg
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply] at hEntry ⊢
  change (1 / (Fintype.card (cvqcPrivate3_Word (n*cvqcPrivate3_Width v)) : ℂ)^2) •
      (∑ x : cvqcPrivate3_Word (n*cvqcPrivate3_Width v), ∑ z : cvqcPrivate3_Word (n*cvqcPrivate3_Width v), average (x,z) (e a) (e b)) =
      (if W a.1 = W b.1 then 1 / (Fintype.card (cvqcPrivate3_Word (n*cvqcPrivate3_Width v)) : ℂ) *
        ∑ x : cvqcPrivate3_Word (n*cvqcPrivate3_Width v), τ (x,a.2) (x,b.2) else 0) at hEntry
  simp only [W.injective.eq_iff] at hEntry
  have hSum : (∑ x : cvqcPrivate3_Word (n*cvqcPrivate3_Width v), τ (x,a.2) (x,b.2)) =
      ∑ x : cvqcPrivate3_PacketBank v n, ρ (x,a.2) (x,b.2) := by
    rw [← Equiv.sum_comp W (fun x => τ (x,a.2) (x,b.2))]
    apply Finset.sum_congr rfl
    intro x _
    change ρ (e.symm (e (x,a.2))) (e.symm (e (x,b.2))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hSum] at hEntry
  rw [Fintype.card_congr W, ← one_div]
  exact hEntry


/-- Prepare a concrete basis label of the discarded bank in the outer
operator with the surviving reference untouched. -/
def discardedBasisInclusion {A R : Type*} [DecidableEq A] [DecidableEq R] (a : A) :
    Matrix (A × R) R ℂ :=
  Matrix.of fun x y => if x.1 = a ∧ x.2 = y then 1 else 0

private theorem cvqcPrivate3_discardedBasisInclusion_entry {A R : Type*} [Fintype R]
    [DecidableEq A] [DecidableEq R] (a : A) (ρ : Matrix R R ℂ) (x y : A × R) :
    (discardedBasisInclusion (R := R) a * ρ * (discardedBasisInclusion (R := R) a)ᴴ) x y =
      if x.1 = a ∧ y.1 = a then ρ x.2 y.2 else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, discardedBasisInclusion, Matrix.of_apply]
  by_cases hx : x.1 = a <;> by_cases hy : y.1 = a <;>
    simp [hx, hy, ite_mul, mul_ite]

/-- The normalized discarded factor can be represented by outer basis
labels, each with the same normalized reference weight. -/
theorem sum_discardedBasisInclusions {A R : Type*} [Fintype A] [Fintype R]
    [DecidableEq A] [DecidableEq R] (ρ : Matrix R R ℂ) :
    (∑ a : A, discardedBasisInclusion (R := R) a * ρ * (discardedBasisInclusion (R := R) a)ᴴ) =
      (1 : Matrix A A ℂ) ⊗ₖ ρ := by
  ext x y
  simp only [Matrix.sum_apply, cvqcPrivate3_discardedBasisInclusion_entry]
  change _ = (1 : Matrix A A ℂ) x.1 y.1 * ρ x.2 y.2
  rw [Matrix.one_apply]
  by_cases h : x.1 = y.1
  · simp [h]
  · rw [if_neg h, zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    have ha : ¬ (x.1 = a ∧ y.1 = a) := fun hf => h (hf.1.trans hf.2.symm)
    rw [if_neg ha]

/-- Removing the discarded output keys gives an explicit basis-averaged
ciphertext operator with the surviving plaintext input kept under its pad. -/
theorem discardedPacketPadMatrix_sharedResidual {B Ref : Type*}
    [Fintype Ref] [DecidableEq Ref] (v n : ℕ)
    (ρ : Matrix (cvqcPrivate3_PacketBank v n × Ref) (cvqcPrivate3_PacketBank v n × Ref) ℂ)
    (G : Matrix B (cvqcPrivate3_PacketBank v n × Ref) ℂ) :
    let σ := Matrix.of fun a b : Ref => ∑ x : cvqcPrivate3_PacketBank v n, ρ (x,a) (x,b)
    (Fintype.card (cvqcPrivate3_PadBank v n) : ℂ)⁻¹ •
      (∑ k : cvqcPrivate3_PadBank v n, let P := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
        G * (P * ρ * Pᴴ) * Gᴴ) =
    (Fintype.card (cvqcPrivate3_PacketBank v n) : ℂ)⁻¹ •
      (∑ a : cvqcPrivate3_PacketBank v n, let R : Matrix B Ref ℂ := G * (discardedBasisInclusion (R := Ref) a)
        R * σ * Rᴴ) := by
  let σ : Matrix Ref Ref ℂ := Matrix.of fun a b => ∑ x : cvqcPrivate3_PacketBank v n, ρ (x,a) (x,b)
  let T (k : cvqcPrivate3_PadBank v n) := let P := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
    P * ρ * Pᴴ
  have h : (Fintype.card (cvqcPrivate3_PadBank v n) : ℂ)⁻¹ • (∑ k : cvqcPrivate3_PadBank v n, T k) =
      (Fintype.card (cvqcPrivate3_PacketBank v n) : ℂ)⁻¹ • ((1 : Matrix (cvqcPrivate3_PacketBank v n) (cvqcPrivate3_PacketBank v n) ℂ) ⊗ₖ σ) := by
    rw [discardedPacketPadMatrix_average]
    ext x y
    change (if x.1 = y.1 then _ else 0) = (Fintype.card (cvqcPrivate3_PacketBank v n) : ℂ)⁻¹ *
      ((1 : Matrix (cvqcPrivate3_PacketBank v n) (cvqcPrivate3_PacketBank v n) ℂ) x.1 y.1 * σ x.2 y.2)
    rw [Matrix.one_apply]
    split <;> simp [σ]
  change (Fintype.card (cvqcPrivate3_PadBank v n) : ℂ)⁻¹ •
      (∑ k, G * T k * Gᴴ) = _
  calc
    _ = G * ((Fintype.card (cvqcPrivate3_PadBank v n) : ℂ)⁻¹ • ∑ k, T k) * Gᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by
      rw [h, ← sum_discardedBasisInclusions σ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Matrix.sum_mul]
      apply congrArg ((Fintype.card (cvqcPrivate3_PacketBank v n) : ℂ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro a _
      simp only [σ, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLoadedSpectators


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace QSampVerif.CCZInjection

open TrapCode Distillation PauliBinary
open scoped Matrix Classical

private abbrev cvqcPrivate4_W (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- Change only the separately retained reference in a loaded input. -/
def nativeUseLoadedMapReference {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (f : R → S) :
    (g : NativeUseGroup) → g.loadedBasis v split tr R → g.loadedBasis v split tr S
  | .hadamard _, x => (x.1,x.2.1,f x.2.2)
  | .controlled _, x => (x.1,x.2.1,f x.2.2)
  | .direct _, x => (x.1,f x.2)

/-- Change only the separately retained reference in a loaded output. -/
def nativeUseLoadedMapSurvivorReference {R S : Type*} (v : ℕ) (f : R → S) :
    (g : NativeUseGroup) → g.survivingBasis v R → g.survivingBasis v S
  | .hadamard _, x => (x.1,f x.2)
  | .controlled _, x => (x.1,x.2.1,f x.2.2)
  | .direct _, x => (x.1,f x.2)

def nativeUseLoadedInputReference {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    (g : NativeUseGroup) → g.loadedBasis v split tr R → R
  | .hadamard _, x => x.2.2
  | .controlled _, x => x.2.2
  | .direct _, x => x.2

def nativeUseLoadedOutputReference {R : Type*} (v : ℕ) :
    (g : NativeUseGroup) → g.survivingBasis v R → R
  | .hadamard _, x => x.2
  | .controlled _, x => x.2.2
  | .direct _, x => x.2

private noncomputable instance cvqcPrivate4_instFintypeLoadedBasis {R : Type*} [Fintype R] (v : ℕ)
    (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v s t R) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private theorem cvqcPrivate4_bell_mulRef {A B : Type*} (v n : ℕ)
    (ψ : (Fin n → BellRecord v) → B → ℂ) (project : A → B) (f : A → ℂ)
    (raw : Fin n → BellRecord v) (a : A) :
    measureRawPairs v n (fun x r => f r * ψ x (project r)) raw a =
      f a * measureRawPairs v n ψ raw (project a) := by
  unfold measureRawPairs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem cvqcPrivate4_direct_mulRef {A B : Type*} {v : ℕ} (basis : MeasurementBasis)
    (ψ : Report v → B → ℂ) (project : A → B) (f : A → ℂ) (r : Report v) (a : A) :
    basis.amplitude (fun x y => f y * ψ x (project y)) r a =
      f a * basis.amplitude ψ r (project a) := by
  cases basis with
  | z => rfl
  | x =>
    unfold MeasurementBasis.amplitude TrapCode.fourier
    rw [← mul_assoc, mul_comm (f a), mul_assoc, Finset.mul_sum]
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- Applying the actual native loaded operator to a tensor factor leaves
that factor outside the branch amplitude, even for an otherwise arbitrary
ciphertext and a noninjective projection of the retained reference. -/
theorem nativeUseLoadedPrepare_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup)
    (ψ : g.loadedBasis v split tr S → ℂ) (project : R → S) (f : R → ℂ)
    (w : cvqcPrivate4_W v g) (x : g.survivingBasis v R) :
    let A := loadedNativeUseRound (Ref := R) (Out := Unit) v split tr (Equiv.refl _) g default default 0
    let B := loadedNativeUseRound (Ref := S) (Out := Unit) v split tr (Equiv.refl _) g default default 0
    let χ := fun y => f (nativeUseLoadedInputReference v split tr g y) *
      ψ (nativeUseLoadedMapReference v split tr project g y)
    (A.prepare *ᵥ χ) (w,x) = f (nativeUseLoadedOutputReference v g x) *
      (B.prepare *ᵥ ψ) (w,nativeUseLoadedMapSurvivorReference v project g x) := by
  cases g with
  | hadamard h =>
    let A := loadedHadamardPreparation v (nativeHadamardCount h) (nativeHadamardAddress h) R
    let B := loadedHadamardPreparation v (nativeHadamardCount h) (nativeHadamardAddress h) S
    let χ (y : LoadedHadamardBasis v (nativeHadamardCount h) R) := f y.2.2 * ψ (y.1,y.2.1,project y.2.2)
    change (preparePhysicalBellRead v 1 (Equiv.refl _) A *ᵥ χ) (w,x) =
      f x.2 * (preparePhysicalBellRead v 1 (Equiv.refl _) B *ᵥ ψ) (w,(x.1,project x.2))
    rw [preparePhysicalBellRead_apply,preparePhysicalBellRead_apply]
    simp only [A,B,χ,loadedHadamardPreparation_apply]
    let τ (y : Fin 1 → BellRecord v) (z : RegisterBasis v (nativeHadamardCount h) × S) :=
      ψ (((y 0).2,z.1 (nativeHadamardAddress h)),Function.update z.1 (nativeHadamardAddress h) (y 0).1,z.2)
    exact cvqcPrivate4_bell_mulRef v 1 τ (fun z : RegisterBasis v (nativeHadamardCount h) × R => (z.1,project z.2))
      (f ∘ Prod.snd) _ x
  | controlled c =>
    let A := loadedControlledPreparation v (nativeControlledSelect c) split tr R
    let B := loadedControlledPreparation v (nativeControlledSelect c) split tr S
    let χ (y : LoadedControlledBasis v split tr R (n := nativeControlledCount c)) := f y.2.2 * ψ (y.1,y.2.1,project y.2.2)
    change (preparePhysicalBellRead v 8 (Equiv.refl _) A *ᵥ χ) (w,x) =
      f x.2.2 * (preparePhysicalBellRead v 8 (Equiv.refl _) B *ᵥ ψ) (w,(x.1,x.2.1,project x.2.2))
    rw [preparePhysicalBellRead_apply,preparePhysicalBellRead_apply]
    simp only [A,B,χ,loadedControlledPreparation_apply]
    let τ (y : Fin 8 → BellRecord v) (z : LoadedControlledSurvivors v (nativeControlledSelect c) S) :=
      let packet := packetData (fun j => (y j).1) (fun j => (y j).2)
      ψ ((fun j : BellResourceSite (controlledInputSites split tr) => packet j.1,z.1),
        (selectedRegister (nativeControlledSelect c) (Report v)).symm (packet ∘ controlledInputSites split tr,z.2.1),z.2.2)
    exact cvqcPrivate4_bell_mulRef v 8 τ (fun (z : LoadedControlledSurvivors v (nativeControlledSelect c) R) =>
      (z.1,z.2.1,project z.2.2)) (fun z => f z.2.2) _ x
  | direct d =>
    let n := nativeDirectCount d
    let A := lastPacketPreparation v n R
    let B := lastPacketPreparation v n S
    let χ (y : RegisterBasis v (n+1) × R) := f y.2 * ψ (y.1,project y.2)
    change (preparePhysicalDirectRead v (nativeDirectBasis d) (Equiv.refl _) A *ᵥ χ) (w,x) =
      f x.2 * (preparePhysicalDirectRead v (nativeDirectBasis d) (Equiv.refl _) B *ᵥ ψ) (w,(x.1,project x.2))
    rw [preparePhysicalDirectRead_apply,preparePhysicalDirectRead_apply]
    have hLeft (y : Report v) (z : RegisterBasis v n × R) : (A *ᵥ χ) (y,z) =
        f z.2 * ψ (Fin.snoc z.1 y,project z.2) :=
      lastPacketPreparation_apply v n (fun a r => χ (a,r)) y z
    have hRight (y : Report v) (z : RegisterBasis v n × S) : (B *ᵥ ψ) (y,z) =
        ψ (Fin.snoc z.1 y,z.2) :=
      lastPacketPreparation_apply v n (fun a r => ψ (a,r)) y z
    simp only [hLeft,hRight]
    exact cvqcPrivate4_direct_mulRef (nativeDirectBasis d) (fun y (z : RegisterBasis v n × S) => ψ (Fin.snoc z.1 y,z.2))
      (fun z : RegisterBasis v n × R => (z.1,project z.2)) (f ∘ Prod.snd) _ x

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePacketTwirl


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate5_Bank (v n : ℕ) := Fin n → Report v
private abbrev cvqcPrivate5_Keys (v n : ℕ) := Fin n → Report v × Report v

/-- Undo the common physical permutation on each terminal packet. -/
def terminalUnpermute (v n : ℕ) (π : Equiv.Perm (Positions v)) : Equiv.Perm (cvqcPrivate5_Bank v n) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr π (Equiv.refl _))

private theorem cvqcPrivate5_packetBankPadMatrix_clear (v n : ℕ) (k : cvqcPrivate5_Keys v n) :
    packetBankPadMatrix (Equiv.refl _) (fun i => padComponents (Positions v) (k i)) =
      discardedPacketPadMatrix v n k := by
  ext a b
  let δ (x : cvqcPrivate5_Bank v n) : ℂ := if x = b then 1 else 0
  have h := discardedPacketPadMatrix_apply v n k δ a
  rw [← packetBankPadMatrix_mulVec] at h
  simpa only [Matrix.mulVec,dotProduct,δ,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using h.symm

private theorem cvqcPrivate5_packetBankPadMatrix_permutation (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (k : cvqcPrivate5_Keys v n) :
    packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) =
      (discardedPacketPadMatrix v n k).submatrix (Equiv.refl _) (terminalUnpermute v n π) := by
  rw [← cvqcPrivate5_packetBankPadMatrix_clear]
  ext a b
  simp only [packetBankPadMatrix, Matrix.of_apply, Matrix.submatrix_apply, Equiv.refl_apply]
  have h : b = (fun i => rawZIndex π (padComponents (Positions v) (k i)) (a i)) ↔
      terminalUnpermute v n π b =
        (fun i => rawZIndex (Equiv.refl _) (padComponents (Positions v) (k i)) (a i)) := by
    constructor
    · intro h
      funext i j
      have hEntry := congrFun (congrFun h i) (π.symm j)
      change b i (π.symm j) = (a i + (k i).1) (π (π.symm j)) at hEntry
      change b i (π.symm j) = (a i + (k i).1) j
      exact hEntry.trans (congrArg _ (π.apply_symm_apply j))
    · intro h
      funext i j
      have hEntry := congrFun (congrFun h i) (π j)
      change b i (π.symm (π j)) = (a i + (k i).1) (π j) at hEntry
      change b i j = (a i + (k i).1) (π j)
      exact (congrArg (b i) (π.symm_apply_apply j)).symm.trans hEntry
  exact if_congr h rfl rfl

/-- Averaging independent original X/Z packet pads erases the whole bank
even after the same hidden permutation acts on every packet. The private
reference marginal is preserved exactly for every input matrix. -/
theorem packetBankPadMatrix_permuted_average {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (ρ : Matrix (cvqcPrivate5_Bank v n × Ref) (cvqcPrivate5_Bank v n × Ref) ℂ) :
    (Fintype.card (cvqcPrivate5_Keys v n) : ℂ)⁻¹ •
      (∑ k : cvqcPrivate5_Keys v n, let P := packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) ⊗ₖ
          (1 : Matrix Ref Ref ℂ)
        P * ρ * Pᴴ) = liveReference (cvqcPrivate5_Bank v n) (traceExtracted ρ) := by
  let C := terminalUnpermute v n π
  let E := C.prodCongr (Equiv.refl Ref)
  let X := ρ.submatrix E.symm E.symm
  let A (k : cvqcPrivate5_Keys v n) := packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) ⊗ₖ
    (1 : Matrix Ref Ref ℂ)
  let P (k : cvqcPrivate5_Keys v n) := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
  have hρ : ρ = X.submatrix E E := by
    ext x y
    change ρ x y = ρ (E.symm (E x)) (E.symm (E y))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hTerm (k : cvqcPrivate5_Keys v n) : A k * ρ * (A k)ᴴ = P k * X * (P k)ᴴ := by
    have hA : A k = (P k).submatrix (Equiv.refl _) E := by
      ext x y
      simp only [A,P,cvqcPrivate5_packetBankPadMatrix_permutation,Matrix.submatrix_apply,
        Equiv.refl_apply, E,Equiv.prodCongr_apply]
      rfl
    rw [hA,hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    rfl
  change (Fintype.card (cvqcPrivate5_Keys v n) : ℂ)⁻¹ • (∑ k, A k * ρ * (A k)ᴴ) = _
  simp only [hTerm]
  rw [discardedPacketPadMatrix_average]
  have hTrace : traceExtracted X = traceExtracted ρ := by
    ext r s
    change (∑ a : cvqcPrivate5_Bank v n, ρ (C.symm a,r) (C.symm a,s)) = ∑ a : cvqcPrivate5_Bank v n, ρ (a,r) (a,s)
    exact C.symm.sum_comp (fun a => ρ (a,r) (a,s))
  ext x y
  change (if x.1 = y.1 then (Fintype.card (cvqcPrivate5_Bank v n) : ℂ)⁻¹ * traceExtracted X x.2 y.2 else 0) =
    liveReference (cvqcPrivate5_Bank v n) (traceExtracted ρ) x y
  rw [hTrace]
  change (if x.1 = y.1 then (Fintype.card (cvqcPrivate5_Bank v n) : ℂ)⁻¹ * traceExtracted ρ x.2 y.2 else 0) =
    ((Fintype.card (cvqcPrivate5_Bank v n) : ℂ)⁻¹ * (1 : Matrix (cvqcPrivate5_Bank v n) (cvqcPrivate5_Bank v n) ℂ) x.1 y.1) * traceExtracted ρ x.2 y.2
  rw [Matrix.one_apply]
  split <;> simp

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeReadMass


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical Kronecker

private abbrev cvqcPrivate6_W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Orienting the measured word by the secret permutation preserves
both unitary identities of the actual literal placed gadget circuit. -/
theorem nativeUsePlacedClearPrepare_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
    Cᴴ * C = 1 ∧ C * Cᴴ = 1 := by
  exact nativeUseUnitary_submatrix (nativeUsePlacedPrepare v split tr s)
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _))
    (Equiv.refl _) (nativeUsePlacedPrepare_unitary v split tr s (Ref := Ref))

/-- The actual decoder's placed survivor correction, including the
retired lower packet frame and the copied reference, is unitary. -/
theorem nativeUseOutputFrameMatrix_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    F * Fᴴ = 1 := by
  dsimp only [nativeUseOutputFrameMatrix]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, packetBankPadMatrix_mul_conjTranspose, Matrix.one_kronecker_one]

/-- Conditional correction based on the decoded read preserves the mass
of each shifted physical row for arbitrary loaded ciphertext. -/
theorem nativeUsePlacedDecoded_rowMass {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) (y : cvqcPrivate6_W v s)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ) :
    nativePlainMass (measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ)) =
      nativePlainMass (measuredWordSlice y *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ)) := by
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) y
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  let P := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let Q := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  have hSlice : T*Q = Fᴴ * (T*P) := nativeUsePlacedDecodedPrepare_slice v split tr π s b y
  change nativePlainMass (T *ᵥ (Q *ᵥ ψ)) = nativePlainMass (T *ᵥ (P *ᵥ ψ))
  rw [Matrix.mulVec_mulVec, hSlice, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hF : (Fᴴ)ᴴ * Fᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact nativeUseOutputFrameMatrix_unitary v split tr b s
  exact nativePlainMass_isometry Fᴴ hF _

/-- For any causal rule interpreting the saved word as a decoded record,
including strict rejection, one exact placed cut is trace-nonincreasing
for arbitrary recovered flip masks and arbitrary joint incoming state. -/
theorem nativeUsePlacedDecoded_rowsMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (q : cvqcPrivate6_W v s)
    (decode : cvqcPrivate6_W v s → Option UseDecodedRecord)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ) :
    (∑ w : cvqcPrivate6_W v s, (decode w).elim 0
      (fun b => nativePlainMass (measuredWordSlice (w+q) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ)))) ≤
      nativePlainMass ψ := by
  let U := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  have hU : Uᴴ * U = 1 := (nativeUsePlacedClearPrepare_unitary v split tr π s (Ref := Ref)).1
  rw [← nativePlainMass_isometry U hU ψ, ← nativePlainMass_rows U ψ q]
  apply Finset.sum_le_sum
  intro w _
  cases decode w with
  | none =>
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  | some b =>
    exact (nativeUsePlacedDecoded_rowMass v split tr π b s (w+q) ψ).le

private theorem cvqcPrivate6_nativePlainMass_reindex {A B : Type*} [Fintype A] [Fintype B]
    (E : A ≃ B) (ψ : B → ℂ) : nativePlainMass (ψ ∘ E) = nativePlainMass ψ := by
  exact Equiv.sum_comp E (fun x => ‖ψ x‖ ^ 2)

private noncomputable instance cvqcPrivate6_instFintypeNativeUseLayerSpectators {Ref : Type*} [Fintype Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- The scalar bound from the actual placed cut holds unchanged on the
original fourteen-invocation layout, with all other active invocations
and the external workspace coherently retained. -/
theorem nativeUseLayerDecoded_rowsMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin (14*10))
    (q : Fin (nativeUseLayerGroupWidth v k) → ZMod 2)
    (decode : (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) → Option (Fin 14 → UseDecodedRecord))
    (ψ : NativeUseLayerRegister v split tr k Ref → ℂ) :
    (∑ w, (decode w).elim 0
      (fun b => nativePlainMass (measuredWordSlice (w+q) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ)))) ≤
      nativePlainMass ψ := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let C := nativeUseLayerOutputEquiv v split tr Ref k
  let E := nativeUseLayerWordEquiv v k
  let χ := ψ ∘ D.symm
  let dec (w : cvqcPrivate6_W v s) := (decode (E.symm w)).map (fun x => x i)
  let K (w : cvqcPrivate6_W v s) := (dec w).elim 0 (fun b => nativePlainMass
    (measuredWordSlice (w+E q) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ χ)))
  have hEntry (w : Fin (nativeUseLayerGroupWidth v k) → ZMod 2) :
      (decode w).elim 0
      (fun b => nativePlainMass (measuredWordSlice (w+q) *ᵥ
        (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ))) = K (E w) := by
    unfold K dec
    rw [Equiv.symm_apply_apply]
    cases decode w with
    | none => rfl
    | some b =>
      have he : measuredWordSlice (w+q) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ) =
          (measuredWordSlice (E w + E q) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s (b i) *ᵥ χ)) ∘ C := by
        funext x
        have hh := nativeUseLayerDecodedPrepare_slice_apply v split tr π k b ψ (w+q) x
        dsimp only at hh
        rw [nativeUseLayerWordEquiv_shift] at hh
        exact hh
      change nativePlainMass (measuredWordSlice (w+q) *ᵥ
        (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ)) = _
      rw [he, cvqcPrivate6_nativePlainMass_reindex]
      rfl
  simp only [hEntry]
  exact (Equiv.sum_comp E K).trans_le
    ((nativeUsePlacedDecoded_rowsMass_le v split tr π s (E q) dec χ).trans_eq (cvqcPrivate6_nativePlainMass_reindex D.symm ψ))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeControllerTape


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation

private def cvqcPrivate7_gatherHadamard (f : ∀ s : Fin 10, NativeUseReadLabel (nativeUseLayerGroup s)) :
    Fin 4 → BellLabel :=
  ![f 0,f 2,f 4,f 9]

private def cvqcPrivate7_gatherControlled (f : ∀ s : Fin 10, NativeUseReadLabel (nativeUseLayerGroup s)) :
    Fin 3 → Fin 8 → BellLabel :=
  ![f 3,f 6,f 8]

/-- The grouped chronological label tape is exactly the original decoded
verifier record, with the ten labels in their measured order. -/
noncomputable def nativeUseLabelTapeEquiv :
    UseDecodedRecord ≃ (∀ s : Fin 10, NativeUseReadLabel (nativeUseLayerGroup s)) where
  toFun b := fun s => nativeUseLabel b (nativeUseLayerGroup s)
  invFun f := (cvqcPrivate7_gatherHadamard f,cvqcPrivate7_gatherControlled f,(f 1,f 5,f 7))
  left_inv b := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j
      fin_cases j <;> rfl
    · funext j
      fin_cases j <;> rfl
  right_inv f := by
    funext j
    fin_cases j <;> rfl

/-- Record exactly the label obtained at the current physical cut. -/
noncomputable def nativeUseRecordUpdate (b : UseDecodedRecord) (s : Fin 10)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) : UseDecodedRecord :=
  nativeUseLabelTapeEquiv.symm (Function.update (nativeUseLabelTapeEquiv b) s label)

theorem nativeUseLabel_update_same (b : UseDecodedRecord) (s : Fin 10)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) :
    nativeUseLabel (nativeUseRecordUpdate b s label) (nativeUseLayerGroup s) = label := by
  have h := congrFun (nativeUseLabelTapeEquiv.apply_symm_apply
    (Function.update (nativeUseLabelTapeEquiv b) s label)) s
  exact h.trans (Function.update_self _ _ _)

theorem nativeUseLabel_update_other (b : UseDecodedRecord) (s t : Fin 10) (h : t ≠ s)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) :
    nativeUseLabel (nativeUseRecordUpdate b s label) (nativeUseLayerGroup t) =
      nativeUseLabel b (nativeUseLayerGroup t) := by
  have h' := congrFun (nativeUseLabelTapeEquiv.apply_symm_apply
    (Function.update (nativeUseLabelTapeEquiv b) s label)) t
  exact h'.trans (Function.update_of_ne h _ _)

/-- A prefix filled with arbitrary guesses at unread positions agrees
with the complete accepted decoded refinement after recording the
actual current label. -/
theorem nativeUsePrefixAgreement_update (prior full : UseDecodedRecord) (s : Fin 10)
    (h : nativeUsePrefixAgreement s prior full) :
    nativeUsePrefixAgreement (s.val+1)
      (nativeUseRecordUpdate prior s (nativeUseLabel full (nativeUseLayerGroup s))) full := by
  intro j hj
  by_cases e : j = s
  · subst j
    exact nativeUseLabel_update_same prior s _
  · rw [nativeUseLabel_update_other prior s j e]
    apply h j
    have ne : j.val ≠ s.val := fun q => e (Fin.ext q)
    omega

/-- Updating one cut gives a bijection of refinement conditions: exactly
the previous compatible records with this new label survive. -/
theorem nativeUsePrefixAgreement_update_iff (prior full : UseDecodedRecord) (s : Fin 10)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) :
    nativeUsePrefixAgreement (s.val+1) (nativeUseRecordUpdate prior s label) full ↔
      nativeUsePrefixAgreement s prior full ∧ label = nativeUseLabel full (nativeUseLayerGroup s) := by
  constructor
  · intro h
    refine ⟨?_, (nativeUseLabel_update_same prior s label).symm.trans (h s (Nat.lt_succ_self _))⟩
    intro j hj
    have hNe : j ≠ s := fun he => by subst j; exact (Nat.lt_irrefl _) hj
    exact (nativeUseLabel_update_other prior s j hNe label).symm.trans (h j (by omega))
  · rintro ⟨h,rfl⟩
    exact nativeUsePrefixAgreement_update prior full s h

/-- At the terminal cut no unread slots remain, so an agreeing prefix
record is the full original verifier refinement. -/
theorem nativeUsePrefixAgreement_terminal {a b : UseDecodedRecord}
    (h : nativeUsePrefixAgreement 10 a b) : a = b := by
  apply nativeUseLabelTapeEquiv.injective
  funext j
  exact h j j.isLt

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedReference


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate8_W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Change only the last independent reference coordinate of a placed
physical invocation. -/
def nativeUseMapRef {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (p : R → S)
    (x : NativeUseRegister v split tr s R) : NativeUseRegister v split tr s S :=
  (x.1,x.2.1,x.2.2.1,p x.2.2.2)

private def cvqcPrivate8_cutMapRef {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (p : R → S)
    (x : NativeUseCutSpectators v split tr s R) : NativeUseCutSpectators v split tr s S :=
  (x.1,x.2.1,p x.2.2)

private noncomputable def cvqcPrivate8_loadEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :=
  (nativeUseCutPrelude v split tr s Ref).symm.trans (nativeUseCutLoadEquiv v split tr s Ref)

private theorem cvqcPrivate8_load_symm_ref {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (p : R → S)
    (x : (nativeUseLayerGroup s).loadedBasis v split tr (NativeUseCutSpectators v split tr s R)) :
    (nativeUseMapRef v split tr s.castSucc p ((cvqcPrivate8_loadEquiv v split tr s R).symm x),
      ((cvqcPrivate8_loadEquiv v split tr s R).symm x).2.2.2) =
      ((cvqcPrivate8_loadEquiv v split tr s S).symm
        (nativeUseLoadedMapReference v split tr (cvqcPrivate8_cutMapRef v split tr s p) (nativeUseLayerGroup s) x),
        (nativeUseLoadedInputReference v split tr (nativeUseLayerGroup s) x).2.2) := by
  fin_cases s <;> rfl

private theorem cvqcPrivate8_survived_symm_ref {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (p : R → S)
    (x : NativeUseRegister v split tr s.succ R) :
    (nativeUseLoadedMapSurvivorReference v (cvqcPrivate8_cutMapRef v split tr s p) (nativeUseLayerGroup s)
      ((nativeUseCutSurvivorEquiv v split tr s R).symm x),
      (nativeUseLoadedOutputReference v (nativeUseLayerGroup s)
        ((nativeUseCutSurvivorEquiv v split tr s R).symm x)).2.2) =
      ((nativeUseCutSurvivorEquiv v split tr s S).symm (nativeUseMapRef v split tr s.succ p x),x.2.2.2) := by
  fin_cases s <;> rfl

/-- The actual original loaded ciphertext read, including all preliminary
physical CNOT gates, operates trivially on its independent reference. -/
theorem nativeUsePlacedPrepare_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (p : R → S) (f : R → ℂ) (φ : NativeUseRegister v split tr s.castSucc S → ℂ)
    (w : cvqcPrivate8_W v s) (x : NativeUseRegister v split tr s.succ R) :
    (nativeUsePlacedPrepare v split tr s *ᵥ
      (fun z : NativeUseRegister v split tr s.castSucc R => f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z))) (w,x) =
      f x.2.2.2 * (nativeUsePlacedPrepare v split tr s *ᵥ φ) (w,nativeUseMapRef v split tr s.succ p x) := by
  let g := nativeUseLayerGroup s
  let R' := NativeUseCutSpectators v split tr s R
  let S' := NativeUseCutSpectators v split tr s S
  let A := loadedNativeUseRound (Ref := R') (Out := Unit) v split tr (Equiv.refl _) g default default 0
  let B := loadedNativeUseRound (Ref := S') (Out := Unit) v split tr (Equiv.refl _) g default default 0
  let P := cvqcPrivate8_loadEquiv v split tr s R
  let Q := cvqcPrivate8_loadEquiv v split tr s S
  let U := nativeUseCutSurvivorEquiv v split tr s R
  let V := nativeUseCutSurvivorEquiv v split tr s S
  let p' := cvqcPrivate8_cutMapRef v split tr s p
  let f' (z : R') := f z.2.2
  let χ (z : NativeUseRegister v split tr s.castSucc R) := f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z)
  let rowR := (Equiv.refl (cvqcPrivate8_W v s)).prodCongr U.symm
  let rowS := (Equiv.refl (cvqcPrivate8_W v s)).prodCongr V.symm
  have hR := congrFun (Matrix.submatrix_mulVec_equiv A.prepare χ rowR P) (w,x)
  have hS := congrFun (Matrix.submatrix_mulVec_equiv B.prepare φ rowS Q) (w,nativeUseMapRef v split tr s.succ p x)
  have hInput : χ ∘ P.symm = fun z =>
      f' (nativeUseLoadedInputReference v split tr g z) *
        (φ ∘ Q.symm) (nativeUseLoadedMapReference v split tr p' g z) := by
    funext z
    have h := cvqcPrivate8_load_symm_ref v split tr s p z
    change f ((P.symm z).2.2.2) * φ (nativeUseMapRef v split tr s.castSucc p (P.symm z)) = _
    exact congrArg (fun y => f y.2 * φ y.1) h
  change (nativeUsePlacedPrepare v split tr s *ᵥ χ) (w,x) = _
  rw [show (nativeUsePlacedPrepare v split tr s *ᵥ χ) (w,x) = (A.prepare *ᵥ (χ ∘ P.symm)) (w,U.symm x) from hR]
  rw [show (nativeUsePlacedPrepare v split tr s *ᵥ φ) (w,nativeUseMapRef v split tr s.succ p x) =
    (B.prepare *ᵥ (φ ∘ Q.symm)) (w,V.symm (nativeUseMapRef v split tr s.succ p x)) from hS,hInput]
  have hh := nativeUseLoadedPrepare_mulRef v split tr g (φ ∘ Q.symm) p' f' w (U.symm x)
  dsimp only at hh
  exact hh.trans (congrArg (fun y => f y.2 * (B.prepare *ᵥ (φ ∘ Q.symm)) (w,y.1))
    (cvqcPrivate8_survived_symm_ref v split tr s p x))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeDecodedReference


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate9_W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private theorem cvqcPrivate9_frame_row {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype R] [DecidableEq R]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (D : Matrix C C ℂ) (φ : A × (B × (C × R)) → ℂ)
    (a : A) (b : B) (c : C) (r : R) :
    ((M ⊗ₖ (N ⊗ₖ (D ⊗ₖ (1 : Matrix R R ℂ)))) *ᵥ φ) (a,b,c,r) =
      ∑ x, ∑ y, ∑ z, M a x * (N b y * D c z) * φ (x,y,z,r) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem cvqcPrivate9_frame_mulRef {A B C R S : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (D : Matrix C C ℂ) (p : R → S) (f : R → ℂ)
    (φ : A × (B × (C × S)) → ℂ) (a : A) (b : B) (c : C) (r : R) :
    ((M ⊗ₖ (N ⊗ₖ (D ⊗ₖ (1 : Matrix R R ℂ)))) *ᵥ
      (fun z : A × (B × (C × R)) => f z.2.2.2 * φ (z.1,z.2.1,z.2.2.1,p z.2.2.2))) (a,b,c,r) =
      f r * ((M ⊗ₖ (N ⊗ₖ (D ⊗ₖ (1 : Matrix S S ℂ)))) *ᵥ φ) (a,b,c,p r) := by
  rw [cvqcPrivate9_frame_row,cvqcPrivate9_frame_row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_left_comm]

/-- The actual cleared decoded frame leaves any independent reference
untouched, even with arbitrary encoded or malformed live ciphertext. -/
theorem nativeUseOutputFrameAdj_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (p : R → S) (f : R → ℂ)
    (φ : NativeUseRegister v split tr s.succ S → ℂ) (x : NativeUseRegister v split tr s.succ R) :
    ((nativeUseOutputFrameMatrix v split tr b s)ᴴ *ᵥ
      (fun z : NativeUseRegister v split tr s.succ R => f z.2.2.2 * φ (nativeUseMapRef v split tr s.succ p z))) x =
    f x.2.2.2 * ((nativeUseOutputFrameMatrix v split tr b s)ᴴ *ᵥ φ) (nativeUseMapRef v split tr s.succ p x) := by
  rcases x with ⟨a,t,c,r⟩
  simp only [nativeUseOutputFrameMatrix,nativeUseMapRef,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  exact cvqcPrivate9_frame_mulRef _ _ _ p f φ a t c r

private theorem cvqcPrivate9_placedDecoded_apply_frame {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (w : cvqcPrivate9_W v s) (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ) :
    measuredWordSlice w *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ) =
      (nativeUseOutputFrameMatrix v split tr b s)ᴴ *ᵥ
        (measuredWordSlice w *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ)) := by
  rw [Matrix.mulVec_mulVec,nativeUsePlacedDecodedPrepare_slice,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

/-- Any decoded native read and its inverse frame act only on their own
physical invocation. Arbitrary spectator amplitudes can carry other
invocations or an exceptional earlier bad coordinate. -/
theorem nativeUsePlacedDecodedRead_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (p : R → S) (f : R → ℂ) (φ : NativeUseRegister v split tr s.castSucc S → ℂ)
    (w : cvqcPrivate9_W v s) (x : NativeUseRegister v split tr s.succ R) :
    let χ (z : NativeUseRegister v split tr s.castSucc R) := f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z)
    (measuredWordSlice w *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ χ)) x =
      f x.2.2.2 * (measuredWordSlice w *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ φ))
        (nativeUseMapRef v split tr s.succ p x) := by
  dsimp only
  let χ (z : NativeUseRegister v split tr s.castSucc R) := f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z)
  let L := measuredWordSlice w *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ φ)
  have hRow : measuredWordSlice w *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ χ) =
      fun z : NativeUseRegister v split tr s.succ R => f z.2.2.2 * L (nativeUseMapRef v split tr s.succ p z) := by
    funext z
    unfold L
    rw [nativeMeasuredWordSlice_mulVec,nativeMeasuredWordSlice_mulVec,
      nativeUsePlacedClearPrepare_apply,nativeUsePlacedClearPrepare_apply]
    exact nativeUsePlacedPrepare_mulRef v split tr s p f φ
      (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s) w) z
  rw [cvqcPrivate9_placedDecoded_apply_frame,cvqcPrivate9_placedDecoded_apply_frame,hRow]
  exact nativeUseOutputFrameAdj_mulRef v split tr b s p f L x

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerProductStep


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate10_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev cvqcPrivate10_P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

private noncomputable instance cvqcPrivate10_instFintypeNativeUseLayerSpectators {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- Arbitrary per-invocation live amplitudes at a chronological cut,
including unrestricted components on a flagged bad invocation. -/
abbrev NativeUseLayerLocalAmplitudes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :=
  ∀ i : Fin 14, NativeUseRegister v split tr (nativeUseLayerStage k i) Unit → ℂ

/-- Product of the local invocation amplitudes with the retained reference.
Coherent sums of these products give arbitrary entangled logical inputs. -/
noncomputable def nativeUseLayerProductState {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ)
    (x : NativeUseLayerRegister v split tr k Ref) : ℂ :=
  (∏ i, z i (x.1 i)) * aux x.2

private theorem cvqcPrivate10_prod_at (i : Fin 14) (g : Fin 14 → ℂ) :
    (∏ j, g j) = g i * ∏ j : {j : Fin 14 // j ≠ i}, g j.1 := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  exact congrArg (g i * ·) (Finset.prod_subtype ({i}ᶜ) (fun j => by simp) g)

private noncomputable def cvqcPrivate10_currentInput {v : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tr : Fin 4 ≃ Bool × Fin 2} {k : Fin (14*10)} (z : NativeUseLayerLocalAmplitudes v split tr k) :
    cvqcPrivate10_P v split tr (nativeUseLayerAddress k).2.castSucc → ℂ :=
  z (nativeUseLayerAddress k).1 ∘ cast
    (congrArg (cvqcPrivate10_P v split tr) (nativeUseLayerStage_before k).symm)

/-- At one physical cut the selected invocation follows its actual
decoded row. Each other invocation is only reindexed in the same state. -/
noncomputable def nativeUseLayerProductAdvance (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (w : cvqcPrivate10_W v k) :
    NativeUseLayerLocalAmplitudes v split tr (k.val+1) :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let F := measuredWordSlice (nativeUseLayerWordEquiv v k w) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ cvqcPrivate10_currentInput z)
  fun j x =>
    if hj : j = i then
      F (cast (congrArg (cvqcPrivate10_P v split tr) ((congrArg (nativeUseLayerStage (k.val+1)) hj).trans
        (nativeUseLayerStage_after k))) x)
    else z j (cast (congrArg (cvqcPrivate10_P v split tr) (nativeUseLayerStage_other k j hj)) x)

private theorem cvqcPrivate10_productInput_focus {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let f (r : NativeUseLayerSpectators v split tr k Ref) := (∏ j : {j : Fin 14 // j ≠ i}, z j.1 (r.1 j)) * aux r.2
    nativeUseLayerProductState v split tr k z aux ∘ D.symm =
      fun y => f y.2.2.2 * cvqcPrivate10_currentInput z (nativeUseMapRef v split tr s.castSucc (fun _ => ()) y) := by
  dsimp only
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let i := (nativeUseLayerAddress k).1
  funext y
  obtain ⟨x,rfl⟩ := D.surjective y
  change nativeUseLayerProductState v split tr k z aux (D.symm (D x)) = _
  rw [Equiv.symm_apply_apply]
  have h := nativeUseLayerInputEquiv_focus_apply v split tr k x
  dsimp only at h
  rw [h]
  let rt := cast (congrArg (cvqcPrivate10_P v split tr) (nativeUseLayerStage_before k)) (x.1 i)
  have hUndo : cast (congrArg (cvqcPrivate10_P v split tr) (nativeUseLayerStage_before k).symm) rt = x.1 i :=
    (Equiv.cast (congrArg (cvqcPrivate10_P v split tr) (nativeUseLayerStage_before k))).symm_apply_apply _
  have hCurrent : cvqcPrivate10_currentInput z (rt.1,rt.2.1,rt.2.2.1,()) = z i (x.1 i) := by
    have hEta : (rt.1,rt.2.1,rt.2.2.1,()) = rt := by
      rcases rt with ⟨a,b,c,⟨⟩⟩
      rfl
    exact (congrArg (cvqcPrivate10_currentInput z) hEta).trans (congrArg (z i) hUndo)
  change (∏ j, z j (x.1 j)) * aux x.2 =
    ((∏ j : {j : Fin 14 // j ≠ i}, z j.1 (x.1 j.1)) * aux x.2) *
      cvqcPrivate10_currentInput z (rt.1,rt.2.1,rt.2.2.1,())
  rw [hCurrent,cvqcPrivate10_prod_at i]
  exact (mul_assoc _ _ _).trans (mul_comm _ _)

set_option maxHeartbeats 1600000 in
/-- One actual decoded native row is the exact tensor product of its
selected invocation's arbitrary row and unchanged spectator amplitudes. -/
theorem nativeUseLayerDecodedRead_product {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ) (w : cvqcPrivate10_W v k) :
    measuredWordSlice w *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ
      nativeUseLayerProductState v split tr k z aux) =
      nativeUseLayerProductState v split tr (k.val+1) (nativeUseLayerProductAdvance v split tr π b k z w) aux := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerOutputEquiv v split tr Ref k
  let G := NativeUseLayerSpectators v split tr k Ref
  let f (r : G) := (∏ j : {j : Fin 14 // j ≠ i}, z j.1 (r.1 j)) * aux r.2
  let F := measuredWordSlice (nativeUseLayerWordEquiv v k w) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ cvqcPrivate10_currentInput z)
  let next := nativeUseLayerProductAdvance v split tr π b k z w
  funext x
  rw [nativeUseLayerDecodedPrepare_slice_apply,cvqcPrivate10_productInput_focus]
  have h := nativeUsePlacedDecodedRead_mulRef v split tr π (b i) s (fun _ : G => ()) f (cvqcPrivate10_currentInput z)
    (nativeUseLayerWordEquiv v k w) (E x)
  dsimp only at h
  refine h.trans ?_
  have hOut := nativeUseLayerOutputEquiv_focus_apply v split tr k x
  dsimp only at hOut
  change f (E x).2.2.2 * F (nativeUseMapRef v split tr s.succ (fun _ : G => ()) (E x)) =
    (∏ j, next j (x.1 j)) * aux x.2
  rw [hOut,cvqcPrivate10_prod_at i]
  let back (j : {j : Fin 14 // j ≠ i}) :=
    cast (congrArg (cvqcPrivate10_P v split tr) (nativeUseLayerStage_other k j.1 j.2)) (x.1 j.1)
  let here := cast (congrArg (cvqcPrivate10_P v split tr) (nativeUseLayerStage_after k)) (x.1 i)
  have hNow : next i (x.1 i) = F here := by
    unfold next nativeUseLayerProductAdvance
    rw [dif_pos (show i = (nativeUseLayerAddress k).1 from rfl)]
  have hOther (j : {j : Fin 14 // j ≠ i}) : next j.1 (x.1 j.1) = z j.1 (back j) := by
    unfold next nativeUseLayerProductAdvance
    rw [dif_neg j.2]
  have hHere : nativeUseMapRef v split tr s.succ (fun _ : G => ())
      (here.1,here.2.1,here.2.2.1,(back,x.2)) = here := by
    rcases here with ⟨u,w,q,⟨⟩⟩
    rfl
  change ((∏ j : {j : Fin 14 // j ≠ i}, z j.1 (back j)) * aux x.2) *
      F (nativeUseMapRef v split tr s.succ (fun _ : G => ()) (here.1,here.2.1,here.2.2.1,back,x.2)) =
    (next i (x.1 i) * ∏ j : {j : Fin 14 // j ≠ i}, next j.1 (x.1 j.1)) * aux x.2
  rw [hHere,hNow]
  simp only [hOther]
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerProductReplay


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate11_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- Propagate the local physical amplitudes through the exact native
sequence of original shifted words. On a flagged coordinate the local
trajectory may remain arbitrary throughout. -/
noncomputable def nativeUseLayerProductSuffix (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :
    (k h : ℕ) → k+h ≤ 14*10 → FutureUseMasks (nativeUseLayerGroupWidth v) k h →
      FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h →
      NativeUseLayerLocalAmplitudes v split tr k → NativeUseLayerLocalAmplitudes v split tr (physicalReadPathEnd k h)
  | _, 0, _, _, _, z => z
  | k, h+1, hk, q, y, z =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : cvqcPrivate11_W v k := (y.1 : cvqcPrivate11_W v k) + q.1.1
    nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2
      (nativeUseLayerProductAdvance v split tr π b j z w)

/-- The complete actual preloaded physical branch preserves the exact
tensor of local trajectories for every history, including trajectories
with an arbitrary exceptional invocation. -/
theorem nativeUseLayerPlain_product {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y (nativeUseLayerProductState v split tr k z aux) =
      nativeUseLayerProductState v split tr (physicalReadPathEnd k h)
        (nativeUseLayerProductSuffix v split tr π raw b k h hK q y z) aux := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : cvqcPrivate11_W v k := (y.1 : cvqcPrivate11_W v k) + q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π j b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos j.isLt
    change loadedSuffixPlain m V U R A (k+1) h q.2 y.2
      (measuredWordSlice w *ᵥ (U k *ᵥ nativeUseLayerProductState v split tr k z aux)) =
      nativeUseLayerProductState v split tr (physicalReadPathEnd (k+1) h)
        (nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next) aux
    rw [hU]
    exact (congrArg (loadedSuffixPlain m V U R A (k+1) h q.2 y.2)
      (nativeUseLayerDecodedRead_product v split tr π b j z aux w)).trans
      (ih (k+1) (by omega) q.2 y.2 next)

/-- The compatible physical suffix is complex-linear on its actual
loaded input amplitude, retaining arbitrary finite entanglement. -/
noncomputable def nativeUseLayerPlainLinear {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h) :
    (NativeUseLayerRegister v split tr k Ref → ℂ) →ₗ[ℂ] (NativeUseLayerRegister v split tr (physicalReadPathEnd k h) Ref → ℂ) := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  refine { toFun := loadedSuffixPlain m V U R A k h q y, map_add' := ?_, map_smul' := ?_ }
  · intro x y'
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      simp only [loadedSuffixPlain,Matrix.mulVec_add]
      exact ih (k+1) q.2 y.2 _ _
  · intro c x
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      simp only [loadedSuffixPlain,Matrix.mulVec_smul]
      exact ih (k+1) q.2 y.2 _

/-- An arbitrary coherent logical input is the sum of native product
trajectories of its exact physical basis columns. -/
theorem nativeUseLayerPlain_product_sum {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {I : Type*} [Fintype I]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : I → NativeUseLayerLocalAmplitudes v split tr k) (aux : I → Ref → ℂ) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y
      (∑ i, nativeUseLayerProductState v split tr k (z i) (aux i)) =
      ∑ i, nativeUseLayerProductState v split tr (physicalReadPathEnd k h)
        (nativeUseLayerProductSuffix v split tr π raw b k h hK q y (z i)) (aux i) := by
  let L := nativeUseLayerPlainLinear (Ref := Ref) v split tr π raw b k h q y
  change L (∑ i, nativeUseLayerProductState v split tr k (z i) (aux i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact nativeUseLayerPlain_product v split tr π raw b k h hK q y (z i) (aux i)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerTrapRejection


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical
universe u

private abbrev cvqcPrivate12_Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev cvqcPrivate12_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private theorem cvqcPrivate12_avoidsTrap_cast (v : ℕ) (π : Equiv.Perm (Positions v)) {g g' : NativeUseGroup}
    (e : g = g') (q : cvqcPrivate12_Word v g × cvqcPrivate12_Word v g) :
    nativeUseGroupAvoidsTrap v π g'
      (((Equiv.cast (congrArg (cvqcPrivate12_Word v) e)).prodCongr (Equiv.cast (congrArg (cvqcPrivate12_Word v) e))) q) ↔
      nativeUseGroupAvoidsTrap v π g q := by
  cases e
  rfl

/-- The addressed entangled physical slice vanishes when the recovered
outer history hits any checked trap in that original cut. -/
theorem nativeUseLayerEntangledStep_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (q : cvqcPrivate12_W v k × cvqcPrivate12_W v k) (w : cvqcPrivate12_W v k) (φ : NativeUseLayerLogical k → Ref → ℂ)
    (hW : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
      (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ
      nativeUseClearLayerEncode v split tr b k φ) = 0 := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let x := E w
  let z := (E.prodCongr E) q
  let f := nativeUseClearLayerInputFocus v split tr b k φ
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let C := nativeUseLayerOutputEquiv v split tr Ref k
  have hLocal := nativeUseClearStep_trap_zero v split tr π (b i) s f z x
    ((nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hW)
    (mt (cvqcPrivate12_avoidsTrap_cast v π (nativeUseLayerGroup_eq_local k) q).1 hTrap)
  funext out
  rw [nativeUseLayerDecodedPrepare_slice_apply, nativeUseClearLayerEncode_inputEquiv v split tr b k φ,
    nativeUseLayerWordEquiv_shift]
  have hIn : ((nativeUseClearBoundary v split tr (b i) s.castSucc f) ∘ D) ∘ D.symm =
      nativeUseClearBoundary v split tr (b i) s.castSucc f := by
    funext a
    simp [Function.comp_def, D]
  change (measuredWordSlice (x+z.1) *ᵥ
      (nativeUsePlacedDecodedPrepare v split tr π s (b i) *ᵥ
        (((nativeUseClearBoundary v split tr (b i) s.castSucc f) ∘ D) ∘ D.symm))) (C out) = 0
  rw [hIn, hLocal]
  rfl

/-- A tape is caught if it hits a checked trap before encountering any cut
whose input can have a high-weight predecessor. This records which
histories can be proved zero on the canonical entangled input. -/
def nativeUseLayerCaughtAfterGood (v : ℕ) (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => False
  | k, h+1, q =>
    (k < 14*10 ∧ ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q.1) ∨
    (nativeUseLayerGoodCut v k q.1 ∧ nativeUseLayerCaughtAfterGood v π (k+1) h q.2)

private theorem cvqcPrivate12_loadedSuffixPlain_scaled (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (U : ∀ k, Matrix ((Fin (m k) → ZMod 2) × V (k+1)) (V k) ℂ)
    (raw : ∀ k, Fin (m k) → ZMod 2)
    (accept : ∀ k, (Fin (m k) → ZMod 2) → Finset (Fin (m k) → ZMod 2))
    (k h : ℕ) (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h)
    (a : ℂ) (ψ : V k → ℂ) :
    loadedSuffixPlain m V U raw accept k h q y (a • ψ) =
      a • loadedSuffixPlain m V U raw accept k h q y ψ := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change loadedSuffixPlain m V U raw accept (k+1) h q.2 y.2
      (measuredWordSlice ((y.1 : Fin (m k) → ZMod 2) + q.1.1) *ᵥ (U k *ᵥ (a • ψ))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ih]
    rfl

set_option maxHeartbeats 700000 in
/-- Starting from the actual canonical layer, every compatible under-pad
trajectory is zero as soon as a trap is hit prior to or at the first
potentially high-weight cut. Any later adversarial residual also gives zero. -/
theorem nativeUseLayerPlain_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (φ : NativeUseLayerLogical k → Ref → ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (hCaught : nativeUseLayerCaughtAfterGood v π k h q)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v)
      (nativeUseLayerOriginalRawAt v split tr π raw b) (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y (nativeUseClearLayerEncode v split tr b k φ) = 0 := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero => exact False.elim hCaught
  | succ h ih =>
    change (k < 14*10 ∧ ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q.1) ∨
      (nativeUseLayerGoodCut v k q.1 ∧ nativeUseLayerCaughtAfterGood v π (k+1) h q.2) at hCaught
    have hk : k < 14*10 := hCaught.elim And.left (fun h => h.1.1)
    let i : Fin (14*10) := ⟨k,hk⟩
    let row := (y.1 : cvqcPrivate12_W v k)
    have hRow : row ∈ A k (R k) := y.1.2
    have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π i b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos hk
    change loadedSuffixPlain m V U R A (k+1) h q.2 y.2
      (measuredWordSlice (row+q.1.1) *ᵥ (U k *ᵥ nativeUseClearLayerEncode v split tr b k φ)) = 0
    rw [hU]
    rcases hCaught with ⟨_,hTrap⟩ | ⟨⟨_,hLow⟩,hTail⟩
    · have hHit := nativeUseLayerEntangledStep_trap_zero v split tr π raw b i q.1 row φ hRow hTrap
      rw [hHit, ← zero_smul ℂ (0 : V (k+1) → ℂ), cvqcPrivate12_loadedSuffixPlain_scaled, zero_smul]
    · have hStep := nativeUseLayerEntangledStep v split tr π raw b i q.1 row φ hRow hLow
      rw [hStep, cvqcPrivate12_loadedSuffixPlain_scaled, ih (k+1) _ q.2 hTail y.2, smul_zero]

end QSampVerif.CCZInjection

end


