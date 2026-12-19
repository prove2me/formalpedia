-- Prove2me | Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8
-- name    : CVQC_CCZ_38d88635b8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:36:15.174134+00:00
-- url     : https://prove2.me/theorems/57b7ef7a-679b-5f70-ba3c-c10d25371998
-- title:
--   CCZ Native Layer All Refinement Mass
-- statement:
--   - **CCZ Native Layer All Refinement Mass.** The mass of a fixed decoded refinement, in the resource-on-demand basis. The underlying raw rows are counted once and only when their strict unshifted decode gives exactly this refinement.
--   - **CCZ Native Layer Future Layout.** The actual unopened resource tensor at each of the fourteen physical invocations. Removing these coordinates leaves the whole live state.
--   - **Triorthogonal Syndrome Literal Fault.** The actual clear independent |0⟩ and |+⟩ syndrome preparations.
--   - **CCZ Native Bare Adaptive.** The native reduced register at a natural chronological index. The suffix definitions use stages at most ten.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLayerAllRefinementMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerAllRefinementMass.lean), [Lem_QSampVerif_CCZNativeLayerFutureLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerFutureLayout.lean), [Lem_QSampVerif_TriorthogonalSyndromeLiteralFault](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndromeLiteralFault.lean), [Lem_QSampVerif_CCZNativeBareAdaptive](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBareAdaptive.lean), [Lem_QSampVerif_CCZNativeLayerBareEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerBareEncoding.lean), [Lem_QSampVerif_CCZNativeLayerBareSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerBareSuffix.lean), [Lem_QSampVerif_CCZNativeLayerFutureReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerFutureReplay.lean), [Lem_QSampVerif_TriorthogonalSyndromeCoordinateChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndromeCoordinateChart.lean), [Lem_QSampVerif_CCZNativeAllRefinementMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeAllRefinementMass.lean), [Lem_QSampVerif_CCZNativeLayerSuffixFuture](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerSuffixFuture.lean), [Lem_QSampVerif_CCZNativeLayerTerminalMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerTerminalMass.lean), [Lem_QSampVerif_TriorthogonalSyndromeLiteralOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndromeLiteralOperator.lean), [Lem_QSampVerif_CCZNativeBareBranchMatrix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBareBranchMatrix.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerAllRefinementMass.lean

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

import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerAllRefinementMass


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate1_Word (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The mass of a fixed decoded refinement, in the resource-on-demand
basis. The underlying raw rows are counted once and only when their
strict unshifted decode gives exactly this refinement. -/
noncomputable def nativeUseLayerBareFixedMass {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate1_Word v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ) :
    (k h : ℕ) → k+h ≤ 14*10 → (NativeUseLayerBareRegister v k Ref → ℂ) → ℝ
  | k, 0, _, ψ => effect k ψ
  | k, h+1, hK, ψ =>
    let s : Fin (14*10) := ⟨k,by omega⟩
    let P := nativeUseLayerBarePrepare v split tr π b s
    let F := nativeUseLayerBareCorrection v split tr b s
    ∑ w : cvqcPrivate1_Word v k, if nativeUseLayerBareDecode v π s w = some (nativeUseLayerLabel b s)
      then nativeUseLayerBareFixedMass v split tr π b mask effect (k+1) h (by omega)
        (F *ᵥ (measuredWordSlice (w+mask k) *ᵥ (P *ᵥ ψ)))
      else 0

private theorem cvqcPrivate1_planMass_succ {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (prior : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate1_Word v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+(h+1) ≤ 14*10) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    let s : Fin (14*10) := ⟨k,by omega⟩
    let P := nativeUseLayerBarePrepare v split tr π prior s
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask k (h+1)
      (nativeUseLayerBarePlan v split tr π k (h+1) hK prior) ψ =
    ∑ w : cvqcPrivate1_Word v k,
      match nativeUseLayerBareDecode v π s w with
      | none => 0
      | some label =>
        let updated := nativeUseLayerRecordUpdate prior s label
        let F := nativeUseLayerBareCorrection v split tr updated s
        nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask (k+1) h
          (nativeUseLayerBarePlan v split tr π (k+1) h (by omega) updated)
          (F *ᵥ (measuredWordSlice (w+mask k) *ᵥ (P *ᵥ ψ))) := by
  dsimp only
  rw [nativeUseLayerBarePlan,nativePlainPlanMass]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  let s : Fin (14*10) := ⟨k,by omega⟩
  cases nativeUseLayerBareDecode v π s w <;> rfl

/-- Summing distinct decoded refinements and their compatible raw words
is exactly the one deterministic native controller. Future decoder labels
are never used to select the current resource or frame. -/
theorem nativeUseLayerBarePlan_mass_eq_refinements {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ j, cvqcPrivate1_Word v j)
    (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+h = 14*10) (prior : Fin 14 → UseDecodedRecord) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask k h
      (nativeUseLayerBarePlan v split tr π k h (le_of_eq hK) prior) ψ =
      ∑ b : Fin 14 → UseDecodedRecord, if nativeUseLayerPrefixAgreement k prior b then
        nativeUseLayerBareFixedMass v split tr π b mask effect k h (le_of_eq hK) ψ else 0 := by
  induction h generalizing k prior with
  | zero =>
    have hk : k = 14*10 := by omega
    subst k
    change effect (14*10) ψ = ∑ b, if nativeUseLayerPrefixAgreement (14*10) prior b then effect (14*10) ψ else 0
    have hPrefix (b : Fin 14 → UseDecodedRecord) : nativeUseLayerPrefixAgreement (14*10) prior b ↔ b = prior :=
      ⟨fun q => (nativeUseLayerPrefixAgreement_terminal q).symm, fun q => by subst b; exact fun _ _ => rfl⟩
    simp only [hPrefix, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | succ h ih =>
    let s : Fin (14*10) := ⟨k,by omega⟩
    let decode (w : cvqcPrivate1_Word v k) := nativeUseLayerBareDecode v π s w
    let label (b : Fin 14 → UseDecodedRecord) := nativeUseLayerLabel b s
    let child (b : Fin 14 → UseDecodedRecord) (w : cvqcPrivate1_Word v k) :=
      nativeUseLayerBareCorrection v split tr b s *ᵥ
        (measuredWordSlice (w+mask k) *ᵥ (nativeUseLayerBarePrepare v split tr π b s *ᵥ ψ))
    let term (b : Fin 14 → UseDecodedRecord) (w : cvqcPrivate1_Word v k) :=
      nativeUseLayerBareFixedMass v split tr π b mask effect (k+1) h (by omega) (child b w)
    have hDist (b : Fin 14 → UseDecodedRecord) :
        (if nativeUseLayerPrefixAgreement k prior b then
          nativeUseLayerBareFixedMass v split tr π b mask effect k (h+1) (le_of_eq hK) ψ else 0) =
          ∑ w : cvqcPrivate1_Word v k, if nativeUseLayerPrefixAgreement k prior b ∧ decode w = some (label b)
            then term b w else 0 := by
      rw [nativeUseLayerBareFixedMass]
      change (if nativeUseLayerPrefixAgreement k prior b then
          ∑ w : cvqcPrivate1_Word v k, if decode w = some (label b) then term b w else 0 else 0) = _
      by_cases hb : nativeUseLayerPrefixAgreement k prior b <;> simp [hb]
    simp only [hDist]
    rw [Finset.sum_comm, cvqcPrivate1_planMass_succ]
    apply Finset.sum_congr rfl
    intro w _
    change (match decode w with
      | none => _
      | some a => _) = ∑ b : Fin 14 → UseDecodedRecord,
        if nativeUseLayerPrefixAgreement k prior b ∧ decode w = some (label b) then term b w else 0
    cases hd : decode w with
    | none => simp
    | some a =>
      let updated := nativeUseLayerRecordUpdate prior s a
      let ψ' := nativeUseLayerBareCorrection v split tr updated s *ᵥ
        (measuredWordSlice (w+mask k) *ᵥ (nativeUseLayerBarePrepare v split tr π prior s *ᵥ ψ))
      change nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) effect mask
        (k+1) h (nativeUseLayerBarePlan v split tr π (k+1) h (by omega) updated) ψ' =
          ∑ b : Fin 14 → UseDecodedRecord,
            if nativeUseLayerPrefixAgreement k prior b ∧ some a = some (label b) then term b w else 0
      rw [ih (k+1) (by omega) updated ψ']
      apply Finset.sum_congr rfl
      intro b _
      have hPrefix : nativeUseLayerPrefixAgreement (k+1) updated b ↔
          nativeUseLayerPrefixAgreement k prior b ∧ some a = some (label b) := by
        exact (nativeUseLayerPrefixAgreement_update_iff prior b s a).trans
          (and_congr Iff.rfl Option.some_inj.symm)
      by_cases hb : nativeUseLayerPrefixAgreement (k+1) updated b
      · rw [if_pos hb, if_pos (hPrefix.mp hb)]
        have hP : nativeUseLayerBarePrepare (Ref := Ref) v split tr π prior s =
            nativeUseLayerBarePrepare v split tr π b s := by
          rw [nativeUseLayerBarePrepare_usesPrefix (Ref := Ref) v split tr π prior b s (hPrefix.mp hb).1]
        have hF : nativeUseLayerBareCorrection (Ref := Ref) v split tr updated s =
            nativeUseLayerBareCorrection v split tr b s := by
          rw [nativeUseLayerBareCorrection_usesPrefix (Ref := Ref) v split tr updated b s hb]
        have hψ : ψ' = child b w := by
          unfold ψ' child
          rw [hF,hP]
        exact congrArg _ hψ
      · rw [if_neg hb, if_neg (mt hPrefix.mpr hb)]

/-- The sum over every complete refinement of the entire fourteen-invocation native
layer is subnormalized for arbitrary physical masks and entangled input. -/
theorem nativeUseLayerBareFixedMass_total_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ j, cvqcPrivate1_Word v j)
    (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ) (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) :
    (∑ b : Fin 14 → UseDecodedRecord, nativeUseLayerBareFixedMass v split tr π b mask effect 0 (14*10) (by decide) ψ) ≤
      nativePlainMass ψ := by
  let prior : Fin 14 → UseDecodedRecord := default
  have h := nativeUseLayerBarePlan_mass_eq_refinements v split tr π mask effect 0 (14*10) (by decide) prior ψ
  have hTrivial (b : Fin 14 → UseDecodedRecord) : nativeUseLayerPrefixAgreement 0 prior b :=
    fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  simp only [hTrivial, if_true] at h
  rw [← h]
  exact nativeUseLayerBarePlan_mass_le v split tr π 0 (14*10) (by decide) prior mask effect hEffect ψ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerFutureLayout


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev cvqcPrivate2_G := Fin (14*10)
private abbrev cvqcPrivate2_Other (k : cvqcPrivate2_G) := {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1}

/-- The actual unopened resource tensor at each of the fourteen physical
invocations. Removing these coordinates leaves the whole live state. -/
def nativeUseLayerForgetFuture {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (x : NativeUseLayerRegister v split tr k Ref) : NativeUseLayerBareRegister v k Ref :=
  (fun j => nativeUseForgetFuture v split tr (nativeUseLayerStage k j) (x.1 j),x.2)

/-- Independent selected unopened banks in the physical layer. The live
state may entangle all fourteen work registers, retired packets and the
additional reference. -/
noncomputable def nativeUseLayerFutureTensor {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ)
    (ψ : NativeUseLayerBareRegister v k Ref → ℂ) (x : NativeUseLayerRegister v split tr k Ref) : ℂ :=
  (∏ j, nativeUseClearResourceTail v split tr (b j) (nativeUseLayerStage k j)
    (10-(nativeUseLayerStage k j : ℕ)) (x.1 j).2.1) *
    ψ (nativeUseLayerForgetFuture v split tr k x)

/-- Strip only the other thirteen unopened resource banks in the focused
reference of an addressed invocation. -/
def nativeUseLayerOtherForget {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : cvqcPrivate2_G)
    (x : NativeUseLayerSpectators v split tr k Ref) : NativeUseLayerBareSpectators v k Ref :=
  (fun j => nativeUseForgetFuture v split tr (nativeUseLayerStage k j.1) (x.1 j),x.2)

noncomputable def nativeUseLayerOtherFuture {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord) (k : cvqcPrivate2_G)
    (x : NativeUseLayerSpectators v split tr k Ref) : ℂ :=
  ∏ j : cvqcPrivate2_Other k, nativeUseClearResourceTail v split tr (b j.1) (nativeUseLayerStage k j.1)
    (10-(nativeUseLayerStage k j.1 : ℕ)) (x.1 j).2.1

private theorem cvqcPrivate2_strip_cast (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    {s t : Fin 11} (h : s = t) (x : NativeUseRegister v split tr s Unit) :
    nativeUseForgetFuture v split tr t (cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) x) =
      cast (congrArg (fun j => NativeUseBareRegister v j Unit) h) (nativeUseForgetFuture v split tr s x) := by
  cases h
  rfl

private theorem cvqcPrivate2_resource_cast (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) {s t : Fin 11} (h : s = t) (x : NativeUseRegister v split tr s Unit) :
    nativeUseClearResourceTail v split tr b t (10-(t : ℕ))
      (cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) x).2.1 =
      nativeUseClearResourceTail v split tr b s (10-(s : ℕ)) x.2.1 := by
  cases h
  rfl

private theorem cvqcPrivate2_full_input_proj {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : cvqcPrivate2_G)
    (x : NativeUseLayerRegister v split tr k Ref) :
    nativeUseBareMapRef v (nativeUseLayerAddress k).2.castSucc (nativeUseLayerOtherForget v split tr k)
      (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc
        (nativeUseLayerInputEquiv v split tr Ref k x)) =
      nativeUseLayerBareInputEquiv v k Ref (nativeUseLayerForgetFuture v split tr k x) := by
  let i := (nativeUseLayerAddress k).1
  let h := nativeUseLayerStage_before k
  let l := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) (x.1 i)
  let r := cast (congrArg (fun j => NativeUseBareRegister v j Unit) h)
    (nativeUseForgetFuture v split tr (nativeUseLayerStage k i) (x.1 i))
  have hEq : nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc l = r :=
    cvqcPrivate2_strip_cast v split tr h (x.1 i)
  let rest := nativeUseLayerOtherForget v split tr k ((fun j : cvqcPrivate2_Other k => x.1 j.1),x.2)
  change ((nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc l).1,
    (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc l).2.1,rest) =
      (r.1,r.2.1,rest)
  rw [hEq]

private theorem cvqcPrivate2_prod_at (i : Fin 14) (f : Fin 14 → ℂ) :
    (∏ j, f j) = f i * (∏ j : {j : Fin 14 // j ≠ i}, f j.1) := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  exact congrArg (f i * ·) (Finset.prod_subtype ({i}ᶜ) (fun j => by simp) f)

/-- Focusing the original physical input presents the addressed resource
tensor to its own operation and moves all other unopened banks into a
multiplicative spectator. -/
theorem nativeUseLayerFutureTensor_inputFocus {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : cvqcPrivate2_G) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let C := nativeUseLayerBareInputEquiv v k Ref
    let φ (y : NativeUseBareRegister v s.castSucc (NativeUseLayerBareSpectators v k Ref)) := ψ (C.symm y)
    nativeUseLayerFutureTensor v split tr b k ψ ∘ D.symm =
      nativeUseFutureTensor v split tr (b i) s.castSucc
        (fun z : NativeUseBareRegister v s.castSucc (NativeUseLayerSpectators v split tr k Ref) =>
          nativeUseLayerOtherFuture v split tr b k z.2.2 *
            φ (nativeUseBareMapRef v s.castSucc (nativeUseLayerOtherForget v split tr k) z)) := by
  dsimp only
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let C := nativeUseLayerBareInputEquiv v k Ref
  funext y
  obtain ⟨x,rfl⟩ := D.surjective y
  simp only [Function.comp_apply,D,Equiv.symm_apply_apply]
  have h := cvqcPrivate2_full_input_proj v split tr k x
  dsimp only [nativeUseFutureTensor]
  rw [h,Equiv.symm_apply_apply]
  unfold nativeUseLayerFutureTensor
  rw [cvqcPrivate2_prod_at i]
  let l := cast (congrArg (fun t => NativeUseRegister v split tr t Unit) (nativeUseLayerStage_before k)) (x.1 i)
  let f (j : Fin 14) := nativeUseClearResourceTail v split tr (b j) (nativeUseLayerStage k j)
    (10-(nativeUseLayerStage k j : ℕ)) (x.1 j).2.1
  let p := ∏ j : cvqcPrivate2_Other k, f j.1
  let z := ψ (nativeUseLayerForgetFuture v split tr k x)
  change f i * p * z =
      nativeUseClearResourceTail v split tr (b i) s.castSucc (10-(s.castSucc : ℕ)) l.2.1 * (p*z)
  rw [cvqcPrivate2_resource_cast v split tr (b i) (nativeUseLayerStage_before k)]
  exact mul_assoc _ _ _

private def cvqcPrivate2_fullOtherAfter {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : cvqcPrivate2_G)
    (x : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    NativeUseLayerSpectators v split tr k Ref :=
  (fun j : cvqcPrivate2_Other k => cast (congrArg (fun s => NativeUseRegister v split tr s Unit)
    (nativeUseLayerStage_other k j.1 j.2)) (x.1 j.1),x.2)

private theorem cvqcPrivate2_full_output_proj {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : cvqcPrivate2_G)
    (x : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    nativeUseBareMapRef v (nativeUseLayerAddress k).2.succ (nativeUseLayerOtherForget v split tr k)
      (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ
        (nativeUseLayerOutputEquiv v split tr Ref k x)) =
      nativeUseLayerBareOutputEquiv v k Ref (nativeUseLayerForgetFuture v split tr (k.val+1) x) := by
  let i := (nativeUseLayerAddress k).1
  let h := nativeUseLayerStage_after k
  let l := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) (x.1 i)
  let r := cast (congrArg (fun j => NativeUseBareRegister v j Unit) h)
    (nativeUseForgetFuture v split tr (nativeUseLayerStage (k.val+1) i) (x.1 i))
  have hEq : nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ l = r :=
    cvqcPrivate2_strip_cast v split tr h (x.1 i)
  let rest := nativeUseLayerOtherForget v split tr k (cvqcPrivate2_fullOtherAfter v split tr k x)
  let next := (fun j : cvqcPrivate2_Other k => cast (congrArg (fun s => NativeUseBareRegister v s Unit)
    (nativeUseLayerStage_other k j.1 j.2)) (nativeUseForgetFuture v split tr (nativeUseLayerStage (k.val+1) j.1) (x.1 j.1)),x.2)
  have hRest : rest = next := by
    refine Prod.ext ?_ ?_
    · funext j
      exact cvqcPrivate2_strip_cast v split tr (nativeUseLayerStage_other k j.1 j.2) (x.1 j.1)
    · rfl
  change ((nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ l).1,
    (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ l).2.1,rest) = (r.1,r.2.1,next)
  rw [hEq,hRest]

/-- The actual output focus has the same product of the fourteen unopened
banks as the full joint physical basis. -/
theorem nativeUseLayerFutureTensor_outputFocus {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : cvqcPrivate2_G) (ψ : NativeUseLayerBareRegister v (k.val+1) Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    let C := nativeUseLayerBareOutputEquiv v k Ref
    let φ (y : NativeUseBareRegister v s.succ (NativeUseLayerBareSpectators v k Ref)) := ψ (C.symm y)
    nativeUseLayerFutureTensor v split tr b (k.val+1) ψ =
      (nativeUseFutureTensor v split tr (b i) s.succ
        (fun z : NativeUseBareRegister v s.succ (NativeUseLayerSpectators v split tr k Ref) =>
          nativeUseLayerOtherFuture v split tr b k z.2.2 *
            φ (nativeUseBareMapRef v s.succ (nativeUseLayerOtherForget v split tr k) z))) ∘ E := by
  dsimp only
  funext x
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  have h := cvqcPrivate2_full_output_proj v split tr k x
  simp only [Function.comp_apply]
  dsimp only [nativeUseFutureTensor]
  rw [h,Equiv.symm_apply_apply]
  unfold nativeUseLayerFutureTensor
  rw [cvqcPrivate2_prod_at i]
  let l := cast (congrArg (fun t => NativeUseRegister v split tr t Unit) (nativeUseLayerStage_after k)) (x.1 i)
  let f (j : Fin 14) := nativeUseClearResourceTail v split tr (b j) (nativeUseLayerStage (k.val+1) j)
    (10-(nativeUseLayerStage (k.val+1) j : ℕ)) (x.1 j).2.1
  let p := ∏ j : cvqcPrivate2_Other k, f j.1
  let p' := nativeUseLayerOtherFuture v split tr b k (cvqcPrivate2_fullOtherAfter v split tr k x)
  let z := ψ (nativeUseLayerForgetFuture v split tr (k.val+1) x)
  change f i * p * z =
      nativeUseClearResourceTail v split tr (b i) s.succ (10-(s.succ : ℕ)) l.2.1 * (p'*z)
  have hp : p' = p := by
    apply Finset.prod_congr rfl
    intro j _
    exact cvqcPrivate2_resource_cast v split tr (b j.1) (nativeUseLayerStage_other k j.1 j.2) (x.1 j.1)
  rw [hp, cvqcPrivate2_resource_cast v split tr (b i) (nativeUseLayerStage_after k)]
  exact mul_assoc _ _ _

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalSyndromeLiteralFault


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary GardenHose
open scoped Matrix Classical

private abbrev cvqcPrivate3_Data (v : ℕ) := Fin 3 → Fin 14 → Report v
private abbrev cvqcPrivate3_X (v : ℕ) := Fin 3 → Fin 3 → Report v
private abbrev cvqcPrivate3_Z (v : ℕ) := Fin 3 → Fin 9 → Report v

private def cvqcPrivate3_dataWord {v : ℕ} (p : cvqcPrivate3_Data v) : RegisterBasis v 42 :=
  fun j => let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j; p a.1 a.2

private theorem cvqcPrivate3_dataWord_at {v : ℕ} (p : cvqcPrivate3_Data v) (r : Fin 3) (i : Fin 14) :
    cvqcPrivate3_dataWord p (transversalAddress i r) = p r i := by
  simp [cvqcPrivate3_dataWord,transversalAddress]

private theorem cvqcPrivate3_packetChart {v : ℕ} (p : cvqcPrivate3_Data v) (x : cvqcPrivate3_X v) (z : cvqcPrivate3_Z v) :
    syndromeRegisterBasis (Report v) (syndromePacketWord p x z) = (cvqcPrivate3_dataWord p,x,z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j u
    change syndromePacketWord p x z
        (syndromeSites (.inl ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j))) u = cvqcPrivate3_dataWord p j u
    simp [syndromePacketWord,syndromeBinaryWord,cvqcPrivate3_dataWord]
  · funext j c u
    change syndromePacketWord p x z (syndromeSites (.inr (.inl (j,c)))) u = x j c u
    simp [syndromePacketWord,syndromeBinaryWord]
  · funext j c u
    change syndromePacketWord p x z (syndromeSites (.inr (.inr (j,c)))) u = z j c u
    simp [syndromePacketWord,syndromeBinaryWord]

private theorem cvqcPrivate3_packetWord_surj {v : ℕ} (a : RegisterBasis v 78) :
    ∃ (p : cvqcPrivate3_Data v) (x : cvqcPrivate3_X v) (z : cvqcPrivate3_Z v), syndromePacketWord p x z = a := by
  refine ⟨fun j i => a (syndromeDataSite j i),fun j c => a (syndromeXSite j c),
    fun j c => a (syndromeZSite j c),?_⟩
  funext j u
  obtain ⟨j,rfl⟩ := syndromeSites.surjective j
  rcases j with ⟨j,i⟩ | (⟨j,c⟩ | ⟨j,c⟩)
  · simp [syndromePacketWord,syndromeBinaryWord,syndromeDataSite]
  · simp [syndromePacketWord,syndromeBinaryWord,syndromeXSite]
  · simp [syndromePacketWord,syndromeBinaryWord,syndromeZSite]

private def cvqcPrivate3_zeroKet (b : Bool) (_ : Unit) : ℂ := if b then 0 else 1
private noncomputable def cvqcPrivate3_plusKet (b : Bool) (_ : Unit) : ℂ := hadamard b false

/-- The actual clear independent |0⟩ and |+⟩ syndrome preparations. -/
noncomputable def clearSyndromeAncillas (v : ℕ) : SyndromeRegisters (Report v → Unit → ℂ) :=
  (fun _ _ => encodeWithTraps v cvqcPrivate3_zeroKet,fun _ _ => encodeWithTraps v cvqcPrivate3_plusKet)

/-- A physical Pauli on just the distinguished live triple, in the
actual data chart used by the syndrome and decoder circuits. -/
noncomputable def syndromeLivePauli {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) : RegisterBasis v 42 → Ref → ℂ :=
  fun a r =>
    let p (j : Fin 3) (l : Fin 14) := a (transversalAddress l j)
    (∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j i + P.1 j))) *
      D (cvqcPrivate3_dataWord (fun j l => p j l + if l = i then P.1 j else 0)) r

/-- The actual clear extraction of a local Pauli on the honest input
has exactly the prescribed unpadded Pauli on data and each check
packet, preserving coherent phases. -/
theorem runSyndromeCipher_faultProduct {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ)
    (hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v)) :
    runSyndromeCipher (syndromeCipherDataFault i P (syndromeReadProduct D (clearSyndromeAncillas v))) =
      syndromeReadProduct (syndromeLivePauli i P D) (clearSyndromePauliAncillas v i P) := by
  funext a r
  obtain ⟨p,x,z,rfl⟩ := cvqcPrivate3_packetWord_surj a
  rw [runSyndromeCipher_localPauli,hHonest]
  unfold syndromeReadProduct syndromeLivePauli clearSyndromeAncillas clearSyndromePauliAncillas
  simp only [cvqcPrivate3_packetChart,cvqcPrivate3_dataWord_at,frame,zero_dotProduct,sign_zero,one_mul,add_zero,
    Finset.prod_mul_distrib]
  let Q := ∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j i + P.1 j))
  let F := ∏ j : Fin 3, ∏ c : Fin 3, sign (xCheckFlip i (P.2 j) c ⬝ᵥ x j c)
  let Z' := ∏ j : Fin 3, ∏ c : Fin 9, encodeWithTraps v cvqcPrivate3_zeroKet (z j c + zCheckFlip i (P.1 j) c) ()
  let X' := ∏ j : Fin 3, ∏ c : Fin 3, encodeWithTraps v cvqcPrivate3_plusKet (x j c) ()
  let V := D (cvqcPrivate3_dataWord (fun j l => p j l + if l = i then P.1 j else 0)) r
  change (Q * F) * (Z' * X' * V) = Z' * (F * X') * (Q * V)
  ring

/-- A single actual originally padded syndrome branch, including its
literal CNOT network, native raw reports, measured ciphertext faults,
and exact surviving 42-key update. -/
theorem physicalSyndromeRead_literalPauli {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (P : CoordinateFrame v) (k : RegisterKeys v 78)
    (q : SyndromeRegisters (Pad (Positions v))) (D : RegisterBasis v 42 → Ref → ℂ)
    (hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v))
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    let next := runSyndromeKeys k
    physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π k
      (syndromeCipherDataFault i P (syndromeReadProduct D (clearSyndromeAncillas v)))))) raw a r =
      extractedSyndromeAmplitude v π i P (syndromeReportKeys next) q raw *
        applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i P D) a r := by
  dsimp only
  rw [runSyndromeCipher_applyRegisterPads,runSyndromeCipher_faultProduct i P D hHonest,physicalSyndromeRead_paddedPauli]

/-- The native syndrome extraction is linear separately in each
retained physical amplitude, including coherent Pauli expansions. -/
theorem runSyndromeCipher_sum_smul {Ref J : Type*} [Fintype J] {v : ℕ}
    (F : J → RegisterBasis v 78 → Ref → ℂ) (c : J → ℂ) :
    runSyndromeCipher (∑ j, c j • F j) = ∑ j, c j • runSyndromeCipher (F j) := by
  funext a r
  obtain ⟨p,x,z,rfl⟩ := cvqcPrivate3_packetWord_surj a
  rw [runSyndromeCipher_packet_pullback]
  simp only [Finset.sum_apply,Pi.smul_apply,runSyndromeCipher_packet_pullback]

/-- Faulting the full register below the pad is the same operation as
faulting only the live data part before attaching the clear checks. -/
theorem syndromeCipherDataFault_product {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) (C : SyndromeRegisters (Report v → Unit → ℂ)) :
    syndromeCipherDataFault i P (syndromeReadProduct D C) = syndromeReadProduct (syndromeLivePauli i P D) C := by
  funext a r
  obtain ⟨p,x,z,rfl⟩ := cvqcPrivate3_packetWord_surj a
  have pd (j : Fin 3) (l : Fin 14) : syndromePacketWord p x z (syndromeDataSite j l) = p j l := by
    funext u
    simp [syndromePacketWord,syndromeBinaryWord,syndromeDataSite]
  have px (j c : Fin 3) : syndromePacketWord p x z (syndromeXSite j c) = x j c := by
    funext u
    simp [syndromePacketWord,syndromeBinaryWord,syndromeXSite]
  have pz (j : Fin 3) (c : Fin 9) : syndromePacketWord p x z (syndromeZSite j c) = z j c := by
    funext u
    simp [syndromePacketWord,syndromeBinaryWord,syndromeZSite]
  unfold syndromeCipherDataFault syndromeReadProduct syndromeLivePauli
  simp only [pd,px,pz,cvqcPrivate3_packetChart,cvqcPrivate3_dataWord_at]
  let Z' := ∏ j : Fin 3, ∏ c : Fin 9, C.1 j c (z j c) ()
  let X' := ∏ j : Fin 3, ∏ c : Fin 3, C.2 j c (x j c) ()
  let Q := ∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j i + P.1 j))
  let V := D (cvqcPrivate3_dataWord (fun j l => p j l + if l = i then P.1 j else 0)) r
  change Q * (Z' * X' * V) = Z' * X' * (Q * V)
  ring

/-- The literal unencrypted source preparation lies in the honest
syndrome sector, retaining arbitrary entangled auxiliary packets. -/
theorem clearSyndromeReadProduct_honest {Ref : Type*} (v : ℕ) (ψ : Blocks Logical → Ref → ℂ) :
    let φ := fun b r => encodeThree ψ (transversalBasis b) r
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
    runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v) := by
  dsimp only
  let φ := fun b r => encodeThree ψ (transversalBasis b) r
  let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
  let K : RegisterKeys v 78 := fun _ => ⟨0,0⟩
  have hState : syndromeReadProduct D (clearSyndromeAncillas v) =
      encodeRegister v 78 (Equiv.refl _) K (initializedSyndromeState φ) := by
    funext a r
    obtain ⟨⟨b,x,z⟩,rfl⟩ := (syndromeRegisterBasis (Report v)).symm.surjective a
    rw [initializedSyndrome_cipher_product]
    unfold syndromeReadProduct clearSyndromeAncillas
    simp only [Equiv.apply_symm_apply]
    have hd : syndromeDataKeys K = fun _ => ⟨0,0⟩ := rfl
    have hp₁ (j : Fin 3) (c : Fin 9) : (syndromeReportKeys K).1 j c = ⟨0,0⟩ := rfl
    have hp₂ (j c : Fin 3) : (syndromeReportKeys K).2 j c = ⟨0,0⟩ := rfl
    simp only [hd,D,hp₁,hp₂,encrypt,zero_dotProduct,sign_zero,one_mul,rawZIndex,add_zero,
      Equiv.coe_refl,Function.comp_id]
    let Z' := ∏ j : Fin 3, ∏ c : Fin 9, encodeWithTraps v cvqcPrivate3_zeroKet (z j c) ()
    let X' := ∏ j : Fin 3, ∏ c : Fin 3, encodeWithTraps v cvqcPrivate3_plusKet (x j c) ()
    change Z' * X' * D b r = D b r * X' * Z'
    ring
  have hFixed := runSyndromeCipher_clearHonest v ψ
  dsimp only at hFixed
  change runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) = _
  rw [hState]
  exact hFixed

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeBareAdaptive


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2800
set_option maxHeartbeats 900000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev cvqcPrivate4_Word (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The native reduced register at a natural chronological index. The
suffix definitions use stages at most ten. -/
def nativeUseBareStage (k : ℕ) : Fin 11 := ⟨min k 10, Nat.lt_succ_of_le (min_le_right _ _)⟩

abbrev NativeUseBareTime (v k : ℕ) (Ref : Type*) := NativeUseBareRegister v (nativeUseBareStage k) Ref

private theorem cvqcPrivate4_stage_before (k : Fin 10) : nativeUseBareStage k = k.castSucc := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt k.isLt)

private theorem cvqcPrivate4_stage_after (k : Fin 10) : nativeUseBareStage (k.val+1) = k.succ := by
  apply Fin.ext
  exact min_eq_left k.isLt

private def cvqcPrivate4_beforeAddress (v : ℕ) (s : Fin 10) (Ref : Type*) :
    NativeUseBareTime v s Ref ≃ NativeUseBareRegister v s.castSucc Ref :=
  Equiv.cast (congrArg (fun j => NativeUseBareRegister v j Ref) (cvqcPrivate4_stage_before s))

private def cvqcPrivate4_afterAddress (v : ℕ) (s : Fin 10) (Ref : Type*) :
    NativeUseBareTime v (s.val+1) Ref ≃ NativeUseBareRegister v s.succ Ref :=
  Equiv.cast (congrArg (fun j => NativeUseBareRegister v j Ref) (cvqcPrivate4_stage_after s))

/-- The actual next preparation on naturally indexed working/retired rows. -/
noncomputable def nativeUseBarePrepareAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (prior : UseDecodedRecord) (s : Fin 10) :
    Matrix (cvqcPrivate4_Word v s × NativeUseBareTime v (s.val+1) Ref) (NativeUseBareTime v s Ref) ℂ :=
  (nativeUseBarePrepare (Ref := Ref) v split tr π prior s).submatrix
    ((Equiv.refl (cvqcPrivate4_Word v s)).prodCongr (cvqcPrivate4_afterAddress v s Ref)) (cvqcPrivate4_beforeAddress v s Ref)

/-- The actual correction uses the decoded word and the existing record. -/
noncomputable def nativeUseBareCorrectionAt {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    Matrix (NativeUseBareTime v (s.val+1) Ref) (NativeUseBareTime v (s.val+1) Ref) ℂ :=
  ((nativeUseBareFrame (Ref := Ref) v split tr b s)ᴴ).submatrix (cvqcPrivate4_afterAddress v s Ref) (cvqcPrivate4_afterAddress v s Ref)

private theorem cvqcPrivate4_barePrepareAt_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (prior : UseDecodedRecord) (s : Fin 10) :
    let P := nativeUseBarePrepareAt (Ref := Ref) v split tr π prior s
    Pᴴ * P = 1 := by
  dsimp only [nativeUseBarePrepareAt]
  rw [Matrix.conjTranspose_submatrix]
  let P := nativeUseBarePrepare (Ref := Ref) v split tr π prior s
  let B := cvqcPrivate4_beforeAddress v s Ref
  let A := (Equiv.refl (cvqcPrivate4_Word v s)).prodCongr (cvqcPrivate4_afterAddress v s Ref)
  have h := Matrix.submatrix_mul_equiv Pᴴ P B A B
  have hP : Pᴴ * P = 1 := nativeUseBarePrepare_isometry v split tr π prior s
  rw [hP, Matrix.submatrix_one_equiv] at h
  exact h

private theorem cvqcPrivate4_bareCorrectionAt_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    let F := nativeUseBareCorrectionAt (Ref := Ref) v split tr b s
    Fᴴ * F = 1 := by
  dsimp only [nativeUseBareCorrectionAt]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_conjTranspose,
    nativeUseBareFrame_unitary, Matrix.submatrix_one_equiv]

/-- The native chronological controller loads the next selected normalized
resource using the previous strict decoded outcomes, observes the shifted
physical row, and updates its state using the unshifted saved word. -/
noncomputable def nativeUseBarePlan {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → k+h ≤ 10 → UseDecodedRecord →
      NativePlainPlan (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) k h
  | _, 0, _, _ => PUnit.unit
  | k, h+1, hK, prior =>
    let s : Fin 10 := ⟨k,by omega⟩
    (nativeUseBarePrepareAt v split tr π prior s,fun w =>
      (nativeUseDecodeWord v π (nativeUseLayerGroup s) w).map fun label =>
        let new := nativeUseRecordUpdate prior s label
        (nativeUseBareCorrectionAt v split tr new s,nativeUseBarePlan v split tr π (k+1) h (by omega) new))

theorem nativeUseBarePlan_bounded {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) (hK : k+h ≤ 10) (prior : UseDecodedRecord) :
    nativePlainPlanBounded (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) k h
      (nativeUseBarePlan v split tr π k h hK prior) := by
  induction h generalizing k prior with
  | zero => trivial
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    rw [nativeUseBarePlan, nativePlainPlanBounded]
    refine ⟨le_of_eq (cvqcPrivate4_barePrepareAt_isometry v split tr π prior s), fun w => ?_⟩
    dsimp only
    cases nativeUseDecodeWord v π (nativeUseLayerGroup k) w with
    | none => trivial
    | some label =>
      simp only [Option.map_some]
      let new := nativeUseRecordUpdate prior s label
      exact ⟨le_of_eq (cvqcPrivate4_bareCorrectionAt_isometry v split tr new s), ih (k+1) (by omega) new⟩

/-- The complete on-demand adaptive native use is subnormalized for any
shifted physical word history. All decoded records occur in this one
instrument, and the suffix can use an arbitrary bounded terminal effect. -/
theorem nativeUseBarePlan_mass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) (hK : k+h ≤ 10) (prior : UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate4_Word v j) (effect : ∀ j, (NativeUseBareTime v j Ref → ℂ) → ℝ)
    (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ) (ψ : NativeUseBareTime v k Ref → ℂ) :
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref)
      effect mask k h (nativeUseBarePlan v split tr π k h hK prior) ψ ≤ nativePlainMass ψ :=
  nativePlainPlanMass_le _ _ effect mask hEffect k h _ (nativeUseBarePlan_bounded v split tr π k h hK prior) ψ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerBareEncoding


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private theorem cvqcPrivate5_lowerWidth (s : Fin 11) : (nativeUseLowerCount s / 2) * 2 = nativeUseLowerCount s := by
  fin_cases s <;> decide

/-- The work and retired part of a canonical invocation, with the choice
of all unopened resources kept out of this local kernel. -/
noncomputable def nativeUseBareClearKernel (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (a : Qubits (nativeUseWorkingCount s)) (x : NativeUseBareRegister v s Unit) : ℂ :=
  nativeUseClearLower v tr (nativeUseLowerCount s/2) (x.2.1 ∘ finCongr (cvqcPrivate5_lowerWidth s)) *
    encodeRegister v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun z (_ : Unit) => if z = a then 1 else 0) x.1 ()

private theorem cvqcPrivate5_nativeUseClearKernel_factor (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (a : Qubits (nativeUseWorkingCount s))
    (x : NativeUseRegister v split tr s Unit) :
    nativeUseClearKernel v split tr b s a x =
      nativeUseClearResourceTail v split tr b s (10-s) x.2.1 *
        nativeUseBareClearKernel v tr s a (nativeUseForgetFuture v split tr s x) := by
  rcases x with ⟨data,bank,lower,⟨⟩⟩
  exact mul_assoc _ _ _

/-- The reduced honest data and retired packets are independent of the
decoded labels selecting still unopened banks. -/
noncomputable def nativeUseLayerBareEncode {Ref : Type*} (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : ℕ) (φ : NativeUseLayerLogical k → Ref → ℂ) (x : NativeUseLayerBareRegister v k Ref) : ℂ :=
  ∑ a : NativeUseLayerLogical k,
    (∏ i, nativeUseBareClearKernel v tr (nativeUseLayerStage k i) (a i) (x.1 i)) * φ a x.2

/-- Exact tensor factorization of the original canonical encoders, with
one common reduced amplitude for every selected decoded refinement. -/
theorem nativeUseClearLayerEncode_futureTensor {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : ℕ) (φ : NativeUseLayerLogical k → Ref → ℂ) :
    nativeUseClearLayerEncode v split tr b k φ =
      nativeUseLayerFutureTensor v split tr b k (nativeUseLayerBareEncode v tr k φ) := by
  funext x
  unfold nativeUseClearLayerEncode nativeUseLayerFutureTensor nativeUseLayerBareEncode
  simp only [cvqcPrivate5_nativeUseClearKernel_factor,Finset.prod_mul_distrib,nativeUseLayerForgetFuture,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_assoc _ _ _

private theorem cvqcPrivate5_terminalResourceAmplitude (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (h : s = 10)
    (x : NativeUseResourceTail v split tr s (10-s)) :
    nativeUseClearResourceTail v split tr b s (10-s) x = 1 := by
  subst s
  rfl

/-- Once all physical resource banks have been consumed, their amplitudes
are exactly one in the terminal full basis. -/
theorem nativeUseLayerFutureTensor_finished {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v (14*10) Ref → ℂ) :
    nativeUseLayerFutureTensor v split tr b (14*10) ψ =
      ψ ∘ nativeUseLayerForgetFuture v split tr (14*10) := by
  funext x
  have hx (i : Fin 14) := cvqcPrivate5_terminalResourceAmplitude v split tr (b i) _
    (nativeUseLayerStage_terminal i) (x.1 i).2.1
  simp only [nativeUseLayerFutureTensor,hx,Finset.prod_const_one,one_mul,Function.comp_apply]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerBareSuffix


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate6_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The actual reduced path at one saved compatible record. Only the
shifted physical row affects the state, so the other Fourier coordinate
can remain outside the plaintext computation. -/
noncomputable def nativeUseLayerBareSuffix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate6_W v j) :
    (k h : ℕ) → k+h ≤ 14*10 →
      FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h →
    (NativeUseLayerBareRegister v k Ref → ℂ) → (NativeUseLayerBareRegister v (physicalReadPathEnd k h) Ref → ℂ)
  | _, 0, _, _, ψ => ψ
  | k, h+1, hk, y, ψ =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let P := nativeUseLayerBarePrepare v split tr π b j
    let F := nativeUseLayerBareCorrection v split tr b j
    let z := measuredWordSlice ((y.1 : cvqcPrivate6_W v k)+mask k) *ᵥ (P *ᵥ ψ)
    nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) y.2 (F *ᵥ z)

/-- The accepted-word tape sum of a fixed actual reduced suffix is its
exact adaptive-branch mass in the finite decoder's label fiber. -/
theorem nativeUseLayerBareSuffix_sum_effect {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate6_W v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+h ≤ 14*10) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    let Y := FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h
    (∑ y : Y, effect (physicalReadPathEnd k h) (nativeUseLayerBareSuffix v split tr π raw b mask k h hK y ψ)) =
      nativeUseLayerBareFixedMass v split tr π b mask effect k h hK ψ := by
  dsimp only
  let m := nativeUseLayerGroupWidth v
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, effect k ψ) = effect k ψ
    simp
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let Y := ↥(A k (R k))
    let Z := FutureUseOutcomes m R A (k+1) h
    let φ (w : cvqcPrivate6_W v k) := nativeUseLayerBareCorrection v split tr b j *ᵥ
      (measuredWordSlice (w+mask k) *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ ψ))
    let Wt (w : cvqcPrivate6_W v k) := nativeUseLayerBareFixedMass v split tr π b mask effect (k+1) h (by omega) (φ w)
    let T (p : Y × Z) := effect (physicalReadPathEnd (k+1) h)
      (nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) p.2 (φ p.1))
    change (∑ p : Y × Z, T p) = _
    rw [Fintype.sum_prod_type]
    have hTail (z : Y) : (∑ y : Z, T (z,y)) = Wt z := ih (k+1) (by omega) (φ z)
    simp only [hTail]
    rw [Finset.sum_coe_sort]
    have hSet : A k (R k) = Finset.univ.filter (fun w : cvqcPrivate6_W v k =>
        nativeUseLayerBareDecode v π j w = some (nativeUseLayerLabel b j)) := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact nativeUseLayerBareDecode_compatible v split tr π raw b j (R k) w
    rw [hSet,Finset.sum_filter,nativeUseLayerBareFixedMass]

/-- Summing the entire jointly entangled reduced branch over all original
decoded and compatible hidden words is bounded by its incoming mass. -/
theorem nativeUseLayerBareSuffix_total_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (mask : ∀ j, cvqcPrivate6_W v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) :
    (∑ b : Fin 14 → UseDecodedRecord,
      ∑ y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10),
      effect (physicalReadPathEnd 0 (14*10)) (nativeUseLayerBareSuffix v split tr π raw b mask 0 (14*10) (by decide) y ψ)) ≤
      nativePlainMass ψ := by
  simp only [nativeUseLayerBareSuffix_sum_effect v split tr π raw]
  exact nativeUseLayerBareFixedMass_total_le v split tr π mask effect hEffect ψ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerFutureReplay


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate7_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private noncomputable instance cvqcPrivate7_instFintypeNativeUseLayerSpectators {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

private noncomputable instance cvqcPrivate7_instFintypeNativeUseLayerBareSpectators {Ref : Type*} [Fintype Ref] (v : ℕ) (k : Fin (14*10)) :
    Fintype (NativeUseLayerBareSpectators v k Ref) := by
  unfold NativeUseLayerBareSpectators
  infer_instance

private noncomputable instance cvqcPrivate7_instDecidableEqNativeUseLayerBareSpectators {Ref : Type*} (v : ℕ) (k : Fin (14*10)) :
    DecidableEq (NativeUseLayerBareSpectators v k Ref) := Classical.decEq _

/-- At any of the original 140 cuts, the preloaded physical computation
equals the actual on-demand computation while preserving the other
thirteen unopened resource banks and all entanglement of the live state. -/
theorem nativeUseLayerDecodedStep_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (ψ : NativeUseLayerBareRegister v k Ref → ℂ) (w : cvqcPrivate7_W v k) :
    measuredWordSlice w *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ
      nativeUseLayerFutureTensor v split tr b k ψ) =
      nativeUseLayerFutureTensor v split tr b (k.val+1) (nativeUseLayerBareCorrection v split tr b k *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ))) := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let R := NativeUseLayerSpectators v split tr k Ref
  let S := NativeUseLayerBareSpectators v k Ref
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let E := nativeUseLayerOutputEquiv v split tr Ref k
  let B := nativeUseLayerBareInputEquiv v k Ref
  let C := nativeUseLayerBareOutputEquiv v k Ref
  let L := nativeUseLayerWordEquiv v k
  let f := nativeUseLayerOtherFuture (Ref := Ref) v split tr b k
  let p := nativeUseLayerOtherForget (Ref := Ref) v split tr k
  let φ := ψ ∘ B.symm
  let χ (z : NativeUseBareRegister v s.castSucc R) := f z.2.2 * φ (nativeUseBareMapRef v s.castSucc p z)
  let q (z : NativeUseBareRegister v s.succ R) := f z.2.2 *
    ((nativeUseBareFrame v split tr (b i) s)ᴴ *ᵥ (measuredWordSlice (L w) *ᵥ
      (nativeUseBarePrepare v split tr π (b i) s *ᵥ φ))) (nativeUseBareMapRef v s.succ p z)
  let bare := nativeUseLayerBareCorrection v split tr b k *ᵥ
    (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ))
  have hBare : bare ∘ C.symm =
      (nativeUseBareFrame v split tr (b i) s)ᴴ *ᵥ
        (measuredWordSlice (L w) *ᵥ (nativeUseBarePrepare v split tr π (b i) s *ᵥ φ)) := by
    funext y
    have h := nativeUseLayerBareStep_apply v split tr π b k ψ w (C.symm y)
    dsimp only at h
    change bare (C.symm y) = ((nativeUseBareFrame v split tr (b i) s)ᴴ *ᵥ
      (measuredWordSlice (L w) *ᵥ (nativeUseBarePrepare v split tr π (b i) s *ᵥ φ))) (C (C.symm y)) at h
    exact h.trans (congrArg _ (C.apply_symm_apply y))
  have hIn : nativeUseLayerFutureTensor v split tr b k ψ ∘ D.symm =
      nativeUseFutureTensor v split tr (b i) s.castSucc χ :=
    nativeUseLayerFutureTensor_inputFocus v split tr b k ψ
  have hOut : nativeUseLayerFutureTensor v split tr b (k.val+1) bare =
      (nativeUseFutureTensor v split tr (b i) s.succ q) ∘ E := by
    have h := nativeUseLayerFutureTensor_outputFocus v split tr b k bare
    dsimp only at h
    change _ = (nativeUseFutureTensor v split tr (b i) s.succ
      (fun z : NativeUseBareRegister v s.succ R => f z.2.2 * (bare ∘ C.symm) (nativeUseBareMapRef v s.succ p z))) ∘ E at h
    rw [hBare] at h
    exact h
  let τ := measuredWordSlice (L w) *ᵥ (nativeUseBarePrepare v split tr π (b i) s *ᵥ χ)
  let N := (nativeUseBareFrame (Ref := R) v split tr (b i) s)ᴴ
  have hCore : N *ᵥ τ = q := by
    funext y
    exact nativeUseBareDecoded_mulRef v split tr π (b i) s p f φ (L w) y
  have hLocal : measuredWordSlice (L w) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s (b i) *ᵥ
      nativeUseFutureTensor v split tr (b i) s.castSucc χ) =
      nativeUseFutureTensor v split tr (b i) s.succ (N *ᵥ τ) :=
    nativeUsePlacedDecodedStep_futureTensor (Ref := R) v split tr π (b i) s χ (L w)
  have hFocused := hLocal.trans (congrArg (nativeUseFutureTensor v split tr (b i) s.succ) hCore)
  funext x
  rw [nativeUseLayerDecodedPrepare_slice_apply, hIn, hOut]
  exact congrFun hFocused (E x)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalSyndromeCoordinateChart


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary GardenHose
open scoped Matrix Classical

abbrev SyndromeOffData (v : ℕ) (i : Fin 14) := Fin 3 → {j : Fin 14 // j ≠ i} → Report v
abbrev SyndromeOffBits (i : Fin 14) := Fin 3 → {j : Fin 14 // j ≠ i} → Bool

private def cvqcPrivate8_coordinateChart (α : Type*) (i : Fin 14) :
    (Fin 42 → α) ≃ (Fin 3 → α) × (Fin 3 → {j : Fin 14 // j ≠ i} → α) :=
  (Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans ((Equiv.piCongrRight fun _ : Fin 3 => TrapCode.splitAt i α).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)))

/-- Separate the flagged triple from the actual 42 live physical
packet addresses, preserving the ordered reference on the other 39. -/
def syndromeCoordinateChart (v : ℕ) (i : Fin 14) :
    RegisterBasis v 42 ≃ CoordinateTriple v × SyndromeOffData v i :=
  cvqcPrivate8_coordinateChart (Report v) i

theorem syndromeCoordinateChart_apply (v : ℕ) (i : Fin 14) (a : RegisterBasis v 42) :
    syndromeCoordinateChart v i a = (fun r => a (transversalAddress i r),
      fun r j => a (transversalAddress j.1 r)) := rfl

/-- The same distinguished-coordinate ordering on the source's 42
logical data wires. -/
def syndromeLogicalCoordinateChart (i : Fin 14) : Qubits 42 ≃ Qubits 3 × SyndromeOffBits i :=
  cvqcPrivate8_coordinateChart Bool i

theorem syndromeLogicalCoordinateChart_apply (i : Fin 14) (a : Qubits 42) :
    syndromeLogicalCoordinateChart i a = (fun r => a (transversalAddress i r),
      fun r j => a (transversalAddress j.1 r)) := rfl

/-- The actual syndrome live Pauli is the exact local coordinate Pauli
in the physical chart retaining the other packets and reference. -/
theorem syndromeLivePauli_chart {Ref : Type*} {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (D : RegisterBasis v 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    let E := syndromeCoordinateChart v i
    syndromeLivePauli i P D a r =
      coordinatePauli P (fun b (s : SyndromeOffData v i × Ref) => D (E.symm (b,s.1)) s.2)
        (E a).1 ((E a).2,r) := by
  dsimp only
  let E := syndromeCoordinateChart v i
  let shifted : RegisterBasis v 42 := fun j =>
    let p := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    a (transversalAddress p.2 p.1) + if p.2 = i then P.1 p.1 else 0
  have he : E shifted = ((E a).1 + P.1,(E a).2) := by
    refine Prod.ext ?_ ?_
    · funext j
      change (syndromeCoordinateChart v i shifted).1 j = ((syndromeCoordinateChart v i a).1 + P.1) j
      rw [syndromeCoordinateChart_apply,syndromeCoordinateChart_apply]
      simp [shifted,transversalAddress]
    · funext j l
      change (syndromeCoordinateChart v i shifted).2 j l = (syndromeCoordinateChart v i a).2 j l
      rw [syndromeCoordinateChart_apply,syndromeCoordinateChart_apply]
      simp [shifted,transversalAddress,l.property]
  change (∏ j : Fin 3, sign (P.2 j ⬝ᵥ ((E a).1 j + P.1 j))) * D shifted r = _
  unfold coordinatePauli
  dsimp only
  exact congrArg (fun z => (∏ j : Fin 3, sign (P.2 j ⬝ᵥ ((E a).1 j + P.1 j))) * D z r)
    ((E.symm_apply_apply shifted).symm.trans (congrArg E.symm he))

private theorem cvqcPrivate8_prod_one_coord (i : Fin 14) (f : Fin 14 → ℂ) :
    (∏ j, f j) = f i * ∏ j : {j : Fin 14 // j ≠ i}, f j.1 := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  exact congrArg (f i * ·) (Finset.prod_subtype ({i}ᶜ) (fun j => by simp) f)

private theorem cvqcPrivate8_product_data_coords (i : Fin 14) (f : Fin 42 → ℂ) :
    (∏ j, f j) = (∏ r : Fin 3, f (transversalAddress i r)) *
      ∏ r : Fin 3, ∏ j : {j : Fin 14 // j ≠ i}, f (transversalAddress j.1 r) := by
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) f, Fintype.prod_prod_type]
  have h (r : Fin 3) : (∏ j : Fin 14, f (finProdFinEquiv (r,j))) =
      f (transversalAddress i r) * ∏ j : {j : Fin 14 // j ≠ i}, f (transversalAddress j.1 r) :=
    cvqcPrivate8_prod_one_coord i (fun j => f (transversalAddress j r))
  simp only [h,Finset.prod_mul_distrib]

theorem cipherBasis_clear (v : ℕ) (b : Bool) (a : Report v) :
    cipherBasis v (Equiv.refl _) ⟨0,0⟩ b a = innerColumn v b a := by
  simp [cipherBasis,encrypt,rawZIndex,innerColumn]

/-- Encode the other 39 packets into a reference while leaving the
selected coordinate's three logical bits available. -/
noncomputable def syndromeOtherEncoding {Ref : Type*} (v : ℕ) (i : Fin 14) (φ : Qubits 42 → Ref → ℂ)
    (d : Qubits 3) (r : SyndromeOffData v i × Ref) : ℂ :=
  ∑ z : SyndromeOffBits i, (∏ j : Fin 3, ∏ l : {l : Fin 14 // l ≠ i}, innerColumn v (z j l) (r.1 j l)) *
    φ ((syndromeLogicalCoordinateChart i).symm (d,z)) r.2

/-- The complete source trap encoding decomposes exactly into the
flagged three-packet encoding and the encoded complementary reference. -/
theorem encodeRegister_syndromeCoordinate {Ref : Type*} (v : ℕ) (i : Fin 14)
    (φ : Qubits 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    let E := syndromeCoordinateChart v i
    encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r =
      encodeTrapCoordinate v (syndromeOtherEncoding v i φ) (E a).1 ((E a).2,r) := by
  dsimp only
  let E := syndromeCoordinateChart v i
  let B := syndromeLogicalCoordinateChart i
  unfold encodeRegister
  rw [← Equiv.sum_comp B.symm, Fintype.sum_prod_type]
  have hB (d : Qubits 3) (z : SyndromeOffBits i) :
      (∏ j, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (B.symm (d,z) j) (a j)) =
      (∏ j : Fin 3, innerColumn v (d j) ((E a).1 j)) *
        ∏ j : Fin 3, ∏ l : {l : Fin 14 // l ≠ i}, innerColumn v (z j l) ((E a).2 j l) := by
    let f (j : Fin 42) := cipherBasis v (Equiv.refl _) ⟨0,0⟩ (B.symm (d,z) j) (a j)
    rw [show (∏ j, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (B.symm (d,z) j) (a j)) = ∏ j, f j from rfl,
      cvqcPrivate8_product_data_coords i f]
    have hd (j : Fin 3) : B.symm (d,z) (transversalAddress i j) = d j :=
      congrFun (congrArg Prod.fst (B.apply_symm_apply (d,z))) j
    have hz (j : Fin 3) (l : {l : Fin 14 // l ≠ i}) : B.symm (d,z) (transversalAddress l.1 j) = z j l :=
      congrFun (congrFun (congrArg Prod.snd (B.apply_symm_apply (d,z))) j) l
    simp only [f,hd,hz,cipherBasis_clear]
    rfl
  simp only [hB,mul_assoc,← Finset.mul_sum]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeAllRefinementMass


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate9_Word (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The mass of a fixed decoded refinement, in the resource-on-demand
basis. The underlying raw rows are counted once and only when their
strict unshifted decode gives exactly this refinement. -/
noncomputable def nativeUseBareFixedMass {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate9_Word v j) (effect : ∀ j, (NativeUseBareTime v j Ref → ℂ) → ℝ) :
    (k h : ℕ) → k+h ≤ 10 → (NativeUseBareTime v k Ref → ℂ) → ℝ
  | k, 0, _, ψ => effect k ψ
  | k, h+1, hK, ψ =>
    let s : Fin 10 := ⟨k,by omega⟩
    let P := nativeUseBarePrepareAt v split tr π b s
    let F := nativeUseBareCorrectionAt v split tr b s
    ∑ w : cvqcPrivate9_Word v k, if nativeUseDecodeWord v π (nativeUseLayerGroup k) w = some (nativeUseLabel b (nativeUseLayerGroup k))
      then nativeUseBareFixedMass v split tr π b mask effect (k+1) h (by omega)
        (F *ᵥ (measuredWordSlice (w+mask k) *ᵥ (P *ᵥ ψ)))
      else 0

private theorem cvqcPrivate9_planMass_succ {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (prior : UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate9_Word v j) (effect : ∀ j, (NativeUseBareTime v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+(h+1) ≤ 10) (ψ : NativeUseBareTime v k Ref → ℂ) :
    let s : Fin 10 := ⟨k,by omega⟩
    let P := nativeUseBarePrepareAt v split tr π prior s
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) effect mask k (h+1)
      (nativeUseBarePlan v split tr π k (h+1) hK prior) ψ =
    ∑ w : cvqcPrivate9_Word v k,
      match nativeUseDecodeWord v π (nativeUseLayerGroup k) w with
      | none => 0
      | some label =>
        let updated := nativeUseRecordUpdate prior s label
        let F := nativeUseBareCorrectionAt v split tr updated s
        nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) effect mask (k+1) h
          (nativeUseBarePlan v split tr π (k+1) h (by omega) updated)
          (F *ᵥ (measuredWordSlice (w+mask k) *ᵥ (P *ᵥ ψ))) := by
  dsimp only
  rw [nativeUseBarePlan,nativePlainPlanMass]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  cases nativeUseDecodeWord v π (nativeUseLayerGroup k) w <;> rfl

/-- Summing distinct decoded refinements and their compatible raw words
is exactly the one deterministic native controller. Future decoder labels
are never used to select the current resource or frame. -/
theorem nativeUseBarePlan_mass_eq_refinements {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ j, cvqcPrivate9_Word v j)
    (effect : ∀ j, (NativeUseBareTime v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+h = 10) (prior : UseDecodedRecord) (ψ : NativeUseBareTime v k Ref → ℂ) :
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) effect mask k h
      (nativeUseBarePlan v split tr π k h (le_of_eq hK) prior) ψ =
      ∑ b : UseDecodedRecord, if nativeUsePrefixAgreement k prior b then
        nativeUseBareFixedMass v split tr π b mask effect k h (le_of_eq hK) ψ else 0 := by
  induction h generalizing k prior with
  | zero =>
    have hk : k = 10 := by omega
    subst k
    change effect 10 ψ = ∑ b, if nativeUsePrefixAgreement 10 prior b then effect 10 ψ else 0
    have hPrefix (b : UseDecodedRecord) : nativeUsePrefixAgreement 10 prior b ↔ b = prior :=
      ⟨fun q => (nativeUsePrefixAgreement_terminal q).symm, fun q => by subst b; exact fun _ _ => rfl⟩
    simp only [hPrefix, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    let decode (w : cvqcPrivate9_Word v k) := nativeUseDecodeWord v π (nativeUseLayerGroup k) w
    let label (b : UseDecodedRecord) := nativeUseLabel b (nativeUseLayerGroup k)
    let child (b : UseDecodedRecord) (w : cvqcPrivate9_Word v k) :=
      nativeUseBareCorrectionAt v split tr b s *ᵥ
        (measuredWordSlice (w+mask k) *ᵥ (nativeUseBarePrepareAt v split tr π b s *ᵥ ψ))
    let term (b : UseDecodedRecord) (w : cvqcPrivate9_Word v k) :=
      nativeUseBareFixedMass v split tr π b mask effect (k+1) h (by omega) (child b w)
    have hDist (b : UseDecodedRecord) :
        (if nativeUsePrefixAgreement k prior b then
          nativeUseBareFixedMass v split tr π b mask effect k (h+1) (le_of_eq hK) ψ else 0) =
          ∑ w : cvqcPrivate9_Word v k, if nativeUsePrefixAgreement k prior b ∧ decode w = some (label b)
            then term b w else 0 := by
      rw [nativeUseBareFixedMass]
      change (if nativeUsePrefixAgreement k prior b then
          ∑ w : cvqcPrivate9_Word v k, if decode w = some (label b) then term b w else 0 else 0) = _
      by_cases hb : nativeUsePrefixAgreement k prior b <;> simp [hb]
    simp only [hDist]
    rw [Finset.sum_comm, cvqcPrivate9_planMass_succ]
    apply Finset.sum_congr rfl
    intro w _
    change (match decode w with
      | none => _
      | some a => _) = ∑ b : UseDecodedRecord,
        if nativeUsePrefixAgreement k prior b ∧ decode w = some (label b) then term b w else 0
    cases hd : decode w with
    | none => simp
    | some a =>
      let updated := nativeUseRecordUpdate prior s a
      let ψ' := nativeUseBareCorrectionAt v split tr updated s *ᵥ
        (measuredWordSlice (w+mask k) *ᵥ (nativeUseBarePrepareAt v split tr π prior s *ᵥ ψ))
      change nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseBareTime v j Ref) effect mask
        (k+1) h (nativeUseBarePlan v split tr π (k+1) h (by omega) updated) ψ' =
          ∑ b : UseDecodedRecord,
            if nativeUsePrefixAgreement k prior b ∧ some a = some (label b) then term b w else 0
      rw [ih (k+1) (by omega) updated ψ']
      apply Finset.sum_congr rfl
      intro b _
      have hPrefix : nativeUsePrefixAgreement (k+1) updated b ↔
          nativeUsePrefixAgreement k prior b ∧ some a = some (label b) := by
        exact (nativeUsePrefixAgreement_update_iff prior b s a).trans
          (and_congr Iff.rfl Option.some_inj.symm)
      by_cases hb : nativeUsePrefixAgreement (k+1) updated b
      · rw [if_pos hb, if_pos (hPrefix.mp hb)]
        have hP : nativeUseBarePrepareAt (Ref := Ref) v split tr π prior s =
            nativeUseBarePrepareAt v split tr π b s := by
          unfold nativeUseBarePrepareAt
          rw [nativeUseBarePrepare_usesPrefix (Ref := Ref) v split tr π prior b s (hPrefix.mp hb).1]
        have hF : nativeUseBareCorrectionAt (Ref := Ref) v split tr updated s =
            nativeUseBareCorrectionAt v split tr b s := by
          unfold nativeUseBareCorrectionAt
          rw [nativeUseBareFrame_usesPrefix (Ref := Ref) v split tr updated b s hb]
        have hψ : ψ' = child b w := by
          unfold ψ' child
          rw [hF,hP]
        exact congrArg _ hψ
      · rw [if_neg hb, if_neg (mt hPrefix.mpr hb)]

/-- The sum over every complete refinement of one original adaptive native
use is subnormalized for arbitrary physical masks and entangled input. -/
theorem nativeUseBareFixedMass_total_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ j, cvqcPrivate9_Word v j)
    (effect : ∀ j, (NativeUseBareTime v j Ref → ℂ) → ℝ) (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ)
    (ψ : NativeUseBareTime v 0 Ref → ℂ) :
    (∑ b : UseDecodedRecord, nativeUseBareFixedMass v split tr π b mask effect 0 10 (by decide) ψ) ≤
      nativePlainMass ψ := by
  let prior : UseDecodedRecord := default
  have h := nativeUseBarePlan_mass_eq_refinements v split tr π mask effect 0 10 (by decide) prior ψ
  have hTrivial (b : UseDecodedRecord) : nativeUsePrefixAgreement 0 prior b :=
    fun _ hj => False.elim (Nat.not_lt_zero _ hj)
  simp only [hTrivial, if_true] at h
  rw [← h]
  exact nativeUseBarePlan_mass_le v split tr π 0 10 (by decide) prior mask effect hEffect ψ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerSuffixFuture


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate10_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The complete actual physical under-pad suffix matches on-demand
preparation on all fourteen invocations, at any weight of the given
Fourier history and arbitrary entangled input. -/
theorem nativeUseLayerPlain_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, cvqcPrivate10_W v j) (k h : ℕ) (hK : k+h ≤ 14*10)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (hq : nativeUseLayerTapeFlipMatches v mask k h q)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y (nativeUseLayerFutureTensor v split tr b k ψ) =
      nativeUseLayerFutureTensor v split tr b (physicalReadPathEnd k h)
        (nativeUseLayerBareSuffix v split tr π raw b mask k h hK y ψ) := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : cvqcPrivate10_W v k := (y.1 : cvqcPrivate10_W v k) + mask k
    let τ := nativeUseLayerBareCorrection v split tr b j *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ ψ))
    have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π j b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos j.isLt
    obtain ⟨hr,ht⟩ := hq
    change loadedSuffixPlain m V U R A (k+1) h q.2 y.2
      (measuredWordSlice ((y.1 : cvqcPrivate10_W v k)+q.1.1) *ᵥ (U k *ᵥ nativeUseLayerFutureTensor v split tr b k ψ)) =
      nativeUseLayerFutureTensor v split tr b (physicalReadPathEnd (k+1) h)
        (nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) y.2 τ)
    rw [hr,hU]
    exact (congrArg (loadedSuffixPlain m V U R A (k+1) h q.2 y.2)
      (nativeUseLayerDecodedStep_futureTensor v split tr π b j ψ w)).trans
      (ih (k+1) (by omega) q.2 ht y.2 τ)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerTerminalMass


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private def cvqcPrivate11_emptyBank (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (h : s = Fin.last 10) : NativeUseResourceTail v split tr s (10-(s : ℕ)) := by
  subst s
  exact ()

private theorem cvqcPrivate11_emptyBank_unique (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (h : s = Fin.last 10) (x : NativeUseResourceTail v split tr s (10-(s : ℕ))) :
    x = cvqcPrivate11_emptyBank v split tr s h := by
  subst s
  cases x
  rfl

/-- The terminal full and reduced coordinate spaces agree exactly once
every unopened resource has been consumed. -/
def nativeUseLayerForgetFutureEquiv {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerRegister v split tr (14*10) Ref ≃ NativeUseLayerBareRegister v (14*10) Ref where
  toFun := nativeUseLayerForgetFuture v split tr (14*10)
  invFun x := (fun i => ((x.1 i).1,cvqcPrivate11_emptyBank v split tr _ (nativeUseLayerStage_terminal i),(x.1 i).2),x.2)
  left_inv x := by
    apply Prod.ext
    · funext i
      change ((x.1 i).1,cvqcPrivate11_emptyBank v split tr _ (nativeUseLayerStage_terminal i),(x.1 i).2.2) = x.1 i
      rw [← cvqcPrivate11_emptyBank_unique v split tr _ (nativeUseLayerStage_terminal i) (x.1 i).2.1]
    · rfl
  right_inv _ := rfl

/-- Removing the consumed bank preserves the original terminal branch
mass, including an arbitrary entangled reference. -/
theorem nativeUseLayerFutureTensor_finished_mass {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v (14*10) Ref → ℂ) :
    nativePlainMass (nativeUseLayerFutureTensor v split tr b (14*10) ψ) = nativePlainMass ψ := by
  rw [nativeUseLayerFutureTensor_finished]
  exact (nativeUseLayerForgetFutureEquiv (Ref := Ref) v split tr).sum_comp (fun a => ‖ψ a‖ ^ 2)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalSyndromeLiteralOperator


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary GardenHose
open scoped Matrix Classical

/-- The physical operator supported on the distinguished live triple,
with all 39 other packets and the arbitrary reference retained. -/
noncomputable def syndromeLiveOperator {Ref : Type*} {v : ℕ} (i : Fin 14)
    (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (D : RegisterBasis v 42 → Ref → ℂ)
    (a : RegisterBasis v 42) (r : Ref) : ℂ :=
  let E := syndromeCoordinateChart v i
  (M *ᵥ (fun y => D (E.symm (y,(E a).2)) r)) (E a).1

theorem syndromeLiveOperator_expand {Ref : Type*} {v : ℕ} (i : Fin 14)
    (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (D : RegisterBasis v 42 → Ref → ℂ) :
    syndromeLiveOperator i M D = ∑ j : FlatCoordinateFrame v, localPauliCoefficient v M j •
      syndromeLivePauli i (localPauliLabel v j) D := by
  funext a r
  let E := syndromeCoordinateChart v i
  unfold syndromeLiveOperator
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,syndromeLivePauli_chart]
  exact localPauliExpansion v M (fun y (s : SyndromeOffData v i × Ref) => D (E.symm (y,s.1)) s.2)
    (E a).1 ((E a).2,r)

private theorem cvqcPrivate12_syndromeReadProduct_sum_smul {Ref J : Type*} [Fintype J] {v : ℕ}
    (D : J → RegisterBasis v 42 → Ref → ℂ) (C : SyndromeRegisters (Report v → Unit → ℂ)) (c : J → ℂ) :
    syndromeReadProduct (∑ j, c j • D j) C = ∑ j, c j • syndromeReadProduct (D j) C := by
  funext a r
  simp only [syndromeReadProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

private theorem cvqcPrivate12_physicalSyndromeRead_sum_smul {Ref J : Type*} [Fintype J] {v : ℕ}
    (F : J → RegisterBasis v 78 → Ref → ℂ) (c : J → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    physicalSyndromeRead (∑ j, c j • F j) raw a r = ∑ j, c j * physicalSyndromeRead (F j) raw a r := by
  unfold physicalSyndromeRead
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  exact mul_left_comm _ _ _

/-- Actual original sequence of independent padded initialization,
literal extraction CNOTs, arbitrary fixed ciphertext Pauli on the
measured subsystem, and retention of the original raw reports. -/
noncomputable def literalSyndromeOperator {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (D : RegisterBasis v 42 → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (a : RegisterBasis v 42) (r : Ref) : ℂ :=
  physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher
    (appendSyndromeCipher π aux (applyRegisterPads π k (syndromeLiveOperator i M D))))) raw a r

/-- Exact physical amplitude expansion of the original padded
syndrome instrument on an arbitrary earlier local operator. -/
theorem literalSyndromeOperator_expand {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v))) (D : RegisterBasis v 42 → Ref → ℂ)
    (hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v))
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) (r : Ref) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let F (j : FlatCoordinateFrame v) :=
      extractedSyndromeAmplitude v π i (localPauliLabel v j) (syndromeReportKeys next) q raw •
        syndromeLivePauli i (localPauliLabel v j) D
    literalSyndromeOperator π i M k aux q D raw a r =
      applyRegisterPads π (syndromeDataKeys next) (∑ j, localPauliCoefficient v M j • F j) a r := by
  dsimp only
  let K := interleaveSyndromeKeys k aux
  let C := clearSyndromeAncillas v
  let D' (j : FlatCoordinateFrame v) := syndromeLivePauli i (localPauliLabel v j) D
  let c (j : FlatCoordinateFrame v) := localPauliCoefficient v M j
  let f (j : FlatCoordinateFrame v) := extractedSyndromeAmplitude v π i (localPauliLabel v j)
    (syndromeReportKeys (runSyndromeKeys K)) q raw
  unfold literalSyndromeOperator
  rw [appendSyndromeCipher_applyRegisterPads]
  change physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π K
    (syndromeReadProduct (syndromeLiveOperator i M D) C)))) raw a r =
    applyRegisterPads π (syndromeDataKeys (runSyndromeKeys K)) (∑ j, c j • (f j • D' j)) a r
  rw [syndromeLiveOperator_expand,cvqcPrivate12_syndromeReadProduct_sum_smul,applyRegisterPads_sum_smul,
    runSyndromeCipher_sum_smul,syndromeMeasuredFault_sum_smul,cvqcPrivate12_physicalSyndromeRead_sum_smul,
    applyRegisterPads_sum_smul]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  have h := physicalSyndromeRead_literalPauli π i (localPauliLabel v j) K q D hHonest raw a r
  dsimp only at h
  rw [syndromeCipherDataFault_product] at h
  rw [h]
  simp only [registerPads_explicit,Pi.smul_apply,smul_eq_mul]
  ring

/-- Clear physical encoding of the three source outer blocks, with
their common retained reference. -/
noncomputable def sourceClearSyndromeData {Ref : Type*} (v : ℕ) (ψ : Blocks Logical → Ref → ℂ) :
    RegisterBasis v 42 → Ref → ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun b r => encodeThree ψ (transversalBasis b) r)

/-- Exact accepted source amplitude after the literal original padded
syndrome circuit and measurement. The Pauli obtained from the accepted
syndrome is still under the actual surviving original key table. -/
theorem literalSyndromeOperator_reconstructed {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k aux))) raw)
    (a : RegisterBasis v 42) (r : Ref) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let D := sourceClearSyndromeData v ψ
    literalSyndromeOperator π i M k aux q D raw a r =
      oneBadCoefficient v i M Q * (referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
        applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i R D) a r) := by
  dsimp only
  let D := sourceClearSyndromeData v ψ
  let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
  let Q := unpermuteSyndromeFlips π q
  let R := reconstructedTriple i Q
  let keys := syndromeDataKeys next
  let kRaw := syndromeReportKeys next
  let a' (j : Fin 42) := rawZIndex π (keys j) (a j)
  let phase := ∏ j, sign ((keys j).z ⬝ᵥ (a j + (keys j).x))
  let E := syndromeCoordinateChart v i
  let φ (b : Qubits 42) (r : Ref) := encodeThree ψ (transversalBasis b) r
  let f := syndromeOtherEncoding v i φ
  have hLive (P : CoordinateFrame v) : syndromeLivePauli i P D a' r =
      coordinatePauli P (encodeTrapCoordinate v f) (E a').1 ((E a').2,r) := by
    rw [syndromeLivePauli_chart]
    apply congrFun (congrFun (congrArg (coordinatePauli P) ?_) (E a').1) ((E a').2,r)
    funext y u
    have h := encodeRegister_syndromeCoordinate v i φ (E.symm (y,u.1)) u.2
    dsimp only at h
    change D (E.symm (y,u.1)) u.2 = encodeTrapCoordinate v f (E (E.symm (y,u.1))).1 ((E (E.symm (y,u.1))).2,u.2) at h
    rwa [Equiv.apply_symm_apply,Prod.eta] at h
  have hHonest : runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v)) =
      syndromeReadProduct D (clearSyndromeAncillas v) := clearSyndromeReadProduct_honest v ψ
  rw [literalSyndromeOperator_expand π i M k aux q D hHonest raw a r]
  dsimp only
  simp only [registerPads_explicit,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change phase * (∑ j : FlatCoordinateFrame v, localPauliCoefficient v M j *
      (extractedSyndromeAmplitude v π i (localPauliLabel v j) kRaw q raw * syndromeLivePauli i (localPauliLabel v j) D a' r)) =
    oneBadCoefficient v i M Q * (referenceSyndromeAmplitude v π kRaw q raw * (phase * syndromeLivePauli i R D a' r))
  simp only [hLive,← mul_assoc]
  have hs := acceptedSyndromeOperator v π i kRaw q raw hAccept M f (E a').1 ((E a').2,r)
  dsimp only at hs
  rw [hs]
  unfold oneBadCoefficient
  dsimp only
  by_cases hc : compatibleSyndromes i R Q
  · have hh : compatibleSyndromes i (reconstructedTriple i (unpermuteSyndromeFlips π q)) (unpermuteSyndromeFlips π q) := hc
    rw [if_pos hh,if_pos hc]
    simp only [Q,R]
    ring
  · have hh : ¬ compatibleSyndromes i (reconstructedTriple i (unpermuteSyndromeFlips π q)) (unpermuteSyndromeFlips π q) := hc
    simp only [Q,R,if_neg hh,mul_zero,zero_mul]

/-- The complete original accepted syndrome density, through any
specified subsequent linear decoder, has exactly the physical
reconstructed Pauli under the original surviving key and its exact
squared branch coefficient. -/
theorem literalSyndromeOperator_reconstructed_density {Ref Out : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (k : RegisterKeys v 42) (aux q : SyndromeRegisters (Pad (Positions v)))
    (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k aux))) raw)
    (decoder : Matrix (RegisterBasis v 42 × Ref) (RegisterBasis v 42 × Ref) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let D := sourceClearSyndromeData v ψ
    let A (w : RegisterBasis v 42 × Ref) := literalSyndromeOperator π i M k aux q D raw w.1 w.2
    let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
      applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i R D) w.1 w.2
    decoder (Matrix.vecMulVec A (star A)) =
      (↑(‖oneBadCoefficient v i M Q‖ ^ 2) : ℂ) • decoder (Matrix.vecMulVec H (star H)) := by
  dsimp only
  rw [← map_smul]
  apply congrArg decoder
  ext a b
  let c := oneBadCoefficient v i M (unpermuteSyndromeFlips π q)
  let next := runSyndromeKeys (interleaveSyndromeKeys k aux)
  let R := reconstructedTriple i (unpermuteSyndromeFlips π q)
  let H (w : RegisterBasis v 42 × Ref) := referenceSyndromeAmplitude v π (syndromeReportKeys next) q raw *
    applyRegisterPads π (syndromeDataKeys next) (syndromeLivePauli i R (sourceClearSyndromeData v ψ)) w.1 w.2
  change literalSyndromeOperator π i M k aux q (sourceClearSyndromeData v ψ) raw a.1 a.2 *
    star (literalSyndromeOperator π i M k aux q (sourceClearSyndromeData v ψ) raw b.1 b.2) = (↑(‖c‖^2) : ℂ) * (H a * star (H b))
  have h (w : RegisterBasis v 42 × Ref) :
      literalSyndromeOperator π i M k aux q (sourceClearSyndromeData v ψ) raw w.1 w.2 = c * H w :=
    literalSyndromeOperator_reconstructed π i M k aux q ψ raw hAccept w.1 w.2
  rw [h a,h b,star_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj c,← Complex.star_def]
  ring

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeBareBranchMatrix


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev cvqcPrivate13_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The accepted words for a fixed complete refinement of one native
invocation. The word is the actual unshifted word of the private decoder. -/
noncomputable def nativeUseBareAccept (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (k : ℕ) (_ : cvqcPrivate13_W v k) : Finset (cvqcPrivate13_W v k) :=
  Finset.univ.filter (fun w => nativeUseDecodeWord v π (nativeUseLayerGroup k) w =
    some (nativeUseLabel b (nativeUseLayerGroup k)))

/-- Chronological compatible words of one invocation, with each native
read retaining its own width and exact strict decoder fiber. -/
abbrev NativeUseBareBranchWords (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (k h : ℕ) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (fun _ => 0) (nativeUseBareAccept v π b) k h

/-- The matrix of one fixed accepted native invocation trajectory,
retaining all working, retired and arbitrary reference coordinates. -/
noncomputable def nativeUseBareBranchMatrix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ k, cvqcPrivate13_W v k) :
    (k h : ℕ) → k+h ≤ 10 → NativeUseBareBranchWords v π b k h →
    Matrix (NativeUseBareTime v (physicalReadPathEnd k h) Ref) (NativeUseBareTime v k Ref) ℂ
  | k, 0, _, _ => (1 : Matrix (NativeUseBareTime v k Ref) (NativeUseBareTime v k Ref) ℂ)
  | k, h+1, hk, y =>
    let j : Fin 10 := ⟨k,by omega⟩
    let P := nativeUseBarePrepareAt (Ref := Ref) v split tr π b j
    let F := nativeUseBareCorrectionAt (Ref := Ref) v split tr b j
    let R := measuredWordSlice (A := NativeUseBareTime v (k+1) Ref) ((y.1 : cvqcPrivate13_W v k)+mask k)
    nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) y.2 * (F * (R * P))

/-- The explicit matrix rows reproduce the exact adaptive under-pad
instrument, with no extra normalization of any accepted branch. -/
theorem nativeUseBareBranchMatrix_sum_effect {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ k, cvqcPrivate13_W v k)
    (effect : ∀ k, (NativeUseBareTime v k Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+h ≤ 10) (ψ : NativeUseBareTime v k Ref → ℂ) :
    (∑ y : NativeUseBareBranchWords v π b k h,
      effect (physicalReadPathEnd k h) (nativeUseBareBranchMatrix v split tr π b mask k h hK y *ᵥ ψ)) =
      nativeUseBareFixedMass v split tr π b mask effect k h hK ψ := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, effect k ((1 : Matrix (NativeUseBareTime v k Ref) _ ℂ) *ᵥ ψ)) = effect k ψ
    simp
  | succ h ih =>
    let j : Fin 10 := ⟨k,by omega⟩
    let Y := ↥(nativeUseBareAccept v π b k 0)
    let Z := NativeUseBareBranchWords v π b (k+1) h
    let ψ' (w : cvqcPrivate13_W v k) := nativeUseBareCorrectionAt v split tr b j *ᵥ
      (measuredWordSlice (w+mask k) *ᵥ (nativeUseBarePrepareAt v split tr π b j *ᵥ ψ))
    let value (p : Y × Z) := effect (physicalReadPathEnd (k+1) h)
      (nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) p.2 *ᵥ ψ' p.1)
    have hApply (p : Y × Z) :
        effect (physicalReadPathEnd k (h+1))
          (nativeUseBareBranchMatrix v split tr π b mask k (h+1) hK p *ᵥ ψ) = value p := by
      unfold nativeUseBareBranchMatrix value ψ'
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      rfl
    change (∑ p : Y × Z, effect (physicalReadPathEnd k (h+1))
      (nativeUseBareBranchMatrix v split tr π b mask k (h+1) hK p *ᵥ ψ)) = _
    simp only [hApply]
    rw [Fintype.sum_prod_type]
    have hTail (w : Y) : (∑ y : Z, value (w,y)) =
        nativeUseBareFixedMass v split tr π b mask effect (k+1) h (by omega) (ψ' w) :=
      ih (k+1) (by omega) (ψ' w)
    simp only [hTail]
    let term (w : cvqcPrivate13_W v k) := nativeUseBareFixedMass v split tr π b mask effect (k+1) h (by omega) (ψ' w)
    change (∑ w : ↥(nativeUseBareAccept v π b k 0), term w.val) = _
    rw [Finset.sum_coe_sort (nativeUseBareAccept v π b k 0) term]
    unfold nativeUseBareAccept
    rw [Finset.sum_filter, nativeUseBareFixedMass]

/-- Sum of actual accepted branch weights at fixed physical flip masks.
The flagged input and any original reference are completely arbitrary. -/
theorem nativeUseBareBranchMatrix_total_mass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ k, cvqcPrivate13_W v k) (ψ : NativeUseBareTime v 0 Ref → ℂ) :
    (∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
      nativePlainMass (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ ψ)) ≤
      nativePlainMass ψ := by
  simp only [nativeUseBareBranchMatrix_sum_effect (effect := fun _ => nativePlainMass)]
  exact nativeUseBareFixedMass_total_le v split tr π mask (fun _ => nativePlainMass) (fun _ _ => le_rfl) ψ

private theorem cvqcPrivate13_nativePlainMass_dotProduct {A : Type*} [Fintype A] (x : A → ℂ) :
    star x ⬝ᵥ x = (nativePlainMass x : ℂ) := by
  rw [nativePlainMass,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (x i) * x i = _
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem finiteKraus_le_of_mass {A B J : Type*} [Fintype A] [Fintype B] [Fintype J] [DecidableEq A]
    (K : J → Matrix B A ℂ) (h : ∀ x, (∑ j, nativePlainMass (K j *ᵥ x)) ≤ nativePlainMass x) :
    (∑ j, (K j)ᴴ * K j) ≤ 1 := by
  apply Matrix.le_iff.mpr
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (1 - ∑ j, (K j)ᴴ * K j)ᴴ = _
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  · intro x
    have hj (j : J) : star x ⬝ᵥ (((K j)ᴴ * K j) *ᵥ x) = (nativePlainMass (K j *ᵥ x) : ℂ) := by
      rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,cvqcPrivate13_nativePlainMass_dotProduct]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Matrix.sum_mulVec,dotProduct_sum,
      cvqcPrivate13_nativePlainMass_dotProduct]
    simp only [hj,← Complex.ofReal_sum,← Complex.ofReal_sub]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (h x))

/-- The complete family of the exact accepted matrices is a
trace-nonincreasing instrument for every fixed physical shift table. -/
theorem nativeUseBareBranchMatrix_kraus {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ k, cvqcPrivate13_W v k) :
    let J := (b : UseDecodedRecord) × NativeUseBareBranchWords v π b 0 10
    let K (z : J) := nativeUseBareBranchMatrix (Ref := Ref) v split tr π z.1 mask 0 10 (by decide) z.2
    (∑ j : J, (K j)ᴴ * K j) ≤ 1 := by
  dsimp only
  apply finiteKraus_le_of_mass
  intro x
  rw [Fintype.sum_sigma]
  exact nativeUseBareBranchMatrix_total_mass_le v split tr π mask x

end QSampVerif.CCZInjection

end


