-- Prove2me | Definitions.hex_41.hex_b4.Def_CVQC_CCZ_1e1a013635
-- name    : CVQC_CCZ_1e1a013635
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:55:49.31914+00:00
-- url     : https://prove2.me/theorems/41b4031d-8b4e-5ecd-9240-8b8bb18f1c19
-- title:
--   CCZ Native Bare Branch Spectators
-- statement:
--   - **CCZ Native Bare Branch Spectators.** Reindex a natural clock cut to its finite original CCZ address.
--   - **CCZ Native Original Resource Input Pad.** The originally prepared resource at one native use group, with exactly the original physical keys on each supplied endpoint.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeBareBranchSpectators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBareBranchSpectators.lean), [Lem_QSampVerif_CCZNativeOriginalResourceInputPad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalResourceInputPad.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBareBranchSpectators.lean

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

import Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_67.hex_73.Def_CVQC_QuantumCircuits_0e2eed3029
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeBareBranchSpectators


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate1_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private theorem cvqcPrivate1_bareStageCast_reference {R : Type*} (v : ℕ) {a b : Fin 11}
    (e : a = b) (x : NativeUseBareRegister v a R) :
    ((Equiv.cast (congrArg (fun i => NativeUseBareRegister v i R) e)) x).2.2 = x.2.2 := by
  cases e
  rfl

private theorem cvqcPrivate1_bareStageCast_mapReference {R S : Type*} (v : ℕ) {a b : Fin 11}
    (e : a = b) (project : R → S) (x : NativeUseBareRegister v a R) :
    nativeUseBareMapRef v b project ((Equiv.cast (congrArg (fun i => NativeUseBareRegister v i R) e)) x) =
      (Equiv.cast (congrArg (fun i => NativeUseBareRegister v i S) e)) (nativeUseBareMapRef v a project x) := by
  cases e
  rfl

/-- Reindex a natural clock cut to its finite original CCZ address. -/
theorem nativeUseBareStepAt_reindexed {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) (w : cvqcPrivate1_W v s)
    (ψ : NativeUseBareTime v s R → ℂ) (x : NativeUseBareTime v (s.val+1) R) :
    let before : nativeUseBareStage s = s.castSucc := Fin.ext (min_eq_left s.isLt.le)
    let after : nativeUseBareStage (s.val+1) = s.succ := Fin.ext (min_eq_left s.isLt)
    let E := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before)
    let F := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) after)
    (nativeUseBareCorrectionAt v split tr b s *ᵥ (measuredWordSlice w *ᵥ
      (nativeUseBarePrepareAt v split tr π b s *ᵥ ψ))) x =
      ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
        (nativeUseBarePrepare v split tr π b s *ᵥ (ψ ∘ E.symm)))) (F x) := by
  intro before after E F
  let P := nativeUseBarePrepare (Ref := R) v split tr π b s
  let M := (nativeUseBareFrame (Ref := R) v split tr b s)ᴴ
  change ((M.submatrix F F) *ᵥ (measuredWordSlice w *ᵥ (P.submatrix ((Equiv.refl _).prodCongr F) E *ᵥ ψ))) x = _
  rw [Matrix.submatrix_mulVec_equiv]
  have h :
      (measuredWordSlice w *ᵥ (P.submatrix ((Equiv.refl _).prodCongr F) E *ᵥ ψ)) ∘ F.symm =
        measuredWordSlice w *ᵥ (P *ᵥ (ψ ∘ E.symm)) := by
    funext y
    rw [Function.comp_apply,nativeMeasuredWordSlice_mulVec,nativeMeasuredWordSlice_mulVec,Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_symm_apply]
  rw [Function.comp_apply,h]

private theorem cvqcPrivate1_nativeUseBareStepAt_mulRef {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (project : R → S) (f : R → ℂ) (φ : NativeUseBareTime v s S → ℂ) (w : cvqcPrivate1_W v s)
    (x : NativeUseBareTime v (s.val+1) R) :
    let ψ (z : NativeUseBareTime v s R) := f z.2.2 * φ (nativeUseBareMapRef v (nativeUseBareStage s) project z)
    (nativeUseBareCorrectionAt v split tr b s *ᵥ (measuredWordSlice w *ᵥ
      (nativeUseBarePrepareAt v split tr π b s *ᵥ ψ))) x =
      f x.2.2 * (nativeUseBareCorrectionAt v split tr b s *ᵥ (measuredWordSlice w *ᵥ
        (nativeUseBarePrepareAt v split tr π b s *ᵥ φ)))
          (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x) := by
  intro ψ
  let before : nativeUseBareStage s = s.castSucc := Fin.ext (min_eq_left s.isLt.le)
  let after : nativeUseBareStage (s.val+1) = s.succ := Fin.ext (min_eq_left s.isLt)
  let ER := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before)
  let ES := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t S) before)
  let FR := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) after)
  let FS := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t S) after)
  have hIn : ψ ∘ ER.symm = fun (y : NativeUseBareRegister v s.castSucc R) =>
      f y.2.2 * (φ ∘ ES.symm) (nativeUseBareMapRef v s.castSucc project y) := by
    funext y
    change f ((Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before.symm)) y).2.2 *
      φ (nativeUseBareMapRef v (nativeUseBareStage s) project
        ((Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before.symm)) y)) = _
    rw [cvqcPrivate1_bareStageCast_reference _ before.symm,cvqcPrivate1_bareStageCast_mapReference _ before.symm]
    rfl
  have hLeft := nativeUseBareStepAt_reindexed v split tr π b s w ψ x
  have hRight := nativeUseBareStepAt_reindexed v split tr π b s w φ (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x)
  change _ = ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
    (nativeUseBarePrepare v split tr π b s *ᵥ (ψ ∘ ER.symm)))) (FR x) at hLeft
  change _ = ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
    (nativeUseBarePrepare v split tr π b s *ᵥ (φ ∘ ES.symm))))
      (FS (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x)) at hRight
  rw [hLeft,hRight,hIn,nativeUseBareDecoded_mulRef]
  have hRef : (FR x).2.2 = x.2.2 := cvqcPrivate1_bareStageCast_reference v after x
  have hMap : nativeUseBareMapRef v s.succ project (FR x) =
      FS (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x) :=
    cvqcPrivate1_bareStageCast_mapReference v after project x
  rw [hRef,hMap]

/-- An entire strict on-demand CCZ branch preserves the original
spectator factors and acts only on the reduced live amplitude. -/
theorem nativeUseBareBranchMatrix_mulRef {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ k, cvqcPrivate1_W v k)
    (k h : ℕ) (hK : k+h ≤ 10) (y : NativeUseBareBranchWords v π b k h)
    (project : R → S) (f : R → ℂ) (φ : NativeUseBareTime v k S → ℂ) :
    let lift (j : ℕ) (a : NativeUseBareTime v j S → ℂ) (x : NativeUseBareTime v j R) :=
      f x.2.2 * a (nativeUseBareMapRef v (nativeUseBareStage j) project x)
    nativeUseBareBranchMatrix v split tr π b mask k h hK y *ᵥ lift k φ =
      lift (physicalReadPathEnd k h) (nativeUseBareBranchMatrix v split tr π b mask k h hK y *ᵥ φ) := by
  intro lift
  induction h generalizing k with
  | zero =>
    change (1 : Matrix (NativeUseBareTime v k R) _ ℂ) *ᵥ lift k φ =
      lift k ((1 : Matrix (NativeUseBareTime v k S) _ ℂ) *ᵥ φ)
    simp only [Matrix.one_mulVec]
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    let shifted : cvqcPrivate1_W v k := (y.1 : cvqcPrivate1_W v k)+mask k
    let rowR := nativeUseBareCorrectionAt v split tr b s *ᵥ
      (measuredWordSlice shifted *ᵥ (nativeUseBarePrepareAt v split tr π b s *ᵥ lift k φ))
    let rowS := nativeUseBareCorrectionAt v split tr b s *ᵥ
      (measuredWordSlice shifted *ᵥ (nativeUseBarePrepareAt v split tr π b s *ᵥ φ))
    have hRow : rowR = lift (k+1) rowS :=
      funext (cvqcPrivate1_nativeUseBareStepAt_mulRef v split tr π b s project f φ shifted)
    simp only [nativeUseBareBranchMatrix,← Matrix.mulVec_mulVec]
    change nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) y.2 *ᵥ rowR =
      lift (physicalReadPathEnd (k+1) h)
        (nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) y.2 *ᵥ rowS)
    rw [hRow]
    exact ih (k+1) (by omega) y.2 rowS

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalResourceInputPad


set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation TriorthogonalCCZ
open scoped Classical Matrix Kronecker

private theorem cvqcPrivate2_packetPairPad_hadamardResource (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) :
    (packetPairPadMatrix v π p q *ᵥ (fun x =>
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2)) (a,b) =
      encryptedHadamardResource v π p q a b := by
  simp only [packetPairPadMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [encryptedHadamardResource,encryptPair,rawZIndex,Equiv.coe_refl,Function.comp_id,
    zero_dotProduct,add_zero,PauliBinary.sign_zero,one_mul]
  rfl

private theorem cvqcPrivate2_indexedCipherColumn_tensorPad {v : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (q : J → Pad (Positions v))
    (ψ : (I ⊕ J → Bool) → ℂ) (x : I → Report v) (y : J → Report v) :
    let E := Equiv.sumArrowEquivProdArrow I J (Report v)
    let φ := indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    ((packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q) *ᵥ (φ ∘ E.symm)) (x,y) =
      indexedCipherColumn π (Sum.elim p q) ψ (Sum.elim x y) := by
  intro E φ
  let k := Sum.elim p q
  let Q := packetBankPadMatrix π k
  have hQ : Q.submatrix E.symm E.symm = packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q :=
    packetBankPadMatrix_tensor (I := I) (J := J) π k
  have h := congrFun (Matrix.submatrix_mulVec_equiv Q (φ ∘ E.symm) E.symm E.symm) (x,y)
  have hφ : (φ ∘ E.symm) ∘ E = φ := by
    funext z
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  change (Q.submatrix E.symm E.symm *ᵥ (φ ∘ E.symm)) (x,y) =
    (Q *ᵥ ((φ ∘ E.symm) ∘ E)) (E.symm (x,y)) at h
  rw [hQ,hφ] at h
  refine h.trans ?_
  unfold Q
  rw [packetBankPadMatrix_mulVec,indexedCipherColumn_removePads]
  rfl

private theorem cvqcPrivate2_packetBankPad_controlledResource {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v)) (out : RegisterKeys v 4) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v) (b : RegisterBasis v 4) :
    let I := BellResourceSite (controlledInputSites split tr)
    let k (j : I) := packetData p q j.1
    let C := controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c
    ((packetBankPadMatrix π k ⊗ₖ packetBankPadMatrix π out) *ᵥ (fun x => C x.1 x.2)) (a,b) =
      controlledResourceCipher split tr π p q out c a b := by
  intro I k C
  let E := Equiv.sumArrowEquivProdArrow I (Fin 4) (Report v)
  let φ := indexedCipherColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩) (cnotResourcePlain split tr c)
  have hφ : (fun x : (I → Report v) × RegisterBasis v 4 => C x.1 x.2) = φ ∘ E.symm := by
    funext x
    have h := controlledResourceCipher_indexed split tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c x.1 x.2
    have hk : (Sum.elim (packetData (fun _ : Fin 8 => (⟨0,0⟩ : Pad (Positions v)))
        (fun _ => ⟨0,0⟩) ∘ (Subtype.val : I → Fin 8 × Bool)) (fun _ : Fin 4 => ⟨0,0⟩)) = fun _ => ⟨0,0⟩ := by
      funext j
      rcases j with j | j
      · rcases j with ⟨⟨i,s⟩,hj⟩
        cases s <;> rfl
      · rfl
    rw [hk] at h
    exact h
  rw [hφ]
  exact (cvqcPrivate2_indexedCipherColumn_tensorPad π k out (cnotResourcePlain split tr c) a b).trans
    (controlledResourceCipher_indexed split tr π p q out c a b).symm

/-- The originally prepared resource at one native use group, with
exactly the original physical keys on each supplied endpoint. -/
noncomputable def nativeUseOriginalCipherResource (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) : (g : NativeUseGroup) → g.resources v split tr → ℂ
  | .hadamard h, x => encryptedHadamardResource v π (originalNativeUseAux p |>.1 h)
      (originalNativeUseKeys p (useHadamardEndpoint h)) x.1 x.2
  | .controlled g, x =>
    let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 g)
      (originalNativeUseKeys p) (![0,0,1] g) (![1,2,2] g)
    controlledResourceCipher split tr π q.1 q.2 (fun j => originalNativeUseKeys p (useControlledEndpoint g j))
      (useDecodedBit b.2.2 g) x.1 x.2
  | .direct _, _ => 1

/-- Padding the canonical clear loaded resource gives exactly its
original individually padded H pair or selected CNOT bank. -/
theorem nativeUseResourcePadMatrix_mulVec_clear (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) (g : NativeUseGroup) :
    nativeUseResourcePadMatrix v split tr π p g *ᵥ nativeUseClearResource v split tr b g =
      nativeUseOriginalCipherResource v split tr π p b g := by
  funext x
  cases g with
  | hadamard h =>
    exact cvqcPrivate2_packetPairPad_hadamardResource v π (originalNativeUseAux p |>.1 h)
      (originalNativeUseKeys p (useHadamardEndpoint h)) x.1 x.2
  | controlled g =>
    let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 g)
      (originalNativeUseKeys p) (![0,0,1] g) (![1,2,2] g)
    exact cvqcPrivate2_packetBankPad_controlledResource split tr π q.1 q.2
      (fun j => originalNativeUseKeys p (useControlledEndpoint g j)) (useDecodedBit b.2.2 g) x.1 x.2
  | direct r =>
    simp only [nativeUseResourcePadMatrix.eq_3,nativeUseClearResource.eq_3,
      nativeUseOriginalCipherResource.eq_3,Matrix.one_mulVec]

/-- The product of still-unopened original native resources when each
original endpoint carries its own original physical frame. -/
noncomputable def nativeUseOriginalCipherResourceTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) :
    (s h : ℕ) → NativeUseResourceTail v split tr s h → ℂ
  | _, 0, _ => 1
  | s, h+1, x => nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup s) x.1 *
    nativeUseOriginalCipherResourceTail v split tr π p b (s+1) h x.2

/-- A tensor matrix acts separately on a product of two local columns. -/
theorem tensorColumn_mulVec {A B : Type*} [Fintype A] [Fintype B]
    (F : Matrix A A ℂ) (G : Matrix B B ℂ) (a : A → ℂ) (b : B → ℂ) (x : A) (y : B) :
    ((F ⊗ₖ G) *ᵥ (fun z => a z.1 * b z.2)) (x,y) = (F *ᵥ a) x * (G *ᵥ b) y := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

/-- Pad the full originally loaded resource suffix without touching the
working operands. Each scheduled original group uses its own endpoint keys. -/
theorem nativeUseResourceTailPadMatrix_mulVec_clear (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) (s h : ℕ) :
    nativeUseResourceTailPadMatrix v split tr π p s h *ᵥ nativeUseClearResourceTail v split tr b s h =
      nativeUseOriginalCipherResourceTail v split tr π p b s h := by
  induction h generalizing s with
  | zero =>
    rw [nativeUseResourceTailPadMatrix.eq_1,Matrix.one_mulVec]
    rfl
  | succ h ih =>
    funext x
    let F := nativeUseResourcePadMatrix v split tr π p (nativeUseLayerGroup s)
    let G := nativeUseResourceTailPadMatrix v split tr π p (s+1) h
    let a := nativeUseClearResource v split tr b (nativeUseLayerGroup s)
    let g := nativeUseClearResourceTail v split tr b (s+1) h
    change ((F ⊗ₖ G) *ᵥ (fun z => a z.1 * g z.2)) (x.1,x.2) = _
    refine (tensorColumn_mulVec F G a g x.1 x.2).trans ?_
    change (nativeUseResourcePadMatrix v split tr π p (nativeUseLayerGroup s) *ᵥ a) x.1 *
      (G *ᵥ g) x.2 = _
    have hHead := nativeUseResourcePadMatrix_mulVec_clear v split tr π p b (nativeUseLayerGroup s)
    have hTail := ih (s+1)
    change (F *ᵥ a) x.1 * (G *ᵥ g) x.2 = _
    exact congrArg₂ (· * ·) (congrFun hHead x.1) (congrFun hTail x.2)

end QSampVerif.CCZInjection

end


