-- Prove2me | Definitions.hex_9e.hex_91.Def_CVQC_GraphState_457624d97f
-- name    : CVQC_GraphState_457624d97f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:45:07.647134+00:00
-- url     : https://prove2.me/theorems/9e91fa55-c66c-58b9-a9ac-7b638d6a5a7c
-- title:
--   MBQC Original Roster Pads
-- statement:
--   - **MBQC Original Roster Pads.** The original copy's actual live graph vertices at a global cut.
--   - **MBQC Original Copy Raw History.** Exact chronological finite choices on the original graph clocks.
--   - **MBQC Original Roster Intervals.** The original first graph clock for a complete preparation copy.
--   - **MBQC Original Roster Step.** The exact original key coordinate focus before a global graph step.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalRosterPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterPads.lean), [Lem_QSampVerif_NativeMBQCOriginalCopyRawHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyRawHistory.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterIntervals](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterIntervals.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterStep.lean), [Lem_QSampVerif_NativeMBQCOriginalControllerStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalControllerStep.lean), [Lem_QSampVerif_NativeMBQCOriginalDowngradeTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalDowngradeTransport.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterCutData](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterCutData.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterPads.lean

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

import Definitions.hex_f8.hex_da.Def_CVQC_GraphState_9bcf070723
import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d
import Definitions.hex_b8.hex_cc.Def_CVQC_GraphState_c29a996ab2
import Definitions.hex_6e.hex_5c.Def_CVQC_StatePreparation_1cf1d0a1de
import Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd
import Definitions.hex_cb.hex_1d.Def_CVQC_GraphState_6b7063d1db
import Definitions.hex_ae.hex_40.Def_CVQC_GraphState_638aee9bad


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPads


set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

/-- The original copy's actual live graph vertices at a global cut. -/
abbrev MBQCOriginalRosterVertex (plans : List MBQCCopyPlan) (k : ℕ) (j : Fin plans.length) :=
  MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns
    ((brickworkEdges plans[j].shape.rows plans[j].shape.columns).take (mbqcOriginalCopyProgress plans k j))

/-- All the retained native copy keys, on exactly the original joint
live chart that still includes earlier and later copies. -/
abbrev MBQCOriginalRosterKeys (plans : List MBQCCopyPlan) (k : ℕ) :=
  ∀ j : Fin plans.length, MBQCOriginalRosterVertex plans k j → Key

private noncomputable def cvqcPrivate1_rosterPad {J S : Type*} [Fintype J] (V : J → Type*) [∀ j, Fintype (V j)]
    (key : ∀ j, V j → Key) (aux : Matrix S S ℂ) :
    Matrix ((∀ j, V j → Bool) × S) ((∀ j, V j → Bool) × S) ℂ :=
  Matrix.of fun u v => (∏ j, ∏ z : V j, padXT (key j z).1 (key j z).2 (u.1 j z) (v.1 j z)) * aux u.2 v.2

/-- The real encrypted graph pad matrix on the whole original roster. -/
noncomputable def mbqcOriginalRosterPadBank {plans : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ :=
  cvqcPrivate1_rosterPad (MBQCOriginalRosterVertex plans k) key aux

/-- The original physical pad on the unaddressed copies and reference. -/
noncomputable def mbqcOriginalRosterRestPad {plans : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (i : Fin plans.length) (key : ∀ j : {j : Fin plans.length // j ≠ i}, MBQCOriginalRosterVertex plans k j.val → Key)
    (aux : Matrix S S ℂ) : Matrix (MBQCOriginalRosterRest plans S k i) (MBQCOriginalRosterRest plans S k i) ℂ :=
  cvqcPrivate1_rosterPad (fun j : {j : Fin plans.length // j ≠ i} => MBQCOriginalRosterVertex plans k j.val) key aux

/-- Focusing the addressed original copy preserves all other pad
coordinates and composes with an arbitrary auxiliary pad matrix. -/
theorem mbqcOriginalRosterPadBank_focus {plans : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (i : Fin plans.length) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let E := mbqcOriginalRosterFocus plans S k i
    mbqcOriginalRosterPadBank key aux =
      (mbqcOriginalPadBank (key i) (mbqcOriginalRosterRestPad i (fun j => key j.val) aux)).submatrix E E := by
  intro E
  ext ⟨x,s⟩ ⟨y,t⟩
  change (∏ j, ∏ z : MBQCOriginalRosterVertex plans k j, padXT (key j z).1 (key j z).2 (x j z) (y j z)) * aux s t =
    (∏ z : MBQCOriginalRosterVertex plans k i, padXT (key i z).1 (key i z).2 (x i z) (y i z)) *
      ((∏ j : {j : Fin plans.length // j ≠ i}, ∏ z : MBQCOriginalRosterVertex plans k j.val,
        padXT (key j.val z).1 (key j.val z).2 (x j.val z) (y j.val z)) * aux s t)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,mul_assoc]

private theorem cvqcPrivate1_focusedPad_progress {J S : Type*} [Fintype J]
    (V : ℕ → Type) [∀ t, Fintype (V t)] (R : J → ℕ → Type) [∀ j t, Fintype (R j t)]
    {a b : ℕ} {p q : J → ℕ} (ha : a = b) (hp : ∀ j, p j = q j)
    (key : V a → Key) (rest : ∀ j, R j (p j) → Key) (aux : Matrix S S ℂ) :
    let E := (Equiv.cast (congrArg (fun t => V t → Bool) ha)).prodCongr
      ((Equiv.piCongrRight (fun j => Equiv.cast (congrArg (fun t => R j t → Bool) (hp j)))).prodCongr (Equiv.refl S))
    let nextKey := fun i => key ((Equiv.cast (congrArg V ha)).symm i)
    let nextRest := fun j i => rest j ((Equiv.cast (congrArg (R j) (hp j))).symm i)
    mbqcOriginalPadBank key (cvqcPrivate1_rosterPad (fun j => R j (p j)) rest aux) =
      (mbqcOriginalPadBank nextKey (cvqcPrivate1_rosterPad (fun j => R j (q j)) nextRest aux)).submatrix E E := by
  subst b
  have h := funext hp
  subst q
  rfl

private abbrev cvqcPrivate1_CopyVertex (plans : List MBQCCopyPlan) (i : Fin plans.length) (s : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take s)

/-- Focus any actual active-copy chart while identifying idle physical
vertices with their already fixed reference clock. -/
noncomputable def mbqcOriginalRosterFocusAtProgress (plans : List MBQCCopyPlan) (S : Type*)
    {k ref offset : ℕ} (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val) :
    MBQCOriginalRosterBasis plans S k ≃
      MBQCOriginalCopyBasis plans[i].shape.rows plans[i].shape.columns (MBQCOriginalRosterRest plans S ref i) offset :=
  (mbqcOriginalRosterFocus plans S k i).trans
    ((Equiv.cast (congrArg (fun t => cvqcPrivate1_CopyVertex plans i t → Bool) h)).prodCongr
      ((Equiv.piCongrRight (fun j => Equiv.cast (congrArg (fun t => cvqcPrivate1_CopyVertex plans j.val t → Bool) (hRest j)))).prodCongr
        (Equiv.refl S)))

/-- The same physical active-copy focus transports its verifier key
coordinates and the unchanged idle roster keys. -/
noncomputable def mbqcOriginalRosterFocusKeys (plans : List MBQCCopyPlan) {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val) :
    MBQCOriginalRosterKeys plans k ≃ (cvqcPrivate1_CopyVertex plans i offset → Key) ×
      (∀ j : {j : Fin plans.length // j ≠ i}, MBQCOriginalRosterVertex plans ref j.val → Key) :=
  (Equiv.piSplitAt i _).trans
    ((Equiv.arrowCongr (Equiv.cast (congrArg (cvqcPrivate1_CopyVertex plans i) h)) (Equiv.refl Key)).prodCongr
      (Equiv.piCongrRight (fun j => Equiv.arrowCongr
        (Equiv.cast (congrArg (cvqcPrivate1_CopyVertex plans j.val) (hRest j))) (Equiv.refl Key))))

/-- The physical pads transported through the active-copy chart are
exactly its active pads tensor the original idle-copy and reference pads. -/
theorem mbqcOriginalRosterPadBank_focus_progress {plans : List MBQCCopyPlan} {S : Type*} {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val)
    (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let E := mbqcOriginalRosterFocusAtProgress plans S i h hRest
    let focused := mbqcOriginalRosterFocusKeys plans i h hRest key
    mbqcOriginalRosterPadBank key aux =
      (mbqcOriginalPadBank focused.1 (mbqcOriginalRosterRestPad i focused.2 aux)).submatrix E E := by
  intro E focused
  rw [mbqcOriginalRosterPadBank_focus i key aux]
  have hp := cvqcPrivate1_focusedPad_progress (cvqcPrivate1_CopyVertex plans i) (fun j : {j : Fin plans.length // j ≠ i} => cvqcPrivate1_CopyVertex plans j.val)
    h hRest (key i) (fun j => key j.val) aux
  change mbqcOriginalPadBank (key i) (mbqcOriginalRosterRestPad i (fun j => key j.val) aux) = _ at hp
  rw [hp,Matrix.submatrix_submatrix]
  rfl

private theorem cvqcPrivate1_rosterPad_reindex_sigma {J S : Type*} [Fintype J] (V W : J → Type*)
    [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
    (row : ∀ j, V j ≃ W j) (key : ∀ j, V j → Key) (aux : Matrix S S ℂ) :
    let E := (((Equiv.piCongrRight (fun j => Equiv.arrowCongr (row j) (Equiv.refl Bool))).trans
      (Equiv.piCurry (fun j (_ : W j) => Bool)).symm).prodCongr (Equiv.refl S))
    let p := fun w : Σ j, W j => key w.1 ((row w.1).symm w.2)
    cvqcPrivate1_rosterPad V key aux = (mbqcOriginalPadBank p aux).submatrix E E := by
  intro E p
  ext ⟨x,s⟩ ⟨y,t⟩
  let term (j : J) (z : V j) := padXT (key j z).1 (key j z).2 (x j z) (y j z)
  change ((∏ j, ∏ z : V j, term j z) * aux s t) = (∏ w : Σ j, W j, term w.1 ((row w.1).symm w.2)) * aux s t
  rw [Fintype.prod_sigma]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact ((row j).symm.prod_comp (term j)).symm

/-- Reindex each original graph copy by its own row equivalence, then
read all rows of the same joint pad bank on their disjoint union. -/
theorem mbqcOriginalRosterPadBank_reindex {plans : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (W : Fin plans.length → Type*) [∀ j, Fintype (W j)]
    (row : ∀ j, MBQCOriginalRosterVertex plans k j ≃ W j) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let E := (((Equiv.piCongrRight (fun j => Equiv.arrowCongr (row j) (Equiv.refl Bool))).trans
      (Equiv.piCurry (fun j (_ : W j) => Bool)).symm).prodCongr (Equiv.refl S))
    let p := fun w : Σ j, W j => key w.1 ((row w.1).symm w.2)
    mbqcOriginalRosterPadBank key aux = (mbqcOriginalPadBank p aux).submatrix E E :=
  cvqcPrivate1_rosterPad_reindex_sigma (MBQCOriginalRosterVertex plans k) W row key aux

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyRawHistory


set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate2_Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key
private abbrev cvqcPrivate2_Angle := mbqcOriginalCopyPublicAngle
private abbrev cvqcPrivate2_Mask := mbqcOriginalCopyFreshMask

/-- Exact chronological finite choices on the original graph clocks. -/
def MBQCOriginalCopyChoices (D : ℕ → Type) : (k h : ℕ) → Type
  | _,0 => Unit
  | k,h+1 => D k × MBQCOriginalCopyChoices D (k+1) h

noncomputable instance mbqcOriginalCopyChoices_fintype (D : ℕ → Type) [∀ i, Fintype (D i)] :
    (k h : ℕ) → Fintype (MBQCOriginalCopyChoices D k h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | k,h+1 => @instFintypeProd (D k) (MBQCOriginalCopyChoices D (k+1) h) inferInstance
      (mbqcOriginalCopyChoices_fintype D (k+1) h)

private noncomputable def cvqcPrivate2_mbqcOriginalDefaultAngle (rows cols k : ℕ) : cvqcPrivate2_Angle rows cols k := by
  unfold cvqcPrivate2_Angle mbqcOriginalCopyPublicAngle
  split
  · exact 0
  · exact ()

/-- Project a finite actual public angle tape to its chronological
instruction family. Outside its window the value is unused. -/
noncomputable def mbqcOriginalCopyAngles (rows cols : ℕ) : (k h : ℕ) →
    MBQCOriginalCopyChoices (cvqcPrivate2_Angle rows cols) k h → ∀ j, cvqcPrivate2_Angle rows cols j
  | _,0,_,j => cvqcPrivate2_mbqcOriginalDefaultAngle rows cols j
  | k,h+1,(a,tail),j => if he : k = j then he ▸ a else mbqcOriginalCopyAngles rows cols (k+1) h tail j

/-- Join a native first cut and its complete future tape reindexing. -/
def nativeMBQCKeyTapeCons {A B M N F G J P Q : Type} (e : (A × M) ≃ B × F × P) (f : (B × N) ≃ G × J × Q) :
    (A × M × N) ≃ G × (F × J) × (P × Q) :=
  { toFun := fun (x,m,n) => let b := e (x,m); let g := f (b.1,n); (g.1,(b.2.1,g.2.1),(b.2.2,g.2.2))
    invFun := fun (g,(a,j),(p,q)) => let b := f.symm (g,j,q); let x := e.symm (b.1,a,p); (x.1,x.2,b.2)
    left_inv := by
      rintro ⟨x,m,n⟩
      dsimp only
      rw [f.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      rintro ⟨g,⟨a,j⟩,p,q⟩
      dsimp only
      rw [e.apply_symm_apply,f.apply_symm_apply] }

/-- With every complete original raw reply fixed, all original initial
keys and fresh masks are in bijection with the terminal keys, public
angle tape and consumed measured Pauli pads. -/
noncomputable def mbqcOriginalCopyFixedRawKeyTape {n rows cols : ℕ} (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length) (ed : ℕ) (he : ed ≤ (brickworkEdges rows cols).length) :
    (k h : ℕ) → k+h = ed →
      (cvqcPrivate2_Keys rows cols k × MBQCOriginalCopyChoices (cvqcPrivate2_Mask rows cols) k h) ≃
        cvqcPrivate2_Keys rows cols ed × MBQCOriginalCopyChoices (cvqcPrivate2_Angle rows cols) k h ×
          FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h
  | k,0,hk =>
    let _ : Unique (Unit × Unit) := uniqueOfSubsingleton ((),())
    (Equiv.cast (congrArg (cvqcPrivate2_Keys rows cols) (show k = ed from hk))).prodCongr (Equiv.ofUnique Unit (Unit × Unit))
  | k,h+1,hk => nativeMBQCKeyTapeCons (mbqcOriginalCopyFixedRawKeyStep (by omega) cap mode (step k) (raw k))
      (mbqcOriginalCopyFixedRawKeyTape cap mode step raw ed he (k+1) h (by omega))

private theorem cvqcPrivate2_deferredKeys_eqAngles {n rows cols : ℕ} (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (ang ang' : ∀ j, cvqcPrivate2_Angle rows cols j) (finish : ∀ j, cvqcPrivate2_Keys rows cols j) (k h : ℕ)
    (eqAng : ∀ j, k ≤ j → j < k+h → ang j = ang' j)
    (tape : FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h) :
    mbqcOriginalCopyDeferredKeys rows cols cap mode step raw ang finish k h tape =
      mbqcOriginalCopyDeferredKeys rows cols cap mode step raw ang' finish k h tape := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨p,t⟩ := tape
    rw [mbqcOriginalCopyDeferredKeys,mbqcOriginalCopyDeferredKeys,eqAng k (by omega) (by omega)]
    rw [ih (k+1) (fun j hj hj' => eqAng j (by omega) (by omega)) t]

/-- Reconstructing the first live keys from the finite original tape
is exactly the backwards evaluator with the same final key table. -/
theorem mbqcOriginalCopyFixedRawKeyTape_inverse {n rows cols : ℕ} (cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length) (ed : ℕ) (he : ed ≤ (brickworkEdges rows cols).length)
    (k h : ℕ) (hk : k+h = ed) (finish : ∀ j, cvqcPrivate2_Keys rows cols j)
    (ang : MBQCOriginalCopyChoices (cvqcPrivate2_Angle rows cols) k h)
    (pad : FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h) :
    ((mbqcOriginalCopyFixedRawKeyTape cap mode step raw ed he k h hk).symm (finish ed,ang,pad)).1 =
      mbqcOriginalCopyDeferredKeys rows cols cap mode step raw (mbqcOriginalCopyAngles rows cols k h ang) finish k h pad := by
  induction h generalizing k with
  | zero =>
    have hk' : k = ed := hk
    subst ed
    rfl
  | succ h ih =>
    obtain ⟨a,ang⟩ := ang
    obtain ⟨p,pad⟩ := pad
    let r := mbqcOriginalCopyFixedRawKeyTape cap mode step raw ed he (k+1) h (by omega)
    let s := mbqcOriginalCopyFixedRawKeyStep (show k < (brickworkEdges rows cols).length by omega) cap mode (step k) (raw k)
    let angles := mbqcOriginalCopyAngles rows cols k (h+1) (a,ang)
    change (s.symm ((r.symm (finish ed,ang,pad)).1,a,p)).1 = _
    have hA : angles k = a := by simp only [angles,mbqcOriginalCopyAngles,dif_pos (show k = k from rfl)]
    have hStep := mbqcOriginalCopyFixedRawKeyStep_inverse (show k < (brickworkEdges rows cols).length by omega)
      cap mode angles (step k) (raw k) (r.symm (finish ed,ang,pad)).1 p
    rw [hA] at hStep
    rw [hStep,ih (k+1) (by omega) ang pad]
    have hTail : mbqcOriginalCopyDeferredKeys rows cols cap mode step raw
        (mbqcOriginalCopyAngles rows cols (k+1) h ang) finish (k+1) h pad =
        mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish (k+1) h pad := by
      apply cvqcPrivate2_deferredKeys_eqAngles
      intro j hJ _
      simp only [angles,mbqcOriginalCopyAngles,dif_neg (show k ≠ j by omega)]
    rw [hTail]
    change _ = (mbqcOriginalCopyInverseKeyStep rows cols mode k (angles k) p
      (mbqcOriginalCopyProjectedRaw rows cols cap k (step k) (raw k)+p.1)
      (mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angles finish (k+1) h pad)).1
    rw [hA]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterIntervals


set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The original first graph clock for a complete preparation copy. -/
def mbqcOriginalCopyEdgeStart (plans : List MBQCCopyPlan) (i : Fin plans.length) : ℕ :=
  ((mbqcOriginalEdgeSizes plans).take i.val).sum

private theorem cvqcPrivate3_sumTake_mono (xs : List ℕ) {a b : ℕ} (h : a ≤ b) : (xs.take a).sum ≤ (xs.take b).sum := by
  have he : (xs.take b).take a = xs.take a := by rw [List.take_take,Nat.min_eq_left h]
  have hs := congrArg List.sum (List.take_append_drop a (xs.take b))
  rw [List.sum_append,he] at hs
  omega

private theorem cvqcPrivate3_prefix_succ (plans : List MBQCCopyPlan) (i : Fin plans.length) :
    ((mbqcOriginalEdgeSizes plans).take (i.val+1)).sum = mbqcOriginalCopyEdgeStart plans i +
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length := by
  have hi : i.val < (mbqcOriginalEdgeSizes plans).length := by simp [mbqcOriginalEdgeSizes]
  unfold mbqcOriginalCopyEdgeStart
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton,mbqcOriginalEdgeSizes_at]

/-- Within the actual original copy interval, the public relative and
global graph coordinates identify the same active copy and address. -/
theorem mbqcCopyAtRound_in_interval (sizes : List ℕ) (i : Fin sizes.length) (r : ℕ) (hr : r < sizes[i]) :
    mbqcCopyAtRound sizes ((sizes.take i.val).sum+r) = (i.val,r) := by
  induction sizes with
  | nil => exact Fin.elim0 i
  | cons n ns ih =>
    refine Fin.cases ?_ (fun j => ?_) i hr
    · intro h
      change r < n at h
      simp [mbqcCopyAtRound,h]
    · intro h
      change r < ns[j] at h
      have hStart : ¬ n+(ns.take j.val).sum+r < n := by omega
      have hOffset : n+(ns.take j.val).sum+r-n = (ns.take j.val).sum+r := by omega
      simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,mbqcCopyAtRound,if_neg hStart,hOffset,ih j h]

theorem mbqcOriginalRosterCopyInterval_active (plans : List MBQCCopyPlan) (i : Fin plans.length) (r : ℕ)
    (hr : r < (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length) :
    mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) (mbqcOriginalCopyEdgeStart plans i+r) = (i.val,r) := by
  have hi : i.val < (mbqcOriginalEdgeSizes plans).length := by simp [mbqcOriginalEdgeSizes]
  let j : Fin (mbqcOriginalEdgeSizes plans).length := ⟨i.val,hi⟩
  have h : r < (mbqcOriginalEdgeSizes plans)[j] := by
    change r < (mbqcOriginalEdgeSizes plans)[i.val]
    rwa [mbqcOriginalEdgeSizes_at]
  exact mbqcCopyAtRound_in_interval (mbqcOriginalEdgeSizes plans) j r h

theorem mbqcOriginalRosterCopyInterval_current (plans : List MBQCCopyPlan) (i : Fin plans.length) (r : ℕ)
    (hr : r ≤ (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length) :
    mbqcOriginalCopyProgress plans (mbqcOriginalCopyEdgeStart plans i+r) i = r := by
  unfold mbqcOriginalCopyProgress mbqcOriginalCopyEdgeStart
  rw [Nat.add_sub_cancel_left,Nat.min_eq_right hr]

/-- Every other copy's original plaintext, ciphertext and pad
coordinates are the same throughout the active copy's window. -/
theorem mbqcOriginalRosterCopyInterval_away (plans : List MBQCCopyPlan) (i j : Fin plans.length) (hne : j ≠ i) (r : ℕ)
    (hr : r ≤ (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length) :
    mbqcOriginalCopyProgress plans (mbqcOriginalCopyEdgeStart plans i+r) j =
      mbqcOriginalCopyProgress plans (mbqcOriginalCopyEdgeStart plans i) j := by
  have hd : j.val ≠ i.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hd with h | h
  · have hNext := cvqcPrivate3_sumTake_mono (mbqcOriginalEdgeSizes plans) (Nat.succ_le_of_lt h)
    rw [cvqcPrivate3_prefix_succ] at hNext
    change mbqcOriginalCopyEdgeStart plans j + _ ≤ mbqcOriginalCopyEdgeStart plans i at hNext
    simp only [mbqcOriginalCopyProgress,mbqcOriginalCopyEdgeStart] at hNext ⊢
    exact (Nat.min_eq_left (by omega)).trans (Nat.min_eq_left (by omega)).symm
  · have hNext := cvqcPrivate3_sumTake_mono (mbqcOriginalEdgeSizes plans) (Nat.succ_le_of_lt h)
    rw [cvqcPrivate3_prefix_succ] at hNext
    change mbqcOriginalCopyEdgeStart plans i + _ ≤ mbqcOriginalCopyEdgeStart plans j at hNext
    simp only [mbqcOriginalCopyProgress,mbqcOriginalCopyEdgeStart] at hNext ⊢
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega)]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterStep


set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate4_localTurn (plans : List MBQCCopyPlan) (k : ℕ) :=
  (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The exact original key coordinate focus before a global graph step. -/
noncomputable def mbqcOriginalRosterEdgeKeysBefore (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) :=
  mbqcOriginalRosterFocusKeys plans (k := k) (ref := k) (offset := cvqcPrivate4_localTurn plans k)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl)

/-- The exact coordinate focus after the graph step, using the same
unchanged idle roster as before the step. -/
noncomputable def mbqcOriginalRosterEdgeKeysAfter (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) :=
  mbqcOriginalRosterFocusKeys plans (k := k+1) (ref := k) (offset := cvqcPrivate4_localTurn plans k+1)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property)

theorem mbqcOriginalRosterEdgeBefore_pad {plans : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let i := mbqcOriginalEdgeCopy plans hk
    let E := mbqcOriginalRosterEdgeBefore plans S hk
    let p := mbqcOriginalRosterEdgeKeysBefore plans hk key
    mbqcOriginalRosterPadBank key aux = (mbqcOriginalPadBank p.1 (mbqcOriginalRosterRestPad i p.2 aux)).submatrix E E := by
  exact mbqcOriginalRosterPadBank_focus_progress (plans := plans) (k := k) (ref := k) (offset := cvqcPrivate4_localTurn plans k)
    (mbqcOriginalEdgeCopy plans hk)
    (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl) key aux

theorem mbqcOriginalRosterEdgeAfter_pad {plans : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (key : MBQCOriginalRosterKeys plans (k+1)) (aux : Matrix S S ℂ) :
    let i := mbqcOriginalEdgeCopy plans hk
    let E := mbqcOriginalRosterEdgeAfter plans S hk
    let p := mbqcOriginalRosterEdgeKeysAfter plans hk key
    mbqcOriginalRosterPadBank key aux = (mbqcOriginalPadBank p.1 (mbqcOriginalRosterRestPad i p.2 aux)).submatrix E E := by
  exact mbqcOriginalRosterPadBank_focus_progress (plans := plans) (k := k+1) (ref := k) (offset := cvqcPrivate4_localTurn plans k+1)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property) key aux

private theorem cvqcPrivate4_pad_focus_mulVec {A B O : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (D : Matrix B B ℂ) (G : Matrix O A ℂ) (u : A → ℂ) :
    G *ᵥ ((D.submatrix e e) *ᵥ u) = (G.submatrix id e.symm) *ᵥ (D *ᵥ (u ∘ e.symm)) := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← mbqcPad_mul_reindex e G D,Matrix.submatrix_mulVec_equiv]
  have hu : (u ∘ e.symm) ∘ e = u := funext fun i => congrArg u (e.symm_apply_apply i)
  rw [Equiv.symm_symm,hu,Function.comp_id]

private theorem cvqcPrivate4_pad_unfocus_mulVec {A B O : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (D : Matrix B B ℂ) (G : Matrix O B ℂ) (u : B → ℂ) :
    (G.submatrix id e) *ᵥ ((D.submatrix e e) *ᵥ (u ∘ e)) = G *ᵥ (D *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, Matrix.submatrix_mul_equiv, Matrix.submatrix_mulVec_equiv]
  have hu : (u ∘ e) ∘ e.symm = u := funext fun i => congrArg u (e.apply_symm_apply i)
  rw [hu,Function.comp_id,Matrix.mulVec_mulVec]

/-- At an arbitrary original global graph step, the complete native raw
response has the exact Pauli/clear expansion on the joint live roster.
The incoming and outgoing charts contain all other copy keys unchanged. -/
theorem nativeMBQCOriginalRosterStep_average {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : ℕ → ℕ → MBQCHorizontalMode)
    (angles : ∀ j, mbqcOriginalCopyPublicAngle plans[mbqcOriginalEdgeCopy plans hk].shape.rows
      plans[mbqcOriginalEdgeCopy plans hk].shape.columns j)
    (s : RoundStep n) (raw : Qubits s.outW.length) (next : MBQCOriginalRosterKeys plans (k+1)) (aux : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) (ψ : MBQCOriginalRosterBasis plans S k → ℂ) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := cvqcPrivate4_localTurn plans k
    let rows := plans[i].shape.rows
    let cols := plans[i].shape.columns
    let R := MBQCOriginalRosterRest plans S k i
    let _ : Fintype R := Fintype.ofFinite _
    let E := mbqcOriginalRosterEdgeBefore plans S hk
    let F := mbqcOriginalRosterEdgeAfter plans S hk
    let word := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols r)
    let msg := mbqcOriginalCopyPublicMessage rows cols angles r
    let select := mbqcOriginalCopyProjectedRaw rows cols cap r s
    let accept := mbqcOriginalCopyAccept rows cols mode r
    let sur := mbqcOriginalRosterEdgeKeysAfter plans hk next
    let old (p : word × word) := (mbqcOriginalRosterEdgeKeysBefore plans hk).symm
      ((mbqcOriginalCopyInverseKeyStep rows cols mode r (angles r) p (select raw+p.1) sur.1).1,sur.2)
    let cipher (q : word × word) :=
      (mbqcOriginalCopyCipherAdvance rows cols R cap angles r s raw (G.submatrix id E.symm) q).submatrix id F
    let plain (q : word × word) (d : word) := mbqcOriginalCopyPlainAdvance rows cols R mode r (ψ ∘ E.symm) q d ∘ F
    (Fintype.card (word × word) : ℂ)⁻¹ • (∑ p : word × word, if select raw+p.1 ∈ accept then
      amplitudeDensity (answerOperator s msg raw *ᵥ (G *ᵥ (mbqcOriginalRosterPadBank (old p) aux *ᵥ ψ))) else 0) =
    ∑ q : word × word, ∑ d ∈ accept,
      amplitudeDensity (cipher q *ᵥ (mbqcOriginalRosterPadBank next aux *ᵥ plain q d)) := by
  intro i r rows cols R _ E F word msg select accept sur old cipher plain
  let idle := mbqcOriginalRosterRestPad i sur.2 aux
  let oldCopy (p : word × word) := (mbqcOriginalCopyInverseKeyStep rows cols mode r (angles r) p (select raw+p.1) sur.1).1
  have hOld (p : word × word) : mbqcOriginalRosterPadBank (old p) aux =
      (mbqcOriginalPadBank (oldCopy p) idle).submatrix E E := by
    have he := mbqcOriginalRosterEdgeBefore_pad hk (old p) aux
    change mbqcOriginalRosterPadBank (old p) aux = _ at he
    simpa only [old,oldCopy,idle,Equiv.apply_symm_apply] using he
  have hNext : mbqcOriginalRosterPadBank next aux =
      (mbqcOriginalPadBank sur.1 idle).submatrix F F := mbqcOriginalRosterEdgeAfter_pad hk next aux
  let G' := G.submatrix id E.symm
  let ψ' := ψ ∘ E.symm
  let Gnext := mbqcOriginalCopyCipherAdvance rows cols R cap angles r s raw G'
  let clear := mbqcOriginalCopyPlainAdvance rows cols R mode r ψ'
  have hInput (p : word × word) : G *ᵥ (mbqcOriginalRosterPadBank (old p) aux *ᵥ ψ) =
      G' *ᵥ (mbqcOriginalPadBank (oldCopy p) idle *ᵥ ψ') := by
    rw [hOld p]
    exact cvqcPrivate4_pad_focus_mulVec E _ G ψ
  have hOutput (q : word × word) (d : word) : cipher q *ᵥ (mbqcOriginalRosterPadBank next aux *ᵥ plain q d) =
      Gnext q *ᵥ (mbqcOriginalPadBank sur.1 idle *ᵥ clear q d) := by
    rw [hNext]
    exact cvqcPrivate4_pad_unfocus_mulVec F _ (Gnext q) (clear q d)
  simp only [hInput,hOutput]
  exact nativeMBQCOriginalCopyStep_average cap (mbqcOriginalEdgeCopy_at plans hk) mode angles s raw sur.1 idle
    G' ψ'

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalControllerStep


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord

namespace MBQCCopyLayout

/-- The actual original verifier consumes the first clipped bit of any
native raw word. The full reply may have any length and is retained. -/
theorem originalHorizontal_raw {width : ℕ} (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (past : Transcript) (row c : ℕ)
    (msg : Str) (raw : Qubits width)
    (hTime : past.length = L.firstRound+brickworkHorizontalRound L.rows row c) :
    (L.replay choice keys mask V x (past++[(msg,List.ofFn raw)])).report row c = nativeMBQCClippedFirst (V.msgBound x) raw := by
  change (((past++[(msg,List.ofFn raw)]).getD (L.firstRound+brickworkHorizontalRound L.rows row c) ([],[])).2.take
    (V.msgBound x)).getD 0 false = _
  rw [← hTime,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

private theorem cvqcPrivate5_originalHorizontal_report_earlier {width : ℕ} (L : MBQCCopyLayout) (choice : MBQCCopyChoice)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (past : Transcript) (row c : ℕ)
    (msg : Str) (raw : Qubits width)
    (hEarlier : L.firstRound+brickworkHorizontalRound L.rows row c < past.length) :
    (L.replay choice keys mask V x (past++[(msg,List.ofFn raw)])).report row c =
      (L.replay choice keys mask V x past).report row c := by
  let index := L.firstRound+brickworkHorizontalRound L.rows row c
  have hRecord : (past++[(msg,List.ofFn raw)]).getD index ([],[]) = past.getD index ([],[]) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hEarlier]
  exact congrArg (fun r : Str × Str => (r.2.take (V.msgBound x)).getD 0 false) hRecord

/-- The command, predecessor key and successor update of one original
horizontal round agree at any complete native reply, including short
and empty replies. No earlier live row uses that reply. -/
theorem originalHorizontal_liveStep {width : ℕ} (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (past : Transcript) (row c : ℕ) (hr : row < L.rows)
    (raw : Qubits width) (hTime : past.length = L.firstRound+brickworkHorizontalRound L.rows row c) :
    let B := L.replay choice keys mask V x past
    let mode := choice.mode row c
    let left := B.horizontalKey row c
    let right := B.initial row (c+1)
    let m := B.mask row c
    let msg := List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right m))
    let C := L.replay choice keys mask V x (past++[(msg,List.ofFn raw)])
    let result := mbqcHorizontalResult mode left right m (nativeMBQCClippedFirst (V.msgBound x) raw)
    (C.horizontalKey row c,C.report row c) = (left,nativeMBQCClippedFirst (V.msgBound x) raw) ∧
    C.enteringKey row (c+1) = result.1 ∧
    (∀ r < L.rows, C.liveColumnKey c (row+1) r = (Function.update (B.liveColumnKey c row) row result.1) r) := by
  intro B mode left right m msg C result
  let full := past++[(msg,List.ofFn raw)]
  have hTake : full.take past.length = past := List.take_append_length
  have hPast (r : ℕ) (hR : r < L.rows) (j : ℕ) (hj : j < c) :
      L.firstRound+brickworkHorizontalRound L.rows r j < past.length := by
    rw [hTime]
    have hRound := brickworkHorizontalRound_before hR hj
    unfold brickworkHorizontalRound at *
    omega
  have hKey (r : ℕ) (hR : r < L.rows) : C.horizontalKey r c = B.horizontalKey r c := by
    have h := L.horizontalKey_take choice keys mask V x full past.length r c hR hPast
    rw [hTake] at h
    exact h.symm
  have hRaw : C.report row c = nativeMBQCClippedFirst (V.msgBound x) raw :=
    L.originalHorizontal_raw choice keys mask V x past row c msg raw hTime
  have hKeep : C.enteringKey row (c+1) = result.1 := by
    rw [MBQCCopyReplay.enteringKey_horizontal, hKey row hr,hRaw]
    rfl
  refine ⟨Prod.ext (hKey row hr) hRaw,hKeep,?_⟩
  intro r hR
  by_cases he : r = row
  · subst r
    rw [Function.update_self,MBQCCopyReplay.liveColumnKey,if_pos (Nat.lt_succ_self row),hKeep]
  · rw [Function.update_of_ne he]
    rcases lt_or_gt_of_ne he with hEarlier | hLater
    · have hAt : L.firstRound+brickworkHorizontalRound L.rows r c < past.length := by
        rw [hTime]
        unfold brickworkHorizontalRound
        omega
      have hSame : C.report r c = B.report r c :=
        L.cvqcPrivate5_originalHorizontal_report_earlier choice keys mask V x past r c msg raw hAt
      rw [MBQCCopyReplay.liveColumnKey, if_pos (by omega : r < row+1),
        MBQCCopyReplay.liveColumnKey,if_pos hEarlier,
        MBQCCopyReplay.enteringKey_horizontal,MBQCCopyReplay.enteringKey_horizontal,hKey r hR,hSame]
      rfl
    · rw [MBQCCopyReplay.liveColumnKey,if_neg (by omega : ¬ r < row+1),
        MBQCCopyReplay.liveColumnKey,if_neg (by omega : ¬ r < row),hKey r hR]

end MBQCCopyLayout

namespace HNTest.RSPMBQCSharedReplay

/-- The retained controller sends the raw horizontal opening at the
literal scheduled copy address for arbitrary earlier prover replies. -/
theorem retainedNext_horizontal_at (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (row c : ℕ)
    (hTime : tr.length < mbqcPlanEdgeRounds plans)
    (i : Fin (dimensions plans).length) (offset : ℕ)
    (hSlot : mbqcCopyAtRound ((mbqcVerifierCopies 0 0 0 plans).map MBQCVerifierCopy.rounds) tr.length = (i.val,offset))
    (hEdge : (brickworkEdges (copy plans 0 i).layout.rows (copy plans 0 i).layout.columns)[offset]? =
      some (.horizontal row c)) :
    let B := replay plans 0 keys mask V x tr i
    retainedNext plans keys mask V x tr = List.ofFn (phaseBits
      (mbqcHorizontalInstruction (B.choice.mode row c) (B.horizontalKey row c) (B.initial row (c+1)) (B.mask row c))) := by
  intro B
  have hi : i.val < (mbqcVerifierCopies 0 0 0 plans).length := by
    simpa only [mbqcVerifierCopies_length,dimensions,List.length_map] using i.isLt
  have hCopy (fallback : MBQCVerifierCopy) : (mbqcVerifierCopies 0 0 0 plans).getD i.val fallback = copy plans 0 i :=
    List.getD_eq_getElem _ _ hi
  unfold retainedNext
  rw [if_pos hTime,hSlot]
  simp only [hCopy,List.getD_eq_getElem?_getD,hEdge,Option.getD_some,MBQCCopyReplay.edgeMessage]
  rfl

end HNTest.RSPMBQCSharedReplay

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalDowngradeTransport


set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate6_Key := MBQCPadWord.Key
private abbrev cvqcPrivate6_At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- The output Pauli key is represented in the original X/T scheme by
an exponent of zero or four on the converted row. -/
def mbqcOriginalDowngradePad (p : cvqcPrivate6_Key) : cvqcPrivate6_Key :=
  (p.1,4*((downgradePhase p.1 p.2).val : ZMod 8))

theorem mbqcOriginalDowngradePad_matrix (p : cvqcPrivate6_Key) :
    padXT (mbqcOriginalDowngradePad p).1 (mbqcOriginalDowngradePad p).2 =
      pauliX ^ p.1.val * pauliZ ^ (downgradePhase p.1 p.2).val := by
  let z := downgradePhase p.1 p.2
  have hz : z.val < 2 := z.isLt
  have h01 : z.val = 0 ∨ z.val = 1 := by omega
  change pauliX ^ p.1.val * gateT ^ ((4*(z.val : ZMod 8)).val) =
    pauliX ^ p.1.val * pauliZ ^ z.val
  rcases h01 with h | h
  · simp only [h,Nat.cast_zero,mul_zero,ZMod.val_zero,pow_zero]
  · have h4 : ((4*(1 : ZMod 8)) : ZMod 8).val = 4 := by decide
    rw [h,Nat.cast_one,h4,gateT_pow_four_eq_pauliZ,pow_one]

/-- Replace exactly one original terminal pad by its actual downgraded
binary key. Other original graph and reference registers are untouched. -/
noncomputable def mbqcOriginalTerminalUpdatedKeys {rows cols : ℕ}
    (k : ℕ) (hCols : 0 < cols) (row : Fin rows) (key : cvqcPrivate6_At rows cols k → cvqcPrivate6_Key) :
    cvqcPrivate6_At rows cols k → cvqcPrivate6_Key :=
  let j := mbqcOriginalTerminalEndpoint k hCols row
  Function.update key j (mbqcOriginalDowngradePad (key j))

private theorem cvqcPrivate6_terminalReplay_of_chart {D R O : Type*} [Fintype D] [Fintype R]
    (e : D ≃ Bool × R) (p : cvqcPrivate6_Key) (rest : Matrix R R ℂ) (G H : Matrix O D ℂ) (ρ : Matrix D D ℂ) :
    let τ := downgradeCommand p.1 p.2
    let U := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
    let A := U.submatrix e e
    let old := (padXT p.1 p.2 ⊗ₖ rest).submatrix e e
    let new := ((pauliX ^ p.1.val * pauliZ ^ (downgradePhase p.1 p.2).val) ⊗ₖ rest).submatrix e e
    (G * old) * ρ * (H * old)ᴴ = (G * A * new) * ρ * (H * A * new)ᴴ := by
  intro τ U A old new
  rw [← mbqcCross_reindex e (G * old),← mbqcCross_reindex e (G * A * new)]
  simp only [U,A,old,new,mbqcPad_mul_reindex]
  exact nativeMBQCDowngrade_replay_cross (G.submatrix id e.symm) (H.submatrix id e.symm)
    (ρ.submatrix e.symm e.symm) p rest

/-- The exact original terminal command can be absorbed into an
arbitrary physical cross term. Its pad update gives the native binary
key on the original surviving row and leaves the plaintext unchanged. -/
theorem nativeMBQCOriginalTerminal_replay_cross {rows cols : ℕ} {S O : Type*} [Fintype S] [DecidableEq S]
    (k : ℕ) (hCols : 0 < cols) (row : Fin rows) (key : cvqcPrivate6_At rows cols k → cvqcPrivate6_Key) (aux : Matrix S S ℂ)
    (G H : Matrix O (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ρ : Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ) :
    let j := mbqcOriginalTerminalEndpoint k hCols row
    let τ := downgradeCommand (key j).1 (key j).2
    let A := mbqcOriginalTerminalPlacedUndo k hCols row S τ
    let old := mbqcOriginalPadBank key aux
    let new := mbqcOriginalPadBank (mbqcOriginalTerminalUpdatedKeys k hCols row key) aux
    (G * old) * ρ * (H * old)ᴴ = (G * A * new) * ρ * (H * A * new)ᴴ := by
  intro j τ A old new
  let R := ({v : cvqcPrivate6_At rows cols k // v ≠ j} → Bool) × S
  let _ : Fintype R := Fintype.ofFinite _
  let _ : DecidableEq R := Classical.decEq R
  let E := ((Equiv.funSplitAt j Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)
  let p := key j
  let q := mbqcOriginalTerminalUpdatedKeys k hCols row key
  let rest : Matrix R R ℂ := mbqcOriginalPadBank (fun v => key v.val) aux
  let U := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
  let oldLocal := padXT p.1 p.2 ⊗ₖ rest
  let newLocal := (pauliX ^ p.1.val * pauliZ ^ (downgradePhase p.1 p.2).val) ⊗ₖ rest
  have hOld : old = oldLocal.submatrix E E := mbqcOriginalPadBank_focus j key aux
  have hNew : new = newLocal.submatrix E E := by
    have hAt : q j = mbqcOriginalDowngradePad p := by
      change Function.update key j (mbqcOriginalDowngradePad p) j = mbqcOriginalDowngradePad p
      rw [Function.update_self]
    have hRest : (fun v : {x : cvqcPrivate6_At rows cols k // x ≠ j} => q v.val) = fun v => key v.val := by
      funext v
      change Function.update key j (mbqcOriginalDowngradePad p) v.val = key v.val
      rw [Function.update_of_ne v.property]
    have h := mbqcOriginalPadBank_focus j q aux
    dsimp only at h
    change new = (padXT (q j).1 (q j).2 ⊗ₖ mbqcOriginalPadBank (fun v => q v.val) aux).submatrix E E at h
    rw [hAt,hRest,mbqcOriginalDowngradePad_matrix] at h
    exact h
  have hU : A = U.submatrix E E := by
    ext i j'
    by_cases he : (E i).2 = (E j').2 <;> simp only [A,mbqcOriginalTerminalPlacedUndo,U,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,he,if_true,if_false,E,j]
  rw [hOld,hNew,hU]
  exact cvqcPrivate6_terminalReplay_of_chart E p rest G H ρ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCutData


set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

/-- The native data carried at one original preparation graph cut. The
key coordinates and the two matrix sides share the actual roster. -/
structure MBQCOriginalRosterCut {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) (s : RoundStep n) where
  width : ℕ
  Angle : Type
  Mask : Type
  angleFinite : Fintype Angle
  maskFinite : Fintype Mask
  keys : (a : Qubits s.outW.length) →
    (MBQCOriginalRosterKeys plans k × Mask) ≃
      MBQCOriginalRosterKeys plans (k+1) × Angle × (NativeMeasuredWord width × NativeMeasuredWord width)
  message : Angle → Str
  select : Qubits s.outW.length → NativeMeasuredWord width
  accept : Finset (NativeMeasuredWord width)
  cipher : Qubits s.outW.length → Angle → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ →
    NativeMeasuredWord width × NativeMeasuredWord width → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S (k+1)) ℂ
  clear : (MBQCOriginalRosterBasis plans S k → ℂ) → NativeMeasuredWord width × NativeMeasuredWord width →
    NativeMeasuredWord width → MBQCOriginalRosterBasis plans S (k+1) → ℂ

/-- The local accepted density equality for this original roster cut. -/
def MBQCOriginalRosterCut.HasAverage {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S]
    {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s) : Prop :=
  let word := NativeMeasuredWord D.width
  ∀ (raw : Qubits s.outW.length) (aux : Matrix S S ℂ) (next : MBQCOriginalRosterKeys plans (k+1))
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ) (ψ : MBQCOriginalRosterBasis plans S k → ℂ)
    (angle : D.Angle),
  (Fintype.card (word × word) : ℂ)⁻¹ • (∑ p : word × word, if D.select raw + p.1 ∈ D.accept then
    amplitudeDensity (answerOperator s (D.message angle) raw *ᵥ
      (G *ᵥ (mbqcOriginalRosterPadBank (((D.keys raw).symm (next,angle,p)).1) aux *ᵥ ψ))) else 0) =
  ∑ q : word × word, ∑ d ∈ D.accept,
    amplitudeDensity (D.cipher raw angle G q *ᵥ (mbqcOriginalRosterPadBank next aux *ᵥ D.clear ψ q d))

private def cvqcPrivate7_carryKeyCut {A B X Y I M H W : Type} (e : A ≃ X × I) (f : B ≃ Y × I)
    (cut : X × M ≃ Y × H × W) : (A × M) ≃ B × H × W :=
  { toFun := fun (x,m) => let old := e x; let y := cut (old.1,m); (f.symm (y.1,old.2),y.2.1,y.2.2)
    invFun := fun (y,a,w) => let new := f y; let x := cut.symm (new.1,a,w); (e.symm (x.1,new.2),x.2)
    left_inv := by
      rintro ⟨x,m⟩
      dsimp only
      rw [f.apply_symm_apply,cut.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      rintro ⟨y,a,w⟩
      dsimp only
      rw [e.apply_symm_apply,cut.apply_symm_apply,f.symm_apply_apply] }

private abbrev cvqcPrivate7_offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The actual original graph cut widens the response by the full
unchanged surrounding roster. All fresh mask and angle coordinates
are the ones for the addressed copy at its original local clock. -/
noncomputable def mbqcOriginalRosterCutAt {n k : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) :
    MBQCOriginalRosterCut plans S k s :=
  let i := mbqcOriginalEdgeCopy plans hk
  let r := cvqcPrivate7_offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let H := mbqcOriginalCopyPublicAngle rows cols r
  let angles (a : H) := mbqcOriginalCopyAngles rows cols r 1 (a,())
  let e := mbqcOriginalRosterEdgeKeysBefore plans hk
  let f := mbqcOriginalRosterEdgeKeysAfter plans hk
  { width := mbqcOriginalCopyMeasuredWidth rows cols r
    Angle := H
    Mask := mbqcOriginalCopyFreshMask rows cols r
    angleFinite := mbqcOriginalCopyPublicAngle_fintype rows cols r
    maskFinite := mbqcOriginalCopyFreshMask_fintype rows cols r
    keys := fun raw => cvqcPrivate7_carryKeyCut e f
      (mbqcOriginalCopyFixedRawKeyStep (rows := rows) (cols := cols) (k := r) (mbqcOriginalEdgeCopy_at plans hk) cap (mode i) s raw)
    message := fun a => mbqcOriginalCopyPublicMessage rows cols (angles a) r
    select := mbqcOriginalCopyProjectedRaw rows cols cap r s
    accept := mbqcOriginalCopyAccept rows cols (mode i) r
    cipher := fun raw a G q => (mbqcOriginalCopyCipherAdvance rows cols R cap (angles a) r s raw (G.submatrix id E.symm) q).submatrix id F
    clear := fun ψ q d => mbqcOriginalCopyPlainAdvance rows cols R (mode i) r (ψ ∘ E.symm) q d ∘ F }

end QSampVerif

end


