-- Prove2me | Definitions.hex_ca.hex_b5.Def_CVQC_CCZ_9e45cdc87b
-- name    : CVQC_CCZ_9e45cdc87b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:14:23.599111+00:00
-- url     : https://prove2.me/theorems/cab552ea-efbe-5a29-b9c2-357c2e103b60
-- title:
--   CCZ One Bad Post Use State
-- statement:
--   - **CCZ One Bad Post Use State.** Exact whole-branch state when every unflagged invocation is low weight. The thirteen unflagged outputs have their ideal CCZ action, and the flagged physical data operator is now supported after its ideal CCZ.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadPostUseState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadPostUseState.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadPostUseState.lean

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

import Definitions.hex_cd.hex_ce.Def_CVQC_CCZ_b222abb513
import Definitions.hex_42.hex_da.Def_CVQC_CCZ_56201a447d



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev N := 14*10
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit
private abbrev M (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Y (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem goodData_sum_slice {Bad Ref : Type*} [Fintype Bad]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14)
    (b : Fin 14 → UseDecodedRecord) (φ : Bad → NativeUseOtherData bad → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr N Ref) (K : Bad → ℂ) :
    (∑ a : Bad × NativeUseOtherData bad, K a.1 *
      (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (a.2 i) (x.1 i)) * φ a.1 a.2 x.2) =
    ∑ a : Bad, K a * ∑ d : NativeUseOtherData bad,
      (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) * φ a d x.2 := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,Finset.mul_sum]

private theorem code_slice_commute {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14)
    (b : Fin 14 → UseDecodedRecord) (φ : Qubits 3 → NativeUseOtherData bad → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr N Ref) (a : CoordinateTriple v) :
    (∑ d : NativeUseOtherData bad,
      (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) *
        encodeTrapCoordinate v (fun l (r : Ref) => φ l d r) a x.2) =
      encodeTrapCoordinate v (fun l (_ : Unit) => ∑ d : NativeUseOtherData bad,
        (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) * φ l d x.2) a () := by
  unfold encodeTrapCoordinate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Exact whole-branch state when every unflagged invocation is low weight. The
thirteen unflagged outputs have their ideal CCZ action, and the flagged
physical data operator is now supported after its ideal CCZ. The
actual lower packets and arbitrary reference remain present. -/
theorem nativeUseLayerOneBad_postState_eq_of_locallyLow {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : M v) (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 N q)
    (y : Y v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ) (φ : Qubits 3 → NativeUseOtherData bad → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr N Ref) :
    let z (a : CoordinateTriple v × NativeUseOtherData bad) := nativeUseOneBadInputColumns v split tr b bad
      (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2
    let input := ∑ a : CoordinateTriple v × NativeUseOtherData bad,
      nativeUseLayerProductState v split tr 0 (z a) (encodeTrapCoordinate v (fun l r => φ l a.2 r) a.1)
    let u := cast (congrArg (P v split tr) (nativeUseLayerStage_terminal bad)) (x.1 bad)
    let K := nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
      (nativeUseOneBadLocalWords v split tr π raw b bad y) u.2.2.1 * nativeUseBadIdealCCZ v
    let ψ (l : Qubits 3) (_ : Unit) := (if l 0 && l 1 && l 2 then -1 else 1) * ∑ d : NativeUseOtherData bad,
      (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) * φ l d x.2
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N q y input x =
      nativeUseOtherBranchGain v split tr π raw b bad q y * (K *ᵥ (encodeTrapCoordinate v ψ · ())) u.1 := by
  dsimp only
  rw [nativeUseLayerOneBad_branch_eq_of_locallyLow v split tr π raw b bad q hLow y aux
    (nativeUseOneBadMagicColumn v split tr (b bad) bad magic)
    (fun a d r => encodeTrapCoordinate v (fun l t => φ l d t) a r) x]
  apply congrArg (nativeUseOtherBranchGain v split tr π raw b bad q y * ·)
  let e := Equiv.cast (congrArg (P v split tr) (nativeUseLayerStage_terminal bad))
  let u := e (x.1 bad)
  let K := nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
    (nativeUseOneBadLocalWords v split tr π raw b bad y) u.2.2.1
  have hu : (u.1,(),u.2.2.1,()) = u := by rcases u with ⟨a,⟨⟩,z,⟨⟩⟩; rfl
  have hK (d : CoordinateTriple v) : nativeUseOneBadBranchMatrix v split tr π raw b bad q y
      (nativeUseOneBadMagicColumn v split tr (b bad) bad magic) (x.1 bad) d = K u.1 d := by
    have hh := nativeUseOneBadBranchMatrix_eq_workingKraus v split tr π raw b bad q y magic d u.1 u.2.2.1
    dsimp only at hh
    change nativeUseOneBadBranchMatrix v split tr π raw b bad q y
      (nativeUseOneBadMagicColumn v split tr (b bad) bad magic) (e.symm (u.1,(),u.2.2.1,())) d = K u.1 d at hh
    rwa [hu,show e.symm u = x.1 bad from e.symm_apply_apply _] at hh
  simp only [hK]
  have hSlice := goodData_sum_slice v split tr bad b
    (fun a d (r : Ref) => encodeTrapCoordinate v (fun l t => φ l d t) a r) x (fun a => K u.1 a)
  apply hSlice.trans
  let ψ (l : Qubits 3) (_ : Unit) := ∑ d : NativeUseOtherData bad,
    (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) * φ l d x.2
  have hCommute : (∑ a : CoordinateTriple v, K u.1 a * ∑ d : NativeUseOtherData bad,
      (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) *
        encodeTrapCoordinate v (fun l (t : Ref) => φ l d t) a x.2) =
      (K *ᵥ (encodeTrapCoordinate v ψ · ())) u.1 := by
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (K u.1 a * ·) (code_slice_commute v split tr bad b φ x a)
  exact hCommute.trans (congrFun (nativeUseBadIdealCCZ_post_state v K ψ ()) u.1)

/-- The decoder-first high case has the exact post-CCZ factorization
because all earlier unflagged cuts are low weight. -/
theorem nativeUseLayerOneBad_postState_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : M v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : Fin 11 × Fin 2)
    (h : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syndrome decoder = some (.inr j))
    (y : Y v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ) (φ : Qubits 3 → NativeUseOtherData bad → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr N Ref) :
    let z (a : CoordinateTriple v × NativeUseOtherData bad) := nativeUseOneBadInputColumns v split tr b bad
      (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2
    let input := ∑ a : CoordinateTriple v × NativeUseOtherData bad,
      nativeUseLayerProductState v split tr 0 (z a) (encodeTrapCoordinate v (fun l r => φ l a.2 r) a.1)
    let u := cast (congrArg (P v split tr) (nativeUseLayerStage_terminal bad)) (x.1 bad)
    let K := nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
      (nativeUseOneBadLocalWords v split tr π raw b bad y) u.2.2.1 * nativeUseBadIdealCCZ v
    let ψ (l : Qubits 3) (_ : Unit) := (if l 0 && l 1 && l 2 then -1 else 1) * ∑ d : NativeUseOtherData bad,
      (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (d i) (x.1 i)) * φ l d x.2
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N q y input x =
      nativeUseOtherBranchGain v split tr π raw b bad q y * (K *ᵥ (encodeTrapCoordinate v ψ · ())) u.1 :=
  nativeUseLayerOneBad_postState_eq_of_locallyLow v split tr π raw b bad q
    (fun i => firstOneBadHighRead_decoder_locallyLow v split bad i i.2 q syndrome decoder j h) y aux magic φ x

end QSampVerif.CCZInjection


