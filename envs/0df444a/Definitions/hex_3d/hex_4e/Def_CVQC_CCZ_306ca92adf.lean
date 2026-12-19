-- Prove2me | Definitions.hex_3d.hex_4e.Def_CVQC_CCZ_306ca92adf
-- name    : CVQC_CCZ_306ca92adf
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:47:11.128764+00:00
-- url     : https://prove2.me/theorems/3d4e1279-1a02-5975-a169-713afa21030f
-- title:
--   CCZ One Bad Branch Operator
-- statement:
--   - **CCZ One Bad Branch Operator.** Initial product columns with ideal magic in thirteen invocations and an arbitrary physical input column in the flagged invocation.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadBranchOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadBranchOperator.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadBranchOperator.lean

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

import Definitions.hex_e1.hex_f0.Def_CVQC_CCZ_2451708c44



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev N := 14*10
private abbrev L (s : Fin 11) := Qubits (nativeUseWorkingCount s)
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit
private abbrev M (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Y (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

abbrev NativeUseOtherInvocations (bad : Fin 14) := {i : Fin 14 // i ≠ bad}

abbrev NativeUseOtherData (bad : Fin 14) := NativeUseOtherInvocations bad → Qubits 3

/-- Initial product columns with ideal magic in thirteen invocations and
an arbitrary physical input column in the flagged invocation. -/
noncomputable def nativeUseOneBadInputColumns (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (badColumn : P v split tr (nativeUseLayerStage 0 bad) → ℂ)
    (d : NativeUseOtherData bad) : NativeUseLayerLocalAmplitudes v split tr 0 :=
  fun i => if hi : i = bad then
    cast (congrArg (fun j => P v split tr (nativeUseLayerStage 0 j) → ℂ) hi.symm) badColumn
  else nativeUseLocalTrajectoryColumn v split tr (b i) (nativeUseMagicDataColumn (d ⟨i,hi⟩))
    (nativeUseLayerStage 0 i)

/-- The exact selected bad-coordinate operator. Its domain labels may
describe arbitrary physical data and the output retains the complete
local endpoint, including the retired registers of this invocation. -/
noncomputable def nativeUseOneBadBranchMatrix {BadData : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : M v) (y : Y v split tr π raw b)
    (badColumns : BadData → P v split tr (nativeUseLayerStage 0 bad) → ℂ) :
    Matrix (P v split tr (nativeUseLayerStage N bad)) BadData ℂ :=
  fun x a => nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y
    (Function.update (fun _ _ => 0) bad (badColumns a)) bad x

/-- The exact common scalar from the thirteen good invocations. It
depends on the accepted hidden/raw record and on no input column. -/
noncomputable def nativeUseOtherBranchGain (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : M v) (y : Y v split tr π raw b) : ℂ :=
  ∏ i : NativeUseOtherInvocations bad,
    nativeUseLayerInvocationGain v split tr π raw b i 0 N (by decide) q y * (branchScale : ℂ)

/-- A single good outgoing column consists of ideal CCZ's sign followed
by the actual clear physical endpoint encoding. -/
noncomputable def nativeUseOtherIdealColumn (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (d : Qubits 3) (x : P v split tr (nativeUseLayerStage N i)) : ℂ :=
  (if d 0 && d 1 && d 2 then -1 else 1) *
    nativeUseClearKernel v split tr (b i) (nativeUseLayerStage N i)
      (cast (congrArg L (nativeUseLayerStage_terminal i).symm) d) x

private theorem prod_bad_other (bad : Fin 14) (f : Fin 14 → ℂ) :
    (∏ i, f i) = f bad * ∏ i : NativeUseOtherInvocations bad, f i.1 := by
  rw [Fintype.prod_eq_mul_prod_compl bad]
  exact congrArg (f bad * ·) (Finset.prod_subtype ({bad}ᶜ) (fun i => by simp) f)

/-- When all thirteen unflagged injections have low local weight, the
complete accepted original branch factors into one arbitrary operator and
thirteen ideal CCZ factors. Arbitrary coherent input and reference
entanglement are retained across this factorization. -/
theorem nativeUseLayerOneBad_branch_eq_of_locallyLow {BadData Ref : Type*} [Fintype BadData] [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : M v) (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 N q)
    (y : Y v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (badColumns : BadData → P v split tr (nativeUseLayerStage 0 bad) → ℂ)
    (φ : BadData → NativeUseOtherData bad → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr N Ref) :
    let z (a : BadData × NativeUseOtherData bad) :=
      nativeUseOneBadInputColumns v split tr b bad (badColumns a.1) a.2
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N q y
      (∑ a : BadData × NativeUseOtherData bad, nativeUseLayerProductState v split tr 0 (z a) (φ a.1 a.2)) x =
      nativeUseOtherBranchGain v split tr π raw b bad q y *
        ∑ a : BadData × NativeUseOtherData bad,
          nativeUseOneBadBranchMatrix v split tr π raw b bad q y badColumns (x.1 bad) a.1 *
            (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (a.2 i) (x.1 i)) *
              φ a.1 a.2 x.2 := by
  dsimp only
  let z (a : BadData × NativeUseOtherData bad) :=
    nativeUseOneBadInputColumns v split tr b bad (badColumns a.1) a.2
  let F := nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y
  rw [nativeUseLayerPlain_product_sum v split tr π raw b 0 N (by decide) q y z (fun a => φ a.1 a.2)]
  change (∑ a : BadData × NativeUseOtherData bad, nativeUseLayerProductState v split tr N (F (z a)) (φ a.1 a.2)) x = _
  rw [Finset.mul_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hBad : F (z a) bad = fun p => nativeUseOneBadBranchMatrix v split tr π raw b bad q y badColumns p a.1 := by
    change F (z a) bad = F (Function.update (fun _ _ => 0) bad (badColumns a.1)) bad
    apply nativeUseLayerProductSuffix_congr_at
    simp only [z,nativeUseOneBadInputColumns,dif_pos True.intro,cast_eq,Function.update_self]
  have hGood (i : NativeUseOtherInvocations bad) : F (z a) i (x.1 i) =
      (nativeUseLayerInvocationGain v split tr π raw b i 0 N (by decide) q y * (branchScale : ℂ)) *
        nativeUseOtherIdealColumn v split tr b i (a.2 i) (x.1 i) := by
    have hColumn := nativeUseLayerOneBad_goodTerminalFactors_of_locallyLow v split tr π raw b i q (hLow i)
      y aux (a.2 i) (z a) (by simp [z,nativeUseOneBadInputColumns,i.2])
    exact (congrFun hColumn (x.1 i)).trans (mul_assoc _ _ _)
  unfold nativeUseLayerProductState
  rw [prod_bad_other bad]
  simp only [hGood,Finset.prod_mul_distrib,nativeUseOtherBranchGain,congrFun hBad (x.1 bad)]
  ring

/-- In particular, on a decoder-first high history the complete original
injection branch has exactly the thirteen good factors and the local
flagged operator. -/
theorem nativeUseLayerOneBad_branch_eq {BadData Ref : Type*} [Fintype BadData] [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : M v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : Fin 11 × Fin 2)
    (h : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syndrome decoder = some (.inr j))
    (y : Y v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (badColumns : BadData → P v split tr (nativeUseLayerStage 0 bad) → ℂ)
    (φ : BadData → NativeUseOtherData bad → Ref → ℂ)
    (x : NativeUseLayerRegister v split tr N Ref) :
    let z (a : BadData × NativeUseOtherData bad) :=
      nativeUseOneBadInputColumns v split tr b bad (badColumns a.1) a.2
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N q y
      (∑ a : BadData × NativeUseOtherData bad, nativeUseLayerProductState v split tr 0 (z a) (φ a.1 a.2)) x =
      nativeUseOtherBranchGain v split tr π raw b bad q y *
        ∑ a : BadData × NativeUseOtherData bad,
          nativeUseOneBadBranchMatrix v split tr π raw b bad q y badColumns (x.1 bad) a.1 *
            (∏ i : NativeUseOtherInvocations bad, nativeUseOtherIdealColumn v split tr b i (a.2 i) (x.1 i)) *
              φ a.1 a.2 x.2 :=
  nativeUseLayerOneBad_branch_eq_of_locallyLow v split tr π raw b bad q
    (fun i => firstOneBadHighRead_decoder_locallyLow v split bad i i.2 q syndrome decoder j h) y aux badColumns φ x

end QSampVerif.CCZInjection


