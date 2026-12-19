-- Prove2me | Definitions.hex_42.hex_da.Def_CVQC_CCZ_56201a447d
-- name    : CVQC_CCZ_56201a447d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:07:26.409866+00:00
-- url     : https://prove2.me/theorems/42da8fc3-d9ec-5861-aa61-f7d4a3739808
-- title:
--   CCZ One Bad Physical Kraus
-- statement:
--   - **CCZ One Bad Physical Kraus.** Extend the original local physical mask table outside the ten addressed native cuts, where it is never read by the instrument.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadPhysicalKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadPhysicalKraus.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadPhysicalKraus.lean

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

import Definitions.hex_c8.hex_bf.Def_CVQC_CCZ_fa158278d2
import Definitions.hex_3d.hex_4e.Def_CVQC_CCZ_306ca92adf
import Definitions.hex_77.hex_10.Def_CVQC_CCZ_b3ea4eeb8b



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev N := 14*10
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

/-- Extend the original local physical mask table outside the ten
addressed native cuts, where it is never read by the instrument. -/
noncomputable def nativeUseOneBadLocalMask (v : ℕ) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N) (k : ℕ) : W v k :=
  if hk : k < 10 then nativeUseLocalMaskTable v bad q ⟨k,hk⟩ else 0

/-- The exact strict local compatible word obtained by restricting the
original complete physical branch to the flagged invocation. -/
noncomputable def nativeUseOneBadLocalWords (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N) : NativeUseBareBranchWords v π (b bad) 0 10 :=
  nativeUseBareBranchOfTable v π (b bad) (nativeUseLocalOutcomeTable v split tr π raw b bad y) 0 10 (by decide)

/-- Supply the flagged physical magic to this data column and restore
exactly the unopened original resource bank. -/
noncomputable def nativeUseOneBadMagicColumn (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (d : CoordinateTriple v) : P v split tr (nativeUseLayerStage 0 bad) → ℂ :=
  nativeUseFutureTensor v split tr b 0 (fun x => nativeUseBadMagicSupply v magic x d) ∘
    cast (congrArg (P v split tr) (nativeUseLayerStage_initial bad))

private theorem local_trajectory_cast {v : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tr : Fin 4 ≃ Bool × Fin 2}
    (ζ : ∀ s : Fin 11, P v split tr s → ℂ) {s t : Fin 11} (e : s = t) :
    ζ t ∘ cast (congrArg (P v split tr) e) = ζ s := by cases e; rfl

/-- The physical exceptional-column matrix is exactly the local
working-triple Kraus instrument on its original hidden words and masks.
Its six retired endpoints remain as the outcome of the sliced matrix. -/
theorem nativeUseOneBadBranchMatrix_eq_workingKraus (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 N)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N) (magic : CoordinateTriple v → ℂ)
    (d x : CoordinateTriple v) (retired : RegisterBasis v 6) :
    let row := cast (congrArg (P v split tr) (nativeUseLayerStage_terminal bad).symm)
      (show P v split tr (Fin.last 10) from (x,(),retired,()))
    nativeUseOneBadBranchMatrix v split tr π raw b bad q y
      (nativeUseOneBadMagicColumn v split tr (b bad) bad magic) row d =
      nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q) (b bad)
        (nativeUseOneBadLocalWords v split tr π raw b bad y) retired x d := by
  dsimp only
  let table := nativeUseLocalOutcomeTable v split tr π raw b bad y
  let mask := nativeUseOneBadLocalMask v bad q
  let word (s : Fin 10) := (table s).val + mask s
  let ψ : NativeUseBareTime v 0 Unit → ℂ := fun z => nativeUseBadMagicSupply v magic z d
  let τ := nativeUseBareLocalTrajectory v split tr π (b bad) word ψ
  let ζ (s : Fin 11) := nativeUseFutureTensor v split tr (b bad) s (τ s)
  let z : NativeUseLayerLocalAmplitudes v split tr 0 :=
    Function.update (fun _ _ => 0) bad (nativeUseOneBadMagicColumn v split tr (b bad) bad magic d)
  have hStep (s : Fin 10) : measuredWordSlice (word s) *ᵥ
      (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b bad) *ᵥ ζ s.castSucc) = ζ s.succ :=
    nativeUseBareLocalTrajectory_placed_succ v split tr π (b bad) word ψ s
  have hInput : z bad = ζ (nativeUseLayerStage 0 bad) := by
    unfold z
    rw [Function.update_self]
    exact local_trajectory_cast ζ (nativeUseLayerStage_initial bad)
  have hWords : (fun s : Fin 10 => (table s).val + nativeUseLocalMaskTable v bad q s) = word := by
    funext s
    unfold word mask nativeUseOneBadLocalMask
    rw [dif_pos s.isLt]
  have hRow := nativeUseLocalRowMatches_tables v split tr π raw b bad q y
  dsimp only at hRow
  rw [hWords] at hRow
  have hOut := nativeUseLayerProductSuffix_ownRows v split tr π raw b bad word ζ hStep 0 N (by decide) q y z hInput hRow
  change nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y z bad =
    ζ (nativeUseLayerStage N bad) at hOut
  let e := nativeUseLayerStage_terminal bad
  let row : P v split tr (Fin.last 10) := (x,(),retired,())
  have hEnd : ζ (nativeUseLayerStage N bad) (cast (congrArg (P v split tr) e.symm) row) = ζ (Fin.last 10) row :=
    congrFun (local_trajectory_cast ζ e.symm) row
  have hPath := nativeUseBareBranchMatrix_trajectory v split tr π (b bad) mask table ψ 0 10 (by decide)
  dsimp only at hPath
  change (nativeUseBareBranchMatrix (Ref := Unit) v split tr π (b bad) mask 0 10 (by decide)
    (nativeUseOneBadLocalWords v split tr π raw b bad y) *ᵥ ψ) = τ (Fin.last 10) at hPath
  unfold nativeUseOneBadBranchMatrix
  change nativeUseLayerProductSuffix v split tr π raw b 0 N (by decide) q y z bad
    (cast (congrArg (P v split tr) e.symm) row) = _
  rw [hOut,hEnd]
  change (1 : ℂ) * τ (Fin.last 10) (x,retired,()) = _
  rw [one_mul]
  exact (congrFun hPath.symm (x,retired,())).trans rfl

end QSampVerif.CCZInjection


