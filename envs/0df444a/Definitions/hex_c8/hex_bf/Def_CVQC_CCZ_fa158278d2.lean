-- Prove2me | Definitions.hex_c8.hex_bf.Def_CVQC_CCZ_fa158278d2
-- name    : CVQC_CCZ_fa158278d2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:04:55.733882+00:00
-- url     : https://prove2.me/theorems/c8bffb8a-0f00-51d8-a6cf-190788125f89
-- title:
--   CCZ Native Bare Placed Branch
-- statement:
--   - **CCZ Native Bare Placed Branch.** Assemble the recursively stored strict compatible words from an indexed table of this exact invocation's local decoded words.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeBarePlacedBranch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBarePlacedBranch.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeBarePlacedBranch.lean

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

import Definitions.hex_f7.hex_20.Def_CVQC_CCZ_5a1ac1f293
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev B (v : ℕ) (s : Fin 11) := NativeUseBareRegister v s Unit

private theorem stage_le_ten {k : ℕ} (hk : k ≤ 10) (s : Fin 11) (hs : s.val = k) :
    nativeUseBareStage k = s := by
  apply Fin.ext
  change min k 10 = s.val
  rw [min_eq_left hk,hs]

private def before (v : ℕ) (s : Fin 10) : NativeUseBareTime v s Unit ≃ B v s.castSucc :=
  Equiv.cast (congrArg (B v) (stage_le_ten (Nat.le_of_lt s.isLt) s.castSucc rfl))

private def after (v : ℕ) (s : Fin 10) : NativeUseBareTime v (s.val+1) Unit ≃ B v s.succ :=
  Equiv.cast (congrArg (B v) (stage_le_ten s.isLt s.succ rfl))

/-- Assemble the recursively stored strict compatible words from an
indexed table of this exact invocation's local decoded words. -/
noncomputable def nativeUseBareBranchOfTable (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (table : ∀ s : Fin 10, ↥(nativeUseBareAccept v π b s 0)) :
    (k h : ℕ) → k+h ≤ 10 → NativeUseBareBranchWords v π b k h
  | _, 0, _ => ()
  | k, h+1, hk => (table ⟨k,by omega⟩, nativeUseBareBranchOfTable v π b table (k+1) h (by omega))

/-- Run the actual ten bare physical cuts in their local finite order. -/
noncomputable def nativeUseBareLocalTrajectory (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (loc : ∀ s : Fin 10, W v s)
    (ψ : B v 0 → ℂ) : ∀ s : Fin 11, B v s → ℂ :=
  Fin.induction ψ (fun s z => (nativeUseBareFrame (Ref := Unit) v split tr b s)ᴴ *ᵥ
      (measuredWordSlice (loc s) *ᵥ (nativeUseBarePrepare (Ref := Unit) v split tr π b s *ᵥ z)))

theorem nativeUseBareLocalTrajectory_succ (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (loc : ∀ s : Fin 10, W v s)
    (ψ : B v 0 → ℂ) (s : Fin 10) :
    nativeUseBareLocalTrajectory v split tr π b loc ψ s.succ =
      (nativeUseBareFrame (Ref := Unit) v split tr b s)ᴴ *ᵥ (measuredWordSlice (loc s) *ᵥ
        (nativeUseBarePrepare (Ref := Unit) v split tr π b s *ᵥ
          nativeUseBareLocalTrajectory v split tr π b loc ψ s.castSucc)) :=
  Fin.induction_succ _ _ s

/-- The same local trajectory with the original unopened physical
resources still loaded. Its steps are the actual decoded physical rows. -/
theorem nativeUseBareLocalTrajectory_placed_succ (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (loc : ∀ s : Fin 10, W v s)
    (ψ : B v 0 → ℂ) (s : Fin 10) :
    let τ t := nativeUseFutureTensor v split tr b t (nativeUseBareLocalTrajectory v split tr π b loc ψ t)
    measuredWordSlice (loc s) *ᵥ (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s b *ᵥ τ s.castSucc) =
      τ s.succ := by
  dsimp only
  rw [nativeUseBareLocalTrajectory_succ v split tr π b loc ψ s]
  exact nativeUsePlacedDecodedStep_futureTensor v split tr π b s _ (loc s)

private theorem cast_bareTrajectory (v : ℕ) (ψ : ∀ s : Fin 11, B v s → ℂ) {u t : Fin 11} (e : u = t) :
    ψ u ∘ (Equiv.cast (congrArg (B v) e)).symm = ψ t := by
  cases e
  rfl

private theorem bareStepAt (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (w : W v s) (z : NativeUseBareTime v s Unit → ℂ) :
    nativeUseBareCorrectionAt (Ref := Unit) v split tr b s *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseBarePrepareAt (Ref := Unit) v split tr π b s *ᵥ z)) =
      ((nativeUseBareFrame (Ref := Unit) v split tr b s)ᴴ *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseBarePrepare (Ref := Unit) v split tr π b s *ᵥ
          (z ∘ (before v s).symm)))) ∘ after v s := by
  let F := (nativeUseBareFrame (Ref := Unit) v split tr b s)ᴴ
  let P := nativeUseBarePrepare (Ref := Unit) v split tr π b s
  let L := (Equiv.refl (W v s)).prodCongr (after v s)
  let u := measuredWordSlice w *ᵥ (P *ᵥ (z ∘ (before v s).symm))
  have hLoad : nativeUseBarePrepareAt (Ref := Unit) v split tr π b s *ᵥ z =
      (P *ᵥ (z ∘ (before v s).symm)) ∘ L :=
    Matrix.submatrix_mulVec_equiv P z L (before v s)
  have hRead : measuredWordSlice w *ᵥ (nativeUseBarePrepareAt (Ref := Unit) v split tr π b s *ᵥ z) =
      u ∘ after v s := by
    rw [hLoad]
    funext a
    rw [nativeMeasuredWordSlice_mulVec]
    change (P *ᵥ (z ∘ (before v s).symm)) (w,after v s a) = u (after v s a)
    unfold u
    rw [nativeMeasuredWordSlice_mulVec]
  rw [hRead]
  change F.submatrix (after v s) (after v s) *ᵥ (u ∘ after v s) = (F *ᵥ u) ∘ after v s
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- The full matrix path realizes the finite local trajectory with the
same exact compatible words and per-cut shifts. -/
theorem nativeUseBareBranchMatrix_trajectory (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ k, W v k)
    (table : ∀ s : Fin 10, ↥(nativeUseBareAccept v π b s 0)) (ψ : B v 0 → ℂ)
    (k h : ℕ) (hK : k+h ≤ 10) :
    let τ := nativeUseBareLocalTrajectory v split tr π b (fun s => (table s).val+mask s) ψ
    nativeUseBareBranchMatrix (Ref := Unit) v split tr π b mask k h hK
      (nativeUseBareBranchOfTable v π b table k h hK) *ᵥ τ (nativeUseBareStage k) =
      τ (nativeUseBareStage (physicalReadPathEnd k h)) := by
  dsimp only
  let τ := nativeUseBareLocalTrajectory v split tr π b (fun s => (table s).val+mask s) ψ
  induction h generalizing k with
  | zero =>
    change (1 : Matrix (NativeUseBareTime v k Unit) _ ℂ) *ᵥ τ (nativeUseBareStage k) = τ (nativeUseBareStage k)
    exact Matrix.one_mulVec _
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    let w : W v k := (table s).val+mask k
    let O := nativeUseBareBranchMatrix (Ref := Unit) v split tr π b mask (k+1) h (by omega)
      (nativeUseBareBranchOfTable v π b table (k+1) h (by omega))
    let K := nativeUseBareCorrectionAt (Ref := Unit) v split tr b s
    let P := nativeUseBarePrepareAt (Ref := Unit) v split tr π b s
    change (O * (K * (measuredWordSlice (A := NativeUseBareTime v (k+1) Unit) w * P))) *ᵥ
        τ (nativeUseBareStage k) = τ (nativeUseBareStage (physicalReadPathEnd (k+1) h))
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have hStep : K *ᵥ (measuredWordSlice w *ᵥ (P *ᵥ τ (nativeUseBareStage k))) =
        τ (nativeUseBareStage (k+1)) := by
      rw [bareStepAt v split tr π b s w]
      have hBefore : τ (nativeUseBareStage k) ∘ (before v s).symm = τ s.castSucc :=
        cast_bareTrajectory v τ (stage_le_ten (Nat.le_of_lt s.isLt) s.castSucc rfl)
      have h := nativeUseBareLocalTrajectory_succ v split tr π b (fun t => (table t).val+mask t) ψ s
      have hAfter : τ s.succ ∘ after v s = τ (nativeUseBareStage (k+1)) :=
        cast_bareTrajectory v τ (stage_le_ten s.isLt s.succ rfl).symm
      let Q (z : B v s.castSucc → ℂ) := (nativeUseBareFrame (Ref := Unit) v split tr b s)ᴴ *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseBarePrepare (Ref := Unit) v split tr π b s *ᵥ z))
      have h' : Q (τ s.castSucc) = τ s.succ := h.symm
      exact (congrArg (fun f => f ∘ after v s) ((congrArg Q hBefore).trans h')).trans hAfter
    rw [hStep]
    exact ih (k+1) (by omega)

end QSampVerif.CCZInjection


