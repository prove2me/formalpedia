-- Prove2me | Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:16:08.627067+00:00
-- url     : https://prove2.me/theorems/299b298b-3b1e-5fe5-a9f6-0e69160c7b66
-- title:
--   Blk Conj Transpose
-- statement:
--   Definitions and structural lemmas for Blk Conj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
section Mat
variable {ι : Type} [Fintype ι] {q : ℕ}
def fT' (A : Matrix (Fin q → ι) (Fin q → ι) ℂ) (B : Fin q → Matrix ι ι ℂ) : ℂ :=
  ∑ I, ∑ J, A I J * ∏ i, B i (I i) (J i)
end Mat
section GlobalTheory
variable {W : Type} [Fintype W] {m : ℕ}
end GlobalTheory
section Herm
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
abbrev K (L : Type) [Field L] [NumberField L] (N : ℕ) : Type := InfinitePlace L × Fin N × Fin N × Bool
def Mm (a b : Fin N) (ε : Bool) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if ε then (if i = a ∧ j = b then Complex.I else 0) - (if i = b ∧ j = a then Complex.I else 0)
    else (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)
theorem Mm_herm (a b : Fin N) (ε : Bool) : (Mm a b ε).IsHermitian := by
  ext i j
  simp only [Mm, conjTranspose_apply, of_apply]
  have e1 : (j = a ∧ i = b) = (i = b ∧ j = a) := propext and_comm
  have e2 : (j = b ∧ i = a) = (i = a ∧ j = b) := propext and_comm
  simp only [e1, e2]
  cases ε <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> simp [Complex.conj_I]
def MH (k : K L N) : HS L N :=
  mkHS (fun w => if w = k.1 then Mm k.2.1 k.2.2.1 k.2.2.2 else 0) fun w => by
    split_ifs
    · exact Mm_herm _ _ _
    · exact isHermitian_zero
def coef (k : K L N) (Y : HS L N) : ℝ :=
  if k.2.2.2 then (mat Y k.1 k.2.1 k.2.2.1).im / 2 else (mat Y k.1 k.2.1 k.2.2.1).re / 2
def c1 (ε : Bool) : ℂ := if ε then -Complex.I / 4 else 1 / 4
def c2 (ε : Bool) : ℂ := if ε then Complex.I / 4 else 1 / 4
def gc (k : K L N) (x y : Ix (InfinitePlace L) N) : ℂ :=
  (if x = (k.1, k.2.1) ∧ y = (k.1, k.2.2.1) then c1 k.2.2.2 else 0) +
    (if x = (k.1, k.2.2.1) ∧ y = (k.1, k.2.1) then c2 k.2.2.2 else 0)
def lc (k : K L N) (B : Matrix (Ix (InfinitePlace L) N) (Ix (InfinitePlace L) N) ℂ) : ℂ :=
  ∑ x, ∑ y, gc k x y * B x y
variable {q : ℕ}
def Tm (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => HS L N) ℝ) :
    Matrix (Fin q → Ix (InfinitePlace L) N) (Fin q → Ix (InfinitePlace L) N) ℂ :=
  fun I J => ∑ κ : Fin q → K L N, (∏ i, gc (κ i) (I i) (J i)) * (f (fun i => MH (κ i)) : ℂ)
end Herm
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
namespace PositivityTheory.KB.BlockInvariants
open ComplexBlocks
end PositivityTheory.KB.BlockInvariants
end


