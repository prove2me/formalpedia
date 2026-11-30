-- Prove2me | Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:16:58.667672+00:00
-- url     : https://prove2.me/theorems/56e6cb28-f08d-4752-940f-f7126e319a22
-- title:
--   Gelfand Operator Normal
-- statement:
--   Definitions and structural lemmas for Gelfand Operator Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
section Word
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
def wordOp (T : ι → ι → Module.End R M) (w : List (ι × ι)) : Module.End R M :=
  (w.map fun p => T p.1 p.2).prod
def wordWt (blk : ι → ℕ) (w : List (ι × ι)) : ℤ := (w.map fun p => (blk p.2 : ℤ) - blk p.1).sum
variable (T : ι → ι → Module.End R M) (blk : ι → ℕ) (F Z : AddSubgroup M)
end Word
section Power
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
  (T : Fin n → Fin n → Module.End R M) (blk : Fin n → ℕ) (F Z : AddSubgroup M)
end Power
section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end Calculus
section Analysis
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
def nilF (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (blk : Fin n → ℕ) : AddSubgroup (RCalc.Sm n V) where
  carrier := {x | ∀ u : Mat n, (∀ a b, ¬ blk a < blk b → (u - 1) a b = 0) → ∀ g ∈ GLs n, x.1 (u * g) = x.1 g}
  add_mem' := fun {x y} hx hy u hu g hg => by
    show x.1 (u * g) + y.1 (u * g) = x.1 g + y.1 g
    rw [hx u hu g hg, hy u hu g hg]
  zero_mem' := fun _ _ _ _ => rfl
  neg_mem' := fun {x} hx u hu g hg => by
    show -x.1 (u * g) = -x.1 g
    rw [hx u hu g hg]
def levZ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (blk : Fin n → ℕ) : AddSubgroup (RCalc.Sm n V) where
  carrier := {x | ∀ g ∈ GLs n, (∀ a b, blk a ≠ blk b → g a b = 0) → x.1 g = 0}
  add_mem' := fun {x y} hx hy g hg hb => by
    show x.1 g + y.1 g = 0
    rw [hx g hg hb, hy g hg hb, add_zero]
  zero_mem' := fun _ _ _ => rfl
  neg_mem' := fun {x} hx g hg hb => by
    show -x.1 g = 0
    rw [hx g hg hb, neg_zero]
end Analysis
end GlobalTheory.CompanionTheory.GelLevi


