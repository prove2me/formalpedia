-- Prove2me | Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:36:36.044943+00:00
-- url     : https://prove2.me/theorems/f74bde3d-cf42-5d00-8d56-8069ac2e935f
-- title:
--   Mat Defs
-- statement:
--   Definitions and structural lemmas for Mat Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/MatDefs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.KB.BlockInvariants
abbrev Ix (W : Type) (m : ℕ) : Type := W × Fin m
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
def blk (d : W → Matrix (Fin m) (Fin m) ℂ) : Matrix (Ix W m) (Ix W m) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then d x.1 x.2 y.2 else 0
def tp {ι : Type} (q : ℕ) (M : Matrix ι ι ℂ) : Matrix (Fin q → ι) (Fin q → ι) ℂ :=
  Matrix.of fun I J => ∏ i, M (I i) (J i)
def perm' (σ : Equiv.Perm (Fin q)) (w : Fin q → W) : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ :=
  Matrix.of fun I J => if (∀ i, (I i).1 = w i) ∧ J = I ∘ σ then 1 else 0
def PlacePermOperatorBicommutantSpan : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (m q : ℕ) (T : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ),
    (∀ Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ,
      (∀ (σ : Equiv.Perm (Fin q)) (w : Fin q → W), Z * perm' σ w = perm' σ w * Z) → T * Z = Z * T) →
    T ∈ Submodule.span ℂ (Set.range fun p : Equiv.Perm (Fin q) × (Fin q → W) => (perm' (m := m) p.1 p.2))
def PlacePermOperatorCommutantSpan : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (m q : ℕ) (Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ),
    (∀ (σ : Equiv.Perm (Fin q)) (w : Fin q → W), Z * perm' σ w = perm' σ w * Z) →
    Z ∈ Submodule.span ℂ {M | ∃ d : W → Matrix (Fin m) (Fin m) ℂ,
      (∀ w, d w ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧ M = tp q (blk d)}
end PositivityTheory.KB.BlockInvariants
end


