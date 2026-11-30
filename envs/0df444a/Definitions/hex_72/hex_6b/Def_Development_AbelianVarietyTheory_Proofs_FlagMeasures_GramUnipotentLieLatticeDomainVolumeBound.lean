-- Prove2me | Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:53:14.961547+00:00
-- url     : https://prove2.me/theorems/726b675c-1b21-4b9b-8979-13237a18d62d
-- title:
--   Gram Unipotent Lie Lattice Domain Volume Bound
-- statement:
--   Definitions and structural lemmas for Gram Unipotent Lie Lattice Domain Volume Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
def conjMat (U : Matrix (Fin N) (Fin N) K) (R : Finset (Fin N × Fin N)) : Matrix R R K :=
  fun q q' => U⁻¹ q.1.1 q'.1.1 * U q'.1.2 q.1.2
section Cell
variable {Z U : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N × Fin N)}
def coRoots (R : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ q ∉ R
def eqMat {A : Type} [CommRing A] (Z : Matrix (Fin N) (Fin N) A) (T : Finset (Fin N × Fin N)) :
    Matrix {q : Fin N × Fin N // q.1 ≤ q.2} T A :=
  fun a q => Z a.1.1 q.1.1 * Z.adjugate q.1.2 a.1.2
end Cell
end GlobalTheory.LieCovol


