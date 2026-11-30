-- Prove2me | Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:30:42.058891+00:00
-- url     : https://prove2.me/theorems/a55d02f4-bb8e-5bab-989c-10330884795d
-- title:
--   Almost Finite Module Bounded Torsion
-- statement:
--   Definitions and structural lemmas for Almost Finite Module Bounded Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFiniteModuleBoundedTorsion.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.AlmostFinite
universe w
variable {R : Type} [CommRing R]
def BS (c : R) (M : Type w) [AddCommGroup M] [Module R M] : Prop :=
  ∃ k : ℕ, (∀ (x : M) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0) ∧
    ∀ x : M, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0
section Base
variable {I : Ideal R} {c : R}
end Base
end GlobalTheory.CompanionTheory.AlmostFinite


