-- Prove2me | Definitions.hex_a7.hex_2d.Def_ReciprocityTheory_SemistableReduction_SemiDegR
-- name    : ReciprocityTheory_SemistableReduction_SemiDegR
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:00:36.871049+00:00
-- url     : https://prove2.me/theorems/a72d1b66-6d7c-4cbb-a411-1f388b89ceea
-- title:
--   Semi Deg R
-- statement:
--   Definitions and structural lemmas for Semi Deg R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegR.lean

import Definitions.hex_ba.hex_4a.Def_ReciprocityTheory_SemistableReduction_SemiDegT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder
def IsAt {K : Type} [Field K] {r : ℕ} (i : Fin r) (x : Fin r → K) : Prop :=
  ∀ a, a ≠ i → x a = 0
end ReciprocityTheory.MultiplicativeHeights.SemiPt


