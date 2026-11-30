-- Prove2me | Definitions.hex_b2.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfE
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:49:37.351134+00:00
-- url     : https://prove2.me/theorems/b27a0867-2a87-4011-be87-18fee2d8bcf0
-- title:
--   SCoord Statement Pf E
-- statement:
--   Definitions and structural lemmas for SCoord Statement Pf E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfE.lean

import Definitions.hex_2a.hex_76.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE
open MvPolynomial
noncomputable section
def pdet {Ω : Type} [Field Ω] {n N : ℕ} {j0 : Fin (N + 1)} {B : Set {j // j ≠ j0}} (e : Fin n ≃ B)
    (a : {j // j ≠ j0} → B → Ω) : MvPolynomial (Fin n × {j // j ≠ j0}) Ω :=
  (Matrix.of fun i k : Fin n => ∑ j : {j // j ≠ j0}, X (i, j) * C (a j (e k))).det
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoE


