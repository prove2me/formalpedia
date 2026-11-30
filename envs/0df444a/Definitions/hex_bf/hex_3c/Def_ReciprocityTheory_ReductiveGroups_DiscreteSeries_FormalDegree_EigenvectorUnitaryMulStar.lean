-- Prove2me | Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:32:44.463614+00:00
-- url     : https://prove2.me/theorems/bf3c2f65-e7cd-4da3-a470-e3574bca2b67
-- title:
--   Eigenvector Unitary Mul Star
-- statement:
--   Definitions and structural lemmas for Eigenvector Unitary Mul Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/EigenvectorUnitaryMulStar.lean

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ea.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LeadingMinorConjDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
def wS {ε : Fin n → Bool} (z : PCoord ε → ℂ) {i : ℕ} (hi : i ≤ n)
    (S : {S : Finset (Fin n) // S.card = i}) : ℝ :=
  ‖(((pmat_isHermitian z).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).submatrix (Fin.castLE hi)
    (S.1.orderEmbOfFin S.2)).det‖ ^ 2
def yS {ε : Fin n → Bool} (z : PCoord ε → ℂ) (S : Finset (Fin n)) : ℝ := ∑ s ∈ S, pev z s
end ReciprocityTheory.ChartRestriction.DS


