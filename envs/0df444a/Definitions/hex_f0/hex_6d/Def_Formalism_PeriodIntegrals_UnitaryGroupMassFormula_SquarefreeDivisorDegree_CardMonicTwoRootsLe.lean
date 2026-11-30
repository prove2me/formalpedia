-- Prove2me | Definitions.hex_f0.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreeDivisorDegree_CardMonicTwoRootsLe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreeDivisorDegree_CardMonicTwoRootsLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T23:54:06.420584+00:00
-- url     : https://prove2.me/theorems/f06d7b58-6f78-44e6-984a-16e460056a2f
-- title:
--   Card Monic Two Roots Le
-- statement:
--   Definitions and structural lemmas for Card Monic Two Roots Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarefreeDivisorDegree/CardMonicTwoRootsLe.lean

import Definitions.hex_cc.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarefreeDivisorDegree_MonicFintype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
noncomputable section
namespace PI.SqfDivDeg.W
open Classical
def rts {g : ℕ} [Fact g.Prime] (f : (ZMod g)[X]) : Finset (ZMod g) :=
  univ.filter (fun c => f.IsRoot c)
end PI.SqfDivDeg.W


