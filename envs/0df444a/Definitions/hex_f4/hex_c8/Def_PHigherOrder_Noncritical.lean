-- Prove2me | Definitions.hex_f4.hex_c8.Def_PHigherOrder_Noncritical
-- name    : PHigherOrder_Noncritical
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T20:29:38.089871+00:00
-- url     : https://prove2.me/theorems/f4c8e498-f6f4-4301-b0ce-038947137dbe
-- title:
--   Noncritical
-- statement:
--   Definitions and structural lemmas for Noncritical, from na0b and contributors's pinned Higher-order estimates for planar p-harmonic functions under the stated hypotheses development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/phigherorder-lean/blob/1ab3890a96c86ab99822d51d99058a81269c2262/PHigherOrder/Noncritical.lean

import Definitions.hex_d7.hex_cd.Def_PHigherOrder_BootstrapRound
import Definitions.hex_86.hex_a2.Def_PHigherOrder_CoeffFieldFromScalarBounds
import Definitions.hex_dd.hex_97.Def_PHigherOrder_DifferentiatedEqn
import Definitions.hex_f1.hex_ee.Def_PHigherOrder_DivFormSchauderInput
import Definitions.hex_20.hex_ad.Def_PHigherOrder_FluxFieldBootstrapRound
import Definitions.hex_38.hex_0d.Def_PHigherOrder_GradientFieldOrderShift
import Definitions.hex_82.hex_42.Def_PHigherOrder_GradientAnnulus
import Definitions.hex_a1.hex_a6.Def_PHigherOrder_PHarmRestrict
import Definitions.hex_4c.hex_bb.Def_PHigherOrder_PHarmWeakGradClassical
import Definitions.hex_81.hex_e2.Def_PHigherOrder_SmoothAwayFromCriticalInput
import Theorems.hex_39.hex_fd.Thm_BootstrapRound
import Theorems.hex_03.hex_93.Thm_CoeffFieldFromScalarBounds
import Theorems.hex_16.hex_27.Thm_DifferentiatedEqn
import Theorems.hex_a4.hex_9a.Thm_FluxFieldBootstrapRound
import Theorems.hex_09.hex_fd.Thm_GradientAnnulus
import Theorems.hex_6f.hex_c9.Thm_GradientFieldOrderShift
import Theorems.hex_75.hex_05.Thm_PHarmRestrict
import Theorems.hex_d9.hex_d5.Thm_PHarmWeakGradClassical

set_option autoImplicit false


