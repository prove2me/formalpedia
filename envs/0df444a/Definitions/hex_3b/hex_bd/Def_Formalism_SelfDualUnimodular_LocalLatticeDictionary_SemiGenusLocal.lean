-- Prove2me | Definitions.hex_3b.hex_bd.Def_Formalism_SelfDualUnimodular_LocalLatticeDictionary_SemiGenusLocal
-- name    : Formalism_SelfDualUnimodular_LocalLatticeDictionary_SemiGenusLocal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-24T15:11:47.486295+00:00
-- url     : https://prove2.me/theorems/3bbddffb-5c7e-4d93-806e-62df74039567
-- title:
--   Semi Genus Local
-- statement:
--   Definitions and structural lemmas for Semi Genus Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SelfDualUnimodular/LocalLatticeDictionary/SemiGenusLocal.lean

import Mathlib
import Definitions.hex_d9.hex_83.Def_Formalism_SelfDualUnimodular_LocalLatticeDictionary_SelfDualRestr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module
namespace Formalism.L2.SG.Pf.LatDictZ.Z0.SGC
open ReciprocityTheory.ChartRestriction.L3 ReciprocityTheory.ChartRestriction.L3.WA Formalism.L2.SG.Pf.LatDictZ.Z0.SGA Formalism.L2.SG.Pf.LatDictZ.Z0.SGB
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Formalism.L2.SG.Pf.LatDictZ.Z0.SGC


