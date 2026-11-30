-- Prove2me | Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:00:14.165459+00:00
-- url     : https://prove2.me/theorems/36f668f4-b2d6-43d0-b6e6-8eeeb5d85595
-- title:
--   Ls Setres Split
-- statement:
--   Definitions and structural lemmas for Ls Setres Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/SplitPrimeCounts/LsSetresSplit.lean

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_49.hex_e8.Def_ReciprocityTheory_ReductiveGroups_PlaceCounting_RaySplA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
namespace Formalism.L2.SG.SplitPrimeNormLemmas.SplitG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.SplitPrimeNormLemmas.SplitG


