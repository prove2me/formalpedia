-- Prove2me | Definitions.hex_b9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOrbit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOrbit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:23:18.352913+00:00
-- url     : https://prove2.me/theorems/b962a980-dcfc-5823-beef-3b55e699129f
-- title:
--   Eq Zero Of Orbit
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfOrbit.lean

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SmoothCyclic
open GlobalTheory.LowTypeDetermined
end GlobalTheory.SmoothCyclic


