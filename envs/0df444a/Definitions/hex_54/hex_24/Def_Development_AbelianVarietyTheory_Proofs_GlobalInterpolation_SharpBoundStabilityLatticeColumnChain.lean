-- Prove2me | Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SharpBoundStabilityLatticeColumnChain
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SharpBoundStabilityLatticeColumnChain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:58:17.259869+00:00
-- url     : https://prove2.me/theorems/5424e54b-964a-5d77-8e3b-e632af45d6a3
-- title:
--   Sharp Bound Stability Lattice Column Chain
-- statement:
--   Definitions and structural lemmas for Sharp Bound Stability Lattice Column Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SharpBoundStabilityLatticeColumnChain.lean

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Definitions.hex_85.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLevelPrimePointModelRealisationStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLatticesStatement
import Definitions.hex_b5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPointKernelRealisedModelsStatement
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DilateLawPointKernelOfCoefficientKernelStatement
import Definitions.hex_65.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernelStatement
import Definitions.hex_3f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerneStatement
import Definitions.hex_7a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntPOfKerP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
namespace GlobalTheory.LvT.Built.Assemble
end GlobalTheory.LvT.Built.Assemble


