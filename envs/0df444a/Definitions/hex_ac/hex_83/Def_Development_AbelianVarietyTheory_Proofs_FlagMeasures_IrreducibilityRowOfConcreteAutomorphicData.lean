-- Prove2me | Definitions.hex_ac.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IrreducibilityRowOfConcreteAutomorphicData
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IrreducibilityRowOfConcreteAutomorphicData
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T09:05:59.750801+00:00
-- url     : https://prove2.me/theorems/ac837a30-57fd-5738-87ab-10e32ff350da
-- title:
--   Irreducibility Row Of Concrete Automorphic Data
-- statement:
--   Definitions and structural lemmas for Irreducibility Row Of Concrete Automorphic Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IrreducibilityRowOfConcreteAutomorphicData.lean

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_e1.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GapClosed
import Definitions.hex_34.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountConstantsOfSiegelWeil
import Definitions.hex_b8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountClausesClosed
import Definitions.hex_e0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AllRowsAtRecord
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN Formalism.L2.GlobalTheoryTheory.AllJoin Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
namespace GlobalTheory.IrrRowConcrete
end GlobalTheory.IrrRowConcrete


