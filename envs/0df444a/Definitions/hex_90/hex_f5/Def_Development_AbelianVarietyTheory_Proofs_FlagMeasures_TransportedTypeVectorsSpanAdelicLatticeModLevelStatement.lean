-- Prove2me | Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsSpanAdelicLatticeModLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsSpanAdelicLatticeModLevelStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T04:45:33.034906+00:00
-- url     : https://prove2.me/theorems/90f5dfbc-dc7f-508b-b325-9c412c21480a
-- title:
--   Transported Type Vectors Span Adelic Lattice Mod Level Statement
-- statement:
--   Definitions and structural lemmas for Transported Type Vectors Span Adelic Lattice Mod Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedTypeVectorsSpanAdelicLatticeModLevelStatement.lean

import Mathlib
import Definitions.hex_ed.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsSpanAdelicLatticeModLevel
import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


