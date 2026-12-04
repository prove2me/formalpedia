-- Prove2me | Definitions.hex_ed.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsSpanAdelicLatticeModLevel
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsSpanAdelicLatticeModLevel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:45:44.05187+00:00
-- url     : https://prove2.me/theorems/ed0c5e8a-991d-5ec6-92ad-cd3f872f7b71
-- title:
--   Transported Type Vectors Span Adelic Lattice Mod Level
-- statement:
--   Definitions and structural lemmas for Transported Type Vectors Span Adelic Lattice Mod Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedTypeVectorsSpanAdelicLatticeModLevel.lean

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTypeVectorsSpanFixedLatticeVectorModLevelStatement
import Definitions.hex_ca.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicEmbeddingBasisLiesInModuleStatement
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
namespace GlobalTheory.St.G.FrameSpan
end GlobalTheory.St.G.FrameSpan


