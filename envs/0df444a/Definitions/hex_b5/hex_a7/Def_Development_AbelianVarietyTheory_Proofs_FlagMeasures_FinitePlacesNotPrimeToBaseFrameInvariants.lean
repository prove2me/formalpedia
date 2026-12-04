-- Prove2me | Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinitePlacesNotPrimeToBaseFrameInvariants
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinitePlacesNotPrimeToBaseFrameInvariants
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:56:42.186057+00:00
-- url     : https://prove2.me/theorems/b5a7b9c2-0228-5843-9a58-186f984c076b
-- title:
--   Finite Places Not Prime To Base Frame Invariants
-- statement:
--   Definitions and structural lemmas for Finite Places Not Prime To Base Frame Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinitePlacesNotPrimeToBaseFrameInvariants.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroCmElementLocalUnitAlmostAllStatement
import Definitions.hex_f1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFactorsLocalUnitsAlmostAllStatement
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalModelsUnsplitAlmostAllStatement
import Definitions.hex_92.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesLeadingMinorEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PrimeAlmostAll
open Formalism.MainNotions.S.LocNG
end GlobalTheory.PrimeAlmostAll


