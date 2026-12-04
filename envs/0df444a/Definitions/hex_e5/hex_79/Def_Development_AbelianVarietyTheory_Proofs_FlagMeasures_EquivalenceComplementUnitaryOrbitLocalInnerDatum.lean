-- Prove2me | Definitions.hex_e5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivalenceComplementUnitaryOrbitLocalInnerDatum
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivalenceComplementUnitaryOrbitLocalInnerDatum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:30:03.045762+00:00
-- url     : https://prove2.me/theorems/e579bf5b-5a9c-5d63-a761-5caabc765404
-- title:
--   Equivalence Complement Unitary Orbit Local Inner Datum
-- statement:
--   Definitions and structural lemmas for Equivalence Complement Unitary Orbit Local Inner Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivalenceComplementUnitaryOrbitLocalInnerDatum.lean

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.OrbitRel
open Formalism.MainNotions.S.Loc ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
end GlobalTheory.OrbitRel


