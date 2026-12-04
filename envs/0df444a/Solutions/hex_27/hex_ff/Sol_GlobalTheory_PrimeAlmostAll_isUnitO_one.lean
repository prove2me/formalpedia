-- Prove2me | solution 1 for GlobalTheory.PrimeAlmostAll.isUnitO_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:12:27.441402+00:00
-- url     : https://prove2.me/submissions/6ba7a7a9-f512-46bb-aed2-e6bc37e7b212

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroCmElementLocalUnitAlmostAllStatement
import Definitions.hex_f1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFactorsLocalUnitsAlmostAllStatement
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalModelsUnsplitAlmostAllStatement
import Definitions.hex_92.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesLeadingMinorEqStatement
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinitePlacesNotPrimeToBaseFrameInvariants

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
open GlobalTheory GlobalTheory.PrimeAlmostAll
open Formalism.MainNotions.S.LocNG
namespace GlobalTheory.PrimeAlmostAll
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    {M : Formalism.MainNotions.S.Loc.Model F E} : IsUnitO M 1 :=
  ⟨one_mem _, 1, one_mem _, mul_one 1⟩
end GlobalTheory.PrimeAlmostAll
