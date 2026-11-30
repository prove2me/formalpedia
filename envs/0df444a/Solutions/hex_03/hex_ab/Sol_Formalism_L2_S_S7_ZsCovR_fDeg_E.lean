-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovR.fDeg_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:47:37.023567+00:00
-- url     : https://prove2.me/submissions/64ee90a6-f6a8-4030-9ee5-48b7b9ecbed8

import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_90.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassRatioBoundPower
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
import Definitions.hex_38.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovR
import Theorems.hex_ea.hex_8b.Thm_Formalism_MainNotions_BridgeLevelGen_finrank_E
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovR
open NumberField Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.IwasawaCovolume
namespace Formalism.L2.S.S7.ZsCovR
theorem _root_.solution (I : AutInst) : Formalism.HermitianLatticesTheory.fDeg I.E = I.f := by
  have : IsTotallyComplex I.E := I.cm.cmUnram.1
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces I.E
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank I.E
  rw [IsTotallyComplex.nrRealPlaces_eq_zero] at h1 h2
  rw [Formalism.MainNotions.BridgeLevelGen.finrank_E] at h2
  unfold Formalism.HermitianLatticesTheory.fDeg
  omega
end Formalism.L2.S.S7.ZsCovR
