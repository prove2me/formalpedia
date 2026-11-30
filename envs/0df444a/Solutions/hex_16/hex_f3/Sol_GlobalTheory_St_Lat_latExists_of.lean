-- Prove2me | solution 1 for GlobalTheory.St.Lat.latExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:32:46.101515+00:00
-- url     : https://prove2.me/submissions/8bc1b1a2-8e54-4df5-a5d3-d4a1d953bf7f

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_6d.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDefs
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsSat
import Definitions.hex_c3.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDiff
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_08.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LatExistsOfSteps
import Theorems.hex_51.hex_ea.Thm_GlobalTheory_St_Lat_satBasis_of
import Theorems.hex_77.hex_09.Thm_GlobalTheory_St_Lat_ddG_of
import Theorems.hex_15.hex_87.Thm_GlobalTheory_St_Lat_latExists_of_steps
import Theorems.hex_55.hex_e7.Thm_Formalism_L2_SG_Pf_LatEx_satBasisV_holds
import Theorems.hex_73.hex_0c.Thm_Formalism_L2_SG_Pf_LatEx_splitDiff_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
open GlobalTheory GlobalTheory.St GlobalTheory.St.Lat
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatEx
namespace GlobalTheory.St.Lat
theorem _root_.solution (hH : HypRep) (hU : Unram) (D : Formalism.BasicNotions.D7) (hI : IsoW D) : Formalism.L2.SG.SplitPrimeNormLemmas.LatExists D :=
  latExists_of_steps D (satBasis_of LatEx.satBasisV_holds) hH hI (ddG_of D hU LatEx.splitDiff_holds)
end GlobalTheory.St.Lat
