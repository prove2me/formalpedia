-- Prove2me | solution 1 for GlobalTheory.St.SpectralData.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:00.234377+00:00
-- url     : https://prove2.me/submissions/3895d2fe-3544-46e8-a8dd-3fabab803af9

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_ca.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayClosed
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JExistsAll
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatExistsOfForms0
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MExistsHolds
import Definitions.hex_de.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFunctionBlockExistsOfBesselCoef
import Definitions.hex_e0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusMatchHolds
import Definitions.hex_ca.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcExistsAll
import Definitions.hex_9f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LevelConjHolds
import Definitions.hex_db.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExistsHolds
import Definitions.hex_e6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RescaleStep3
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColDictCoreHolds
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FullExistsOfLocTied
import Definitions.hex_b5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnLevelStabTriv
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinXOfDecay
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalSetting
import Theorems.hex_77.hex_97.Thm_GlobalTheory_St_G_genusMatch_holds
import Theorems.hex_4d.hex_d8.Thm_GlobalTheory_St_G_hcExists_all
import Theorems.hex_9f.hex_64.Thm_GlobalTheory_St_G_levelConj_holds
import Theorems.hex_73.hex_ce.Thm_GlobalTheory_St_WittT_wittExists
import Theorems.hex_fa.hex_2a.Thm_GlobalTheory_jExists_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.ColDict
open GlobalTheory GlobalTheory.St GlobalTheory.St.SpectralData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.SpectralData
theorem _root_.solution {D : D7} (F : ∀ u, Formalism.L2.Forms.Forms0 D u)
    (X : HidaSetting D) (hK : X.LevelSubgroupCharacter) (hι : ∃ ιA, GlobalTheory.St.IsAdeleIso X ιA) (u : D.what₂.Word) :
    ∃ Tr : Transport X u (F u), LevelMatch X Tr hK := by
  obtain ⟨wt, hw⟩ := GlobalTheory.St.WittT.wittExists D X u
  obtain ⟨ιA, hι⟩ := hι
  obtain ⟨g0, hg0⟩ := GlobalTheory.St.G.genusMatch_holds D F X u wt ιA hw hι
  obtain ⟨h0, hL, hKm⟩ := GlobalTheory.St.G.levelConj_holds D F X hK u wt ιA g0 hw hι hg0
  choose hcf hcr using GlobalTheory.St.G.hcExists_all D F X u wt ιA h0 hw hι
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := GlobalTheory.jExists_all D F X u wt hw
  exact ⟨⟨wt, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ιA, hι.1, hι.2, h0, hcf, hcr, J, hJ1, hJ2, hJ3⟩, hL, hKm⟩
end GlobalTheory.St.SpectralData
