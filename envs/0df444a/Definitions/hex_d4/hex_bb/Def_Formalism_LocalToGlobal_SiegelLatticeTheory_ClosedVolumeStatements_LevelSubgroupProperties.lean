-- Prove2me | Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:09:26.647887+00:00
-- url     : https://prove2.me/theorems/d4bb0217-1c26-52a8-8571-7bac1142eb41
-- title:
--   Level Subgroup Properties
-- statement:
--   Definitions and structural lemmas for Level Subgroup Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/LevelSubgroupProperties.lean

import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_2f.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareSeriesSquareIntegrable
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_51.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsProj
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_90.hex_13.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesFinite
import Definitions.hex_eb.hex_f3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesMemLp
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_80.hex_03.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhSchurConv
import Definitions.hex_c5.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhConvProj
import Definitions.hex_6c.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhProdConv
import Definitions.hex_cd.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LatCountG
import Definitions.hex_3e.hex_04.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SymDist
import Definitions.hex_58.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ExpTri
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
namespace Formalism.L2.SG.Closed
section Fold
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
end Fold
section Count
def latSubEquiv (I : AutInst) (x : I.GA) : PI.LatCountG.Sub I x ≃ Formalism.L2.SG.LitS.Size.Sub I x where
  toFun s := ⟨s.j, s.j_pos, s.b, s.b_ind, s.B, s.B_lat, s.b_mem, s.B_span⟩
  invFun s := ⟨s.j, s.j_pos, s.b, s.b_ind, s.B, s.B_lat, s.b_mem, s.B_span⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Count
end Formalism.L2.SG.Closed


