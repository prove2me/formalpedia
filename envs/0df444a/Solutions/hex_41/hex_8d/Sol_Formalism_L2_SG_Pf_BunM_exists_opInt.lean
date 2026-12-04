-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunM.exists_opInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:20:45.57627+00:00
-- url     : https://prove2.me/submissions/6f1cc137-2d50-4ac7-9c9f-a1201d49288f

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_40.hex_5c.Thm_Formalism_MainNotions_LeviCoordinates_rrd_inner_vec
import Theorems.hex_76.hex_ff.Thm_Formalism_MainNotions_LeviCoordinates_rrd_int
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunM
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
namespace Formalism.L2.SG.Pf.BunM
theorem _root_.solution (π : G → (H →L[ℂ] H)) (hiso : ∀ g x, ‖π g x‖ = ‖x‖)
    (hmeas : ∀ x y, StronglyMeasurable fun g => ⟪x, π g y⟫_ℂ) (f : G → ℂ) (hf : Integrable f μ) :
    ∃ T : H →L[ℂ] H, ∀ x y : H, ⟪x, T y⟫_ℂ = ∫ g, f g * ⟪x, π g y⟫_ℂ ∂μ := by
  let L : H →ₗ[ℂ] H :=
    { toFun := fun v => rrd_vec μ π f v
      map_add' := fun a b => by
        unfold rrd_vec
        rw [← integral_add (rrd_int hiso hmeas hf a) (rrd_int hiso hmeas hf b)]
        congr 1; funext g; rw [map_add, smul_add]
      map_smul' := fun c a => by
        unfold rrd_vec
        rw [RingHom.id_apply, ← integral_smul]
        congr 1; funext g; rw [map_smul, smul_comm] }
  refine ⟨L.mkContinuous (∫ g, ‖f g‖ ∂μ) fun v => ?_, fun x y => ?_⟩
  · show ‖rrd_vec μ π f v‖ ≤ _
    unfold rrd_vec
    calc ‖∫ g, f g • π g v ∂μ‖ ≤ ∫ g, ‖f g‖ * ‖v‖ ∂μ := by
          refine norm_integral_le_of_norm_le (hf.norm.mul_const _) (Eventually.of_forall fun g => ?_)
          rw [norm_smul, hiso]
      _ = (∫ g, ‖f g‖ ∂μ) * ‖v‖ := integral_mul_const _ _
  · exact rrd_inner_vec hiso hmeas hf x y
end Formalism.L2.SG.Pf.BunM
