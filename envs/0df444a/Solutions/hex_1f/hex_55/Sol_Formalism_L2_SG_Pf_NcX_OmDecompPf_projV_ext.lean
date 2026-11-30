-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.OmDecompPf.projV_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:39:16.451422+00:00
-- url     : https://prove2.me/submissions/ea501490-bc4e-458c-92ef-e68675e8d83b

import Mathlib
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplitSk
import Definitions.hex_34.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdSt
import Definitions.hex_45.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdA
import Definitions.hex_a6.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RestrProdG
import Definitions.hex_85.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RpAbsHolds
import Definitions.hex_57.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RPGlue
import Definitions.hex_b8.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_FiniteOnCompacts
import Definitions.hex_ad.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdm
import Definitions.hex_44.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoNuFin
import Definitions.hex_30.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoMeas
import Definitions.hex_84.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_AdmCpt
import Definitions.hex_7f.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXOmDecomp
import Theorems.hex_81.hex_d3.Thm_PI_VolStabW_AdmissibleCompactSupport_crd_projV
import Theorems.hex_c3.hex_59.Thm_PI_VolStabW_PositiveNearLattice_eq_sum_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.OmDecompPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.SG.Pf.NcX.SplitSk
open PI.VolStabW.PositiveNearLattice PI.VolStabW.TopoNuFin
open scoped TensorProduct ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
namespace Formalism.L2.SG.Pf.NcX.OmDecompPf
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) F E) {a M : ℕ} {x y : Fin a → Fin M → Af F ⊗[F] E}
    (h : ∀ v, projV v x = projV v y) : x = y := by
  funext i j
  rw [eq_sum_crd b (Af F) (x i j), eq_sum_crd b (Af F) (y i j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine FiniteAdeleRing.ext (K := F) fun v => ?_
  have e1 := PI.VolStabW.AdmissibleCompactSupport.crd_projV b x v i j k
  have e2 := PI.VolStabW.AdmissibleCompactSupport.crd_projV b y v i j k
  rw [← e1, ← e2, h v]
end Formalism.L2.SG.Pf.NcX.OmDecompPf
