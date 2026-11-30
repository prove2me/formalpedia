-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.BoxSteps.gram_measurable_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:47:32.076115+00:00
-- url     : https://prove2.me/submissions/acc8852d-8f01-45bc-b6e9-2e85411aa6b1

import Mathlib
import Definitions.hex_c7.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSBoxVolSk
import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdG
import Definitions.hex_f6.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_AdmCpt
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_51.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSBoxSteps
import Theorems.hex_54.hex_5e.Thm_PI_VolStabS_RestrProdG_map_gramR
import Theorems.hex_0e.hex_fa.Thm_PI_VolStabS_RestrProdG_map_inclR
import Theorems.hex_cd.hex_3f.Thm_PI_VolStabS_RestrProdG_t2_tensor_product
import Theorems.hex_fb.hex_3f.Thm_PI_VolStabS_continuous_gramR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.BoxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open Formalism.L2.SG.Pf.NcS.BoxVolSk
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.NcS.BoxSteps
theorem _root_.solution : GramMeas := by
  intro F E _ _ _ _ _ σ n J a T
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  refine ⟨?_, fun y hy => ?_, fun x hx v => ?_⟩
  · have : T2Space (Af F ⊗[F] E) := PI.VolStabS.RestrProdG.t2_tensor_product (Af F)
    have : T2Space (Matrix (Fin a) (Fin a) (Af F ⊗[F] E)) :=
      inferInstanceAs (T2Space (Fin a → Fin a → Af F ⊗[F] E))
    exact (isClosed_singleton.preimage
      (PI.VolStabS.continuous_gramR (Af F) σ J)).isOpen_compl.measurableSet
  · funext i j
    have h := congrArg (Algebra.TensorProduct.map (sndA F) (AlgHom.id F E))
      (congrFun (congrFun hy i) j)
    rw [PI.VolStabS.RestrProdG.map_gramR, Matrix.map_apply,
      PI.VolStabS.RestrProdG.map_inclR] at h
    rw [Matrix.map_apply]
    exact h
  · funext i j
    have h := congrArg (Algebra.TensorProduct.map (evalV F v) (AlgHom.id F E))
      (congrFun (congrFun hx i) j)
    rw [PI.VolStabS.RestrProdG.map_gramR, Matrix.map_apply,
      PI.VolStabS.RestrProdG.map_inclR] at h
    rw [Matrix.map_apply]
    exact h
end Formalism.L2.SG.Pf.NcS.BoxSteps
