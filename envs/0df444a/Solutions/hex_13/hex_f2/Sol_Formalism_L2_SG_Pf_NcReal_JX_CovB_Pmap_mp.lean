-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.Pmap_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:57:28.474947+00:00
-- url     : https://prove2.me/submissions/78aa00fd-ad74-4bf2-b90c-a747a90db5f1

import Mathlib
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_89.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BoxFundT
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution : MeasurePreserving (Pmap X) volume volume := by
  let e : {w : InfinitePlace D.host.F // w.IsReal} ≃ InfinitePlace X.B.I.F :=
    { toFun := fun w => (psiP X).symm w.1
      invFun := fun v => ⟨psiP X v, IsTotallyReal.isReal _⟩
      left_inv := fun w => Subtype.ext ((psiP X).apply_symm_apply w.1)
      right_inv := fun v => (psiP X).symm_apply_apply v }
  haveI : IsProbabilityMeasure (volume : Measure ({w : InfinitePlace D.host.F // w.IsComplex} → ℂ)) := by
    rw [volume_pi, Measure.pi_of_empty]
    infer_instance
  have h1 : MeasurePreserving (Prod.fst : mixedSpace D.host.F → ({w : InfinitePlace D.host.F // w.IsReal} → ℝ))
      volume volume := measurePreserving_fst
  have h2 := volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  convert h2.comp h1 using 1
  all_goals first
    | rfl
    | (funext x; rfl)
end Formalism.L2.SG.Pf.NcReal.JX.CovB
