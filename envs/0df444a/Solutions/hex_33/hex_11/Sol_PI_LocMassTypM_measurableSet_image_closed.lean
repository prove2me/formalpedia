-- Prove2me | solution 1 for PI.LocMassTypM.measurableSet_image_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:45:47.182812+00:00
-- url     : https://prove2.me/submissions/67dfe969-e48f-4b9e-a0cc-2d87a92d8a71

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Theorems.hex_aa.hex_e3.Thm_PI_LocMassTypM_lc_HA
import Theorems.hex_dc.hex_5d.Thm_PI_LocMassTypM_sc_HA
import Theorems.hex_72.hex_44.Thm_PI_LocMassTypM_continuous_smulTup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
namespace PI.LocMassTypM
theorem _root_.solution {a : ℕ} {C : Set (HA (Fv F v) σ J)} (hC : IsClosed C)
    (X : TupV (E := E) v n a) : MeasurableSet ((fun c : HA (Fv F v) σ J => c • X) '' C) := by
  haveI := lc_HA σ J v
  haveI := sc_HA σ J v
  obtain ⟨K, hK, hKU⟩ := IsSigmaCompact.image (continuous_smulTup σ J v X)
    (isSigmaCompact_univ.of_isClosed_subset hC (Set.subset_univ _))
  rw [← hKU]
  exact MeasurableSet.iUnion fun i => (hK i).measurableSet
end PI.LocMassTypM
