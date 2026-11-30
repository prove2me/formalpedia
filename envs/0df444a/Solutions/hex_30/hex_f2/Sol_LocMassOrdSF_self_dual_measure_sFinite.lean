-- Prove2me | solution 1 for LocMassOrdSF.self_dual_measure_sFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:58.701635+00:00
-- url     : https://prove2.me/submissions/c5fc8680-a9a0-4f04-9336-e2e8fd044ebc

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Theorems.hex_78.hex_f4.Thm_LocMassOrdSF_secondCountable_Fv
import Theorems.hex_f7.hex_c2.Thm_LocMassOrdSF_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_LocMassOrdSF_lc_tens
import Theorems.hex_76.hex_f2.Thm_LocMassOrdSF_t2_tensor_product
import Theorems.hex_9a.hex_7d.Thm_LocMassOrdSF_sc_tens
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSF
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix
open scoped TensorProduct
namespace LocMassOrdSF
theorem _root_.solution : LocMassOrdW.SdESF := by
  intro F E _ _ _ _ _ σ n J ψ v _ r
  unfold Formalism.L2.SG.LocVol.sdE
  split_ifs with h
  · haveI : FiniteDimensional F E := finDim_FE
    haveI : LocallyCompactSpace (Fv F v) := locallyCompact_Fv v
    haveI : SecondCountableTopology (Fv F v) := secondCountable_Fv v
    haveI : LocallyCompactSpace (Fv F v ⊗[F] E) := lc_tens (Fv F v)
    haveI : T2Space (Fv F v ⊗[F] E) := t2_tensor_product (Fv F v)
    haveI : SecondCountableTopology (Fv F v ⊗[F] E) := sc_tens (Fv F v)
    haveI := h.choose_spec.1
    infer_instance
  · infer_instance
end LocMassOrdSF
