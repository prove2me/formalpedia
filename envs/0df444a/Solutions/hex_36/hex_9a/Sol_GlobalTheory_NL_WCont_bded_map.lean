-- Prove2me | solution 1 for GlobalTheory.NL.WCont.bded_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:48:46.966468+00:00
-- url     : https://prove2.me/submissions/d63f281a-c23c-44b2-b38a-e1d7a289fcad

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_Cyc_Cont_bd_map
import Theorems.hex_22.hex_d7.Thm_GlobalTheory_Cyc_Cont_norm_OL
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
namespace GlobalTheory.NL.WCont
theorem _root_.solution (a : (↥(OL LL))⟦X⟧) : Bded (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) a) :=
  fun _ h0 h1 => ⟨1, bd_map _ (norm_OL l LL) h0 h1.le a⟩
end GlobalTheory.NL.WCont
