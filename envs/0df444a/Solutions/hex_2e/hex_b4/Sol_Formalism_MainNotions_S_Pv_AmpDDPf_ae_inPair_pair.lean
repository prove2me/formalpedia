-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.ae_inPair_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:53:10.811052+00:00
-- url     : https://prove2.me/submissions/6d93a769-cac2-4d7a-b576-1fd613f9a403

import Definitions.hex_7c.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight
import Definitions.hex_dc.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_AeInPairPair
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_e8.hex_65.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_mem_haarLieN
import Theorems.hex_e8.hex_fd.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_ae_mem_sk
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_15.hex_0c.Thm_PI_WBL_Eventually_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (L : LocBessel k r) : ∀ᵐ p ∂(pairMeas L), InPair L p := by
  haveI := L.hμW.1.1
  haveI := L.hμW'.1.1
  have hW := ae_mem_sk L.hμW.1
  have hW' := ae_mem_sk L.hμW'.1
  have hN : ∀ᵐ x ∂L.μN, of x ∈ Nset k r := ae_mem_haarLieN _
  have h1 : ∀ᵐ p ∂(L.μW.prod L.μN), of p.1 ∈ UWset k r L.z ∧ of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hW).and (Measure.quasiMeasurePreserving_snd.ae hN)
  have h2 : ∀ᵐ p ∂(L.μW'.prod L.μN), of p.1 ∈ UWset k r L.z' ∧ of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae hW').and (Measure.quasiMeasurePreserving_snd.ae hN)
  have h := (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)
  filter_upwards [h] with p hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
end Formalism.MainNotions.S.Pv.AmpDDPf
