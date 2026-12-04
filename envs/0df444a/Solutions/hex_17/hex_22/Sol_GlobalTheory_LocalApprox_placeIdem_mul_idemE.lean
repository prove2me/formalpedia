-- Prove2me | solution 1 for GlobalTheory.LocalApprox.placeIdem_mul_idemE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:22:02.622666+00:00
-- url     : https://prove2.me/submissions/09053b99-61f1-40b6-90f3-ef71cda321d8

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
namespace GlobalTheory.LocalApprox
theorem _root_.solution {s : Finset (HeightOneSpectrum (𝓞 D.host.F))} {v : HeightOneSpectrum (𝓞 D.host.F)}
    (h : v ∈ s) {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) :
    algebraMap (AF D.host.F) (AE D) ε * idemE D s = algebraMap (AF D.host.F) (AE D) ε := by
  obtain ⟨α, rfl, -, h0⟩ := hε
  unfold idemE
  rw [← map_mul, pairA_mul]
  congr 2
  apply af_ext D.host.F
  intro w
  rw [map_mul]
  by_cases hw : w = v
  · subst hw
    rw [evalV_indA_of_mem D.host.F h, mul_one]
  · rw [h0 w hw, zero_mul]
end GlobalTheory.LocalApprox
