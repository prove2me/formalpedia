-- Prove2me | solution 1 for GlobalTheory.LocalApprox.idemE_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:50:07.365217+00:00
-- url     : https://prove2.me/submissions/5e0500bc-ab5a-46e3-82b0-d73bc76293de

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_ed.hex_9d.Thm_GlobalTheory_LocalApprox_indA_cons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
section Generic
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
end Generic
variable {D : D7}
private theorem pairA_zero_add' (F : Type) [Field F] [NumberField F] (a b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) :
    pairA F 0 (a + b) = pairA F 0 a + pairA F 0 b := by
  show ((0 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf F), a + b) = ((0 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf F) + 0, a + b)
  rw [add_zero]
end GlobalTheory.LocalApprox
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
namespace GlobalTheory.LocalApprox
theorem _root_.solution {s : Finset (HeightOneSpectrum (𝓞 D.host.F))} {v : HeightOneSpectrum (𝓞 D.host.F)} (h : v ∉ s) :
    idemE D (Finset.cons v s h) = idemE D {v} + idemE D s ∧ idemE D {v} * idemE D s = 0 := by
  obtain ⟨h1, h2⟩ := indA_cons D.host.F h
  constructor
  · unfold idemE
    rw [h1, pairA_zero_add', map_add]
  · unfold idemE
    rw [← map_mul, pairA_mul, h2]
    exact map_zero _
end GlobalTheory.LocalApprox
