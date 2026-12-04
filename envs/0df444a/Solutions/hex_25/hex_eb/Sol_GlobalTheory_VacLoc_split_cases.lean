-- Prove2me | solution 1 for GlobalTheory.VacLoc.split_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:06.49463+00:00
-- url     : https://prove2.me/submissions/ec1f1c73-49da-4d32-929e-baafdc1b331a

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserActionStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_7b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_85.hex_7b.Thm_GlobalTheory_PlaceDatum_placeIdem_eq
import Theorems.hex_a9.hex_d8.Thm_GlobalTheory_PlaceDatum_placeIdem_mul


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
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}
namespace GlobalTheory.VacLoc
theorem _root_.solution {a : AE D} (ha : IsSplitIdem D a) {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
    (hε : IsPlaceIdem D v ε) : a + cA D a = algebraMap (AF D.host.F) (AE D) ε ∨
      (a * algebraMap (AF D.host.F) (AE D) ε = 0 ∧ cA D a * algebraMap (AF D.host.F) (AE D) ε = 0) := by
  obtain ⟨a1, a2, v', ε', hε', a3⟩ := ha
  by_cases hv : v' = v
  · subst hv
    exact Or.inl (GlobalTheory.PlaceDatum.placeIdem_eq hε' hε ▸ a3)
  · have h0 : (a + cA D a) * algebraMap (AF D.host.F) (AE D) ε = 0 := by
      rw [a3, ← RingHom.map_mul, GlobalTheory.PlaceDatum.placeIdem_mul hε' hε hv, RingHom.map_zero]
    have h1 : a * algebraMap (AF D.host.F) (AE D) ε = 0 := by
      have : a = a * (a + cA D a) := by rw [mul_add, a1, a2, add_zero]
      rw [this, mul_assoc, h0, mul_zero]
    refine Or.inr ⟨h1, ?_⟩
    rwa [add_mul, h1, zero_add] at h0
end GlobalTheory.VacLoc
