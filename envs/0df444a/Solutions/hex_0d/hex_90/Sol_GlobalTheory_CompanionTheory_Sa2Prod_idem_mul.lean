-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Sa2Prod.idem_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:57:41.171148+00:00
-- url     : https://prove2.me/submissions/436998d7-8d66-49f7-a7c5-68369d5b61fd

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.Sa2Prod
theorem _root_.solution {T : Finset (HeightOneSpectrum (𝓞 F))} {d : AF F}
    (hd : IsPlacesIdem (Finset.univ : Finset (InfinitePlace F)) T d) : d * d = d := by
  refine Prod.ext ?_ ?_
  · have h1 : d.1 = 1 := funext fun w => hd.1 w (Finset.mem_univ w)
    change d.1 * d.1 = d.1
    rw [h1, one_mul]
  · refine RestrictedProduct.ext _ _ fun v => ?_
    change evalV F v (sndA F d) * evalV F v (sndA F d) = evalV F v (sndA F d)
    by_cases hv : v ∈ T
    · rw [hd.2.2.1 v hv, one_mul]
    · rw [hd.2.2.2 v hv, zero_mul]
end GlobalTheory.CompanionTheory.Sa2Prod
