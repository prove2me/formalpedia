-- Prove2me | solution 1 for GlobalTheory.T.inertia_pow_residueCard_sub_one_apply_of_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:07:12.064707+00:00
-- url     : https://prove2.me/submissions/fe82f1cc-5fb2-4b94-9e50-fffdf78f2675

import Mathlib
import Definitions.hex_43.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaPowResidueCardSubOneApplyOfPowMem
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_9e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaPowResidueCardSubOneApplyOfPowMemStatement
import Theorems.hex_c6.hex_b0.Thm_GlobalTheory_ine_pow_normV_sub_one_apply_of_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (v : HeightOneSpectrum (𝓞 E))
    (A : ValuationSubring Ω), IsPlaceOver A v → ∀ (w : E) (π : Ω), π ^ (normV v - 1) = algebraMap E Ω w →
    ∀ ρ ∈ Ine (F := E) A, (ρ ^ (normV v - 1)) π = π := by
  first | exact @GlobalTheory.ine_pow_normV_sub_one_apply_of_pow_mem | exact GlobalTheory.ine_pow_normV_sub_one_apply_of_pow_mem | (intros; apply GlobalTheory.ine_pow_normV_sub_one_apply_of_pow_mem <;> assumption)
end _root_.GlobalTheory.T
