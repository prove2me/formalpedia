-- Prove2me | solution 1 for GlobalTheory.T.exists_frob_of_eisenstein_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:59:19.947567+00:00
-- url     : https://prove2.me/submissions/8a75b23d-af8a-4c1e-a4cf-6244263f15b9

import Mathlib
import Definitions.hex_79.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobFixOfEisenstein
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_23.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobFixOfEisensteinStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_7e.Thm_GlobalTheory_TameRecip_exists_frob_fix_of_eisenstein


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
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (E Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω]
    [Algebra E Ω] [IsAlgClosure E Ω] (art : Ideles E →* Gab E Ω), IsGlobalArtin art →
    ∀ (v : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A v →
    ∀ ϖ : 𝓞 E, ϖ ∈ v.asIdeal → ϖ ∉ v.asIdeal ^ 2 → ∀ π : Ω, π ^ (normV v - 1) = algebraMap E Ω (ϖ : E) →
    ∃ τ : G E Ω, IsFrob (F := E) A (normV v) τ ∧ τ π = π ∧
      ∀ c : (v.adicCompletion E)ˣ, (c : v.adicCompletion E) = (-1) ^ normV v * algebraMap E (v.adicCompletion E) (ϖ : E) →
        toAb E Ω τ⁻¹ = art (localIdele E v c) := by
  first | exact @GlobalTheory.TameRecip.exists_frob_fix_of_eisenstein | exact GlobalTheory.TameRecip.exists_frob_fix_of_eisenstein | (intros; apply GlobalTheory.TameRecip.exists_frob_fix_of_eisenstein <;> assumption)
end _root_.GlobalTheory.T
