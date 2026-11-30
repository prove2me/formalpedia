-- Prove2me | solution 1 for GroundTheory.ProfCoh.isUnramifiedIn_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T01:29:36.523799+00:00
-- url     : https://prove2.me/submissions/c375fd2b-6ab7-40e8-ba2e-fed72309f383

import Mathlib
import Definitions.hex_30.hex_92.Def_GroundTheory_ProfiniteCohomology_GaloisModules_FixedField
import Definitions.hex_fd.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_MaxUnramifiedOutside
import Definitions.hex_c1.hex_1f.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Ramification
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Theorems.hex_cb.hex_e3.Thm_GroundTheory_ProfCoh_isUnramifiedIn_iff_inertia
import Theorems.hex_57.hex_99.Thm_GroundTheory_ProfCoh_exists_finiteGalois_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain
open scoped Pointwise
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable [IsGalois F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    Algebra.IsUnramifiedIn (𝓞 ↥(⊥ : IntermediateField F Ω)) v.asIdeal := by
  obtain ⟨M, hM⟩ := exists_finiteGalois_le (⊥ : IntermediateField F Ω)
  rw [isUnramifiedIn_iff_inertia hM]
  intro Q _ _ σ _ x hx
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact σ.commutes a
end GroundTheory.ProfCoh
