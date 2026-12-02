-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_ker_gsRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:48.070416+00:00
-- url     : https://prove2.me/submissions/579f308e-34fa-436c-ba34-92695447924b

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_90.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Restrict
import Theorems.hex_79.hex_77.Thm_GroundTheory_ProfCoh_maxUnramifiedOutside_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain
noncomputable section
universe u
variable {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  {S T U : Set (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : T ⊆ S) (σ : galUnramifiedOutside K Ω S) :
    σ ∈ (gsRes (Ω := Ω) h).ker ↔
      ∀ x : maxUnramifiedOutside K Ω T, σ ⟨x, maxUnramifiedOutside_mono h x.2⟩ =
        ⟨x, maxUnramifiedOutside_mono h x.2⟩ := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hσ x
    apply Subtype.val_injective
    have := gsRes_apply h σ x
    rw [hσ] at this
    exact this.symm
  · intro hσ
    apply AlgEquiv.ext
    intro x
    apply Subtype.val_injective
    rw [gsRes_apply, hσ x, AlgEquiv.one_apply]
end GroundTheory.ProfCoh
