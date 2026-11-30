-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cores
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:57:59.322864+00:00
-- url     : https://prove2.me/submissions/438ca71e-57b5-48b3-89b6-ed598e2706bf

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity
import Theorems.hex_01.hex_8c.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_index_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatCores := by
  intro ℓ _ A B _ _ _ _ res cor d c hd hcr hB x ⟨k, hk⟩
  have h1 : ((ℓ : ℤ_[ℓ]) ^ c) • res x = 0 := hB _ ⟨k, by rw [← map_smul, hk, map_zero]⟩
  have h2 : d • (((ℓ : ℤ_[ℓ]) ^ c) • x) = 0 := by
    rw [← hcr, map_smul, h1, map_zero]
  have h3 := index_smul_mem (⊥ : Submodule ℤ_[ℓ] A) d hd _ (by simpa using h2)
  rw [pow_add, mul_smul]
  simpa using h3
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
