-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.bkc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:48:35.074844+00:00
-- url     : https://prove2.me/submissions/1997d872-1cde-4acf-b058-851380a38390

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity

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
theorem _root_.solution : StatBKc := by
  intro O _ ϖ r Hr HD HV Z H0 _ _ _ _ _ _ _ _ _ _ io pr j q dl Hf hsq hkill hlift hker hdl b ⟨β, hβ, hb⟩
  obtain ⟨z, hz⟩ := hlift β (by rw [← hb, ← map_smul, hkill, map_zero])
  obtain ⟨h, hh⟩ := hker (b - q z) (by rw [map_sub, hsq, hz, hb, sub_self])
  refine ⟨z + dl h, ?_, ?_⟩
  · rw [map_add, hdl, add_zero, hz]; exact hβ
  · rw [map_add, ← hh]; abel
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
