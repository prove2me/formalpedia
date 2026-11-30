-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.GenIsoSurjPf.etale_tensor_pairing_sections_locally_finite_sums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:39:16.193063+00:00
-- url     : https://prove2.me/submissions/d66e3f12-515b-423d-9760-8b89e2f3d361

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
import Theorems.hex_81.hex_28.Thm_P2M_LateralTheory_EtaleFoundations_GenIsoSurjPf_loc_mono__b7652ab8968d
import Theorems.hex_6c.hex_cd.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_isSum_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.GenIsoSurjPf
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTensorPairingSectionsLocallyFiniteSums := by
  intro R _ F G T μ hμ U y
  refine loc_mono' (hμ.1 U 0 y) fun V g ⟨x, hx⟩ => ?_
  obtain ⟨n, a, b, h⟩ := isSum_lift μ V x
  exact ⟨n, a, b, hx ▸ h⟩
end LateralTheory.EtaleFoundations.GenIsoSurjPf
