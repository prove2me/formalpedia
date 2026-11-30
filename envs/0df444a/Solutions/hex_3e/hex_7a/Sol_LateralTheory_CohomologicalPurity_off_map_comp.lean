-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.off_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:10.265138+00:00
-- url     : https://prove2.me/submissions/b70d6796-1605-4d43-9f4c-cd0563d6c056

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] (I : Ideal A) (g : A →+* R)
    (ψ : R →+* R') : off R' (I.map (ψ.comp g)) = Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ off R (I.map g) := by
  apply TopologicalSpace.Opens.ext
  ext p
  change ¬ (((I.map (ψ.comp g)) : Set R') ⊆ (show PrimeSpectrum R' from p).asIdeal) ↔
    ¬ (((I.map g) : Set R) ⊆ (PrimeSpectrum.comap ψ (show PrimeSpectrum R' from p)).asIdeal)
  rw [← Ideal.map_map, SetLike.coe_subset_coe, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap,
    PrimeSpectrum.comap_asIdeal]
end LateralTheory.CohomologicalPurity
