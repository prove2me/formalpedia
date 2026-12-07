-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.ResBasicPf.resMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:56.278341+00:00
-- url     : https://prove2.me/submissions/87aac6f7-2f4d-4fa7-ad76-2129d322151e

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResBasicPf
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) : resMap R φ = (descH φ).hom' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
