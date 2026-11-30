-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.sup_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:45.256936+00:00
-- url     : https://prove2.me/submissions/6d31ff7a-c573-4d32-bc74-ea283878eddf

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution (h : (algebraMap A S).Etale) (h' : (algebraMap A S').Etale) :
    (algebraMap A (S ⊗[A] S')).Etale := by
  rw [RingHom.etale_algebraMap] at *
  exact Algebra.Etale.comp A S (S ⊗[A] S')
end LateralTheory.CohomologicalPurity.Hz
