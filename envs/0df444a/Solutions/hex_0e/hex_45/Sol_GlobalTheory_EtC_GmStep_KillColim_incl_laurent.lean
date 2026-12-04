-- Prove2me | solution 1 for GlobalTheory.EtC.GmStep.KillColim.incl_laurent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:05:51.731026+00:00
-- url     : https://prove2.me/submissions/b01091dd-8fec-4a5e-96d7-11dbda031d23

import Mathlib
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralStrictHenselianAcyclicFinitary
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentClassVanishesFinitelyGeneratedSubalgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.KillColim
namespace GlobalTheory.EtC.GmStep.KillColim
theorem _root_.solution (A S : Type) [CommRing A] [CommRing S] [Algebra A S] {t u : Finset S}
    (h : (t : Set S) ⊆ u) :
    (laurentMap (Subalgebra.inclusion (Algebra.adjoin_mono (R := A) h)).toRingHom).comp
        (laurentMap (algebraMap A (Algebra.adjoin A (t : Set S)))) =
      laurentMap (algebraMap A (Algebra.adjoin A (u : Set S))) := by
  rw [laurentMap_comp]
  congr 1
end GlobalTheory.EtC.GmStep.KillColim
