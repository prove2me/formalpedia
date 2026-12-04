-- Prove2me | solution 1 for GlobalTheory.EtC.LaurentNoeth.mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:33:25.025303+00:00
-- url     : https://prove2.me/submissions/038aa4f2-b9d8-4661-adfb-5cde04c108d7

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_bc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactorStatement
import Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCohomologyVanishingOfNoetherianHenselian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentNoeth
attribute [local instance] Classical.propDecidable
variable {A : Type} [CommRing A]
namespace GlobalTheory.EtC.LaurentNoeth
theorem _root_.solution (u : A) (s : Finset A) {a : A} (ha : a ∈ insert u s) : a ∈ sub u s :=
  Algebra.subset_adjoin (Finset.mem_coe.2 ha)
end GlobalTheory.EtC.LaurentNoeth
