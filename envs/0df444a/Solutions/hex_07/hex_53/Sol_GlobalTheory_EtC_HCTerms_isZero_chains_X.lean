-- Prove2me | solution 1 for GlobalTheory.EtC.HCTerms.isZero_chains_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:26:25.125386+00:00
-- url     : https://prove2.me/submissions/66259c1c-293e-4f7e-ae7c-872c8bdac1ae

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.HCTerms
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC.HCTerms
theorem _root_.solution (E : Spc) (p : ℤ) (hp : 0 < p) : IsZero (((chains R).obj E).X p) := by
  apply HomologicalComplex.isZero_extend_X
  intro i h
  change -(i : ℤ) = p at h
  omega
end GlobalTheory.EtC.HCTerms
