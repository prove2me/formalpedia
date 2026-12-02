-- Prove2me | solution 1 for GlobalTheory.EtC.indEt_of_forall_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:43.904083+00:00
-- url     : https://prove2.me/submissions/51ac616e-0f80-486f-866e-e242f0d04c02

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIndEtaleOfForallFinset
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Theorems.hex_05.hex_68.Thm_GlobalTheory_IndEtaleUnion_isIndEtale_of_forall_finset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct
open GlobalTheory GlobalTheory.EtC
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution (A O : Type) [CommRing A] [CommRing O] [Algebra A O]
    (h : ∀ s : Finset O, ∃ T : Subalgebra A O, Algebra.Etale A T ∧ (s : Set O) ⊆ T) : IndEt A O :=
  GlobalTheory.IndEtaleUnion.isIndEtale_of_forall_finset A O h
end GlobalTheory.EtC
