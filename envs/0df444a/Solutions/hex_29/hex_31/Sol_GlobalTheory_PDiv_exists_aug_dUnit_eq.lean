-- Prove2me | solution 1 for GlobalTheory.PDiv.exists_aug_dUnit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:24.501703+00:00
-- url     : https://prove2.me/submissions/108d35a6-5833-469c-bb57-3c5a1d2f227c

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_94.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatiblePDivGroupLevelCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDivGroup
open scoped TensorProduct
open GlobalTheory GlobalTheory.PDiv
namespace GlobalTheory.PDiv
theorem _root_.solution {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A] (w : Cot R A) :
    ∃ a : A, Coalgebra.counit (R := R) a = 0 ∧ dUnit R a = w := by
  obtain ⟨x, rfl⟩ := (augIdeal R A).toCotangent_surjective w
  exact ⟨x, x.2, AugCot.d_coe _ x⟩
end GlobalTheory.PDiv
