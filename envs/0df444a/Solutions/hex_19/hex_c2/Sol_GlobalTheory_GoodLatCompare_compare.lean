-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:47:47.037812+00:00
-- url     : https://prove2.me/submissions/d7bab51c-9515-4342-9d19-d1207123977b

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_7b.hex_41.Thm_GlobalTheory_GoodLatCompare_mLat_iff_wideB
import Theorems.hex_f7.hex_07.Thm_GlobalTheory_GoodLatCompare_narrowA_iff
import Theorems.hex_53.hex_1a.Thm_GlobalTheory_GoodLatCompare_mjLatticeRec_of_mLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
namespace GlobalTheory.GoodLatCompare
theorem _root_.solution :
    (MLat ↔ WideB) ∧ (∀ D, NarrowA D ↔ MjLatticeRec D) ∧ (MLat → ∀ D, MjLatticeRec D) :=
  ⟨mLat_iff_wideB, narrowA_iff, mjLatticeRec_of_mLat⟩
end GlobalTheory.GoodLatCompare
