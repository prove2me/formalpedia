-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GenSwap.fac_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:23:06.748818+00:00
-- url     : https://prove2.me/submissions/be86c63d-d774-46bf-9274-974cbcf9c543

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_86.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOneStatement
import Definitions.hex_a4.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReversedProductSameSubquotientsStatement
import Definitions.hex_4a.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericHasGenericIrreducibleSubquotientStatement
import Definitions.hex_6c.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductOfProductsAssociative
import Definitions.hex_75.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductPreservesSubquotientStatement
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
import Definitions.hex_e0.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapProductSegments
import Definitions.hex_2c.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityGenericProduct
import Definitions.hex_e4.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjective
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_4c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSwapProductGeneric
import Theorems.hex_79.hex_e0.Thm_GlobalTheory_CompanionTheory_BZSwap_fac_one
import Theorems.hex_a8.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_BZSwap_fac__one_b96f54da9119


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenSwap
open GlobalTheory.CompanionTheory.BZSwap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.GenSwap
theorem _root_.solution {h j : ℕ} (hj : j + 1 < h) (x : Fin h → IrrGL k) (i : Fin 2) :
    (fac hj x 1 : Fin 2 → IrrGL k) (Fin.rev i) = (fac' hj x 1 : Fin 2 → IrrGL k) i := by
  rw [fac_one hj x, fac'_one hj x]
  fin_cases i <;> rfl
end GlobalTheory.CompanionTheory.GenSwap
