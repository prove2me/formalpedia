-- Prove2me | solution 1 for GlobalTheory.T.whittaker_heredity_generic_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:10.624141+00:00
-- url     : https://prove2.me/submissions/984e4a04-53d8-4de4-b6e1-9323ff2c2bb5

import Mathlib
import Definitions.hex_2c.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityGenericProduct
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_0c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityGenericProductStatement
import Theorems.hex_c8.hex_4c.Thm_GlobalTheory_CompanionTheory_Leib_genericProdIff_of_whitHeredity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], WhitHeredity k → GenericProdIff k := by
  first | exact @GlobalTheory.CompanionTheory.Leib.genericProdIff_of_whitHeredity | exact GlobalTheory.CompanionTheory.Leib.genericProdIff_of_whitHeredity | (intros; apply GlobalTheory.CompanionTheory.Leib.genericProdIff_of_whitHeredity <;> assumption)
end _root_.GlobalTheory.T
