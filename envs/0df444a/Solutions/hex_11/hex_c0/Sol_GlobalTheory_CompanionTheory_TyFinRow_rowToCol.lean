-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFinRow.rowToCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:06:04.468395+00:00
-- url     : https://prove2.me/submissions/177be675-ae1a-4740-b6fe-f3588f3cab7b

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_a5.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainIndependenceStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_CompanionTheory_TyFinRow_rowToCol_of
import Theorems.hex_90.hex_e6.Thm_GlobalTheory_T_chain_independence
import Theorems.hex_c2.hex_62.Thm_GlobalTheory_T_whittaker_symmetry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinRow
namespace GlobalTheory.CompanionTheory.TyFinRow
theorem _root_.solution : St.RowToCol := rowToCol_of GlobalTheory.T.whittaker_symmetry GlobalTheory.T.chain_independence
end GlobalTheory.CompanionTheory.TyFinRow
