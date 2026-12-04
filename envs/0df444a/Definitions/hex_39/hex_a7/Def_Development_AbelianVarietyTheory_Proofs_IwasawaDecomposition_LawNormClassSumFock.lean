-- Prove2me | Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:47:08.578454+00:00
-- url     : https://prove2.me/theorems/39a7236c-cbdf-5809-8d77-ac4c9b1dc364
-- title:
--   Law Norm Class Sum Fock
-- statement:
--   Definitions and structural lemmas for Law Norm Class Sum Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawNormClassSumFock.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
section ClassSum
variable {K : Type} [Field K] [NumberField K] [StarRing K] (C : CSD K)
end ClassSum
section Pair
variable {E K ι : Type} [Field E] [Field K] [StarRing K] [Fintype ι] {n : ℕ}
end Pair
end GlobalTheory.Mem.Col2


