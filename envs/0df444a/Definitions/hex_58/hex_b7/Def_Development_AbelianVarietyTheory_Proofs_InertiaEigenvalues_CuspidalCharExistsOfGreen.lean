-- Prove2me | Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T18:14:12.156109+00:00
-- url     : https://prove2.me/theorems/58b7740c-81c3-451b-925d-75748984f86a
-- title:
--   Cuspidal Char Exists Of Green
-- statement:
--   Definitions and structural lemmas for Cuspidal Char Exists Of Green, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalCharExistsOfGreen.lean

import Mathlib
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_25.Def_Formalism_UnipotentAdelicQuotients_CuspidalCharExists
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GreenExists
open Polynomial Formalism.D.Classical Formalism.CyclotomicNorms Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq
variable {g : ℕ} [hg : Fact g.Prime]
end GlobalTheory.GreenExists


