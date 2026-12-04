-- Prove2me | Definitions.hex_7e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMultiplicityDvdFixFirstBlock
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMultiplicityDvdFixFirstBlock
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:06.235048+00:00
-- url     : https://prove2.me/theorems/7e334190-2f37-578b-85b2-944898537c39
-- title:
--   Pow Multiplicity Dvd Fix First Block
-- statement:
--   Definitions and structural lemmas for Pow Multiplicity Dvd Fix First Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowMultiplicityDvdFixFirstBlock.lean

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_65.hex_54.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_AlgebraMapBaseMemMaximalIdealIff
import Definitions.hex_67.hex_c0.Def_ReciprocityTheory_SemistableReduction_DetSubtypeCompAssociatedProd
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
namespace GlobalTheory.ChowSection
end GlobalTheory.ChowSection


