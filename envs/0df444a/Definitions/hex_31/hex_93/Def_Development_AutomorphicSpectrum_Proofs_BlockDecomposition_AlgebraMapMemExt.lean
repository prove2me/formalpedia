-- Prove2me | Definitions.hex_31.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapMemExt
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapMemExt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:32.420453+00:00
-- url     : https://prove2.me/theorems/3193b4f5-fdfe-57bb-85cf-4afc79c6ac00
-- title:
--   Algebra Map Mem Ext
-- statement:
--   Definitions and structural lemmas for Algebra Map Mem Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapMemExt.lean

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_07.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasisStatement
import Definitions.hex_c2.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltrationStatement
import Definitions.hex_37.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclotomicDividedPowerExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.PDAcyc
variable {B : Type} [CommRing B] {J : Ideal B}
noncomputable def qDer (Q : PDPoly B) (q : B) (ν : ℕ → B) : Q.P →ₗ[B] Q.P :=
  Q.e.constr B fun k ↦ (∑ i ∈ Finset.range k, q ^ i) • Q.e k +
    ∑ m ∈ Finset.range k, (ν (m + 1) * q ^ (k - (m + 1))) • Q.e (k - (m + 1))
end GlobalTheory.CompanionTheory.PDAcyc


