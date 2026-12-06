-- Prove2me | Definitions.hex_b9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepCombinationPurePowerTrace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepCombinationPurePowerTrace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:43:42.383372+00:00
-- url     : https://prove2.me/theorems/b9afdf49-46e8-5459-9926-a512badb3f88
-- title:
--   Exists Poly Rep Combination Pure Power Trace
-- statement:
--   Definitions and structural lemmas for Exists Poly Rep Combination Pure Power Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPolyRepCombinationPurePowerTrace.lean

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_b3.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalDualModel
import Definitions.hex_d0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieTensorProductStatement
import Definitions.hex_1e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieExteriorSquareStatement
import Definitions.hex_01.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPowStatement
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
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
namespace GlobalTheory.GoodMetric.PureVirt
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {S : Type} [CommRing S] [Algebra ℝ S]
def Virt (m : ι → ℕ) (g : ℕ → Mat m S → S) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (ρ : J → PolyRep m) (c : J → ℝ),
    ∀ (A : Mat m S) (b : ℕ), ∑ j, c j • (ρ j).ptr b A = g b A
end GlobalTheory.GoodMetric.PureVirt
end


