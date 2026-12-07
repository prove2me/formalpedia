-- Prove2me | Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:21.885486+00:00
-- url     : https://prove2.me/theorems/da7f17ca-4f2c-5df2-9191-26f91b0afa9a
-- title:
--   Statements Mean
-- statement:
--   Definitions and structural lemmas for Statements Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/StatementsMean.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsWitness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
def PeriodLatticeCM.Statement (_S : PrimeDiscriminant K) (F : CMFamily K) : Prop :=
  ∀ s : F.k →+* ℂ, ∃ L : PeriodPair,
    F.periodLattice s = L.lattice ∧ latticeEnd L = cmRing (F.restrict s)
def IdealInvArea.Statement (_S : PrimeDiscriminant K) : Prop :=
  ∀ (σ : K →+* ℂ) (L : PeriodPair), latticeEnd L = cmRing σ →
    ∀ 𝔞 : (Ideal (𝓞 K))⁰,
      latticeArea (idealLattice σ ↑(FractionalIdeal.mk0 K 𝔞)⁻¹ * L.lattice) =
        latticeArea L.lattice / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


