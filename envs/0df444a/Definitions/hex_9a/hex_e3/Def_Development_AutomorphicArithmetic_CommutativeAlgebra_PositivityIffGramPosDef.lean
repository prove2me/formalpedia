-- Prove2me | Definitions.hex_9a.hex_e3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PositivityIffGramPosDef
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_PositivityIffGramPosDef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:18:56.835567+00:00
-- url     : https://prove2.me/theorems/9ae3c806-6d51-5832-9c1a-0b4e1790afe5
-- title:
--   Positivity Iff Gram Pos Def
-- statement:
--   Definitions and structural lemmas for Positivity Iff Gram Pos Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PositivityIffGramPosDef.lean

import Mathlib
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
import Definitions.hex_93.hex_ba.Def_Development_AutomorphicArithmetic_RealSpanData_RealData
import Definitions.hex_f9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRealTensorToProdMatrixAlgebrasInfPlaces
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_de.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PzIffPos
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix
open IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct Classical ComplexOrder
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKCx GlobalTheory.PELU
attribute [local instance] Over.cartesianMonoidalCategory
open UpperTheory.ComplexUniformization
def Pz {R : Type} [Ring R] [Algebra ℝ R] (t : R) : Prop :=
  ∃ s : Finset ℝ, (∀ l ∈ s, 0 < l) ∧
    Polynomial.aeval t (∏ l ∈ s, (Polynomial.X - Polynomial.C l)) = 0


