-- Prove2me | Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:39:30.469504+00:00
-- url     : https://prove2.me/theorems/dec7b6af-f244-59e4-8afb-b3084cc0a3d0
-- title:
--   Dual Weight Vector Apply Eq Zero Of Ne Neg
-- statement:
--   Definitions and structural lemmas for Dual Weight Vector Apply Eq Zero Of Ne Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
section pairing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end pairing
section weights
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
end weights
section lattice
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
def Oval (O : Type*) [CommRing O] [IsDomain O] (c : KK O) : Prop := c ∈ Set.range (algebraMap O (KK O))
end lattice
end Formalism.MainNotions.G.ColumnFamilies


