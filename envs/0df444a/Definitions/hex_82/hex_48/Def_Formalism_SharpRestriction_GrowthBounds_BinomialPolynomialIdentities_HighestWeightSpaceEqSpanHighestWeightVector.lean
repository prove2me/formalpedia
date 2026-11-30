-- Prove2me | Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:48:30.631034+00:00
-- url     : https://prove2.me/theorems/8248a79c-176e-5dd4-a570-0d57cf1081b6
-- title:
--   Highest Weight Space Eq Span Highest Weight Vector
-- statement:
--   Definitions and structural lemmas for Highest Weight Space Eq Span Highest Weight Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/HighestWeightSpaceEqSpanHighestWeightVector.lean

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
section field
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end field
section lattice
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
end lattice
section gen
variable {n : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
end gen
end Formalism.MainNotions.G.ColumnFamilies


