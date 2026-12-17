-- Prove2me | Definitions.hex_e0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricBalancedTensorsFiniteProjectiveRankDim
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricBalancedTensorsFiniteProjectiveRankDim
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:50:46.673364+00:00
-- url     : https://prove2.me/theorems/e0bc0287-53fc-5882-9077-b33a22deaac5
-- title:
--   Symmetric Balanced Tensors Finite Projective Rank Dim
-- statement:
--   Definitions and structural lemmas for Symmetric Balanced Tensors Finite Projective Rank Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricBalancedTensorsFiniteProjectiveRankDim.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigRank
import Definitions.hex_b5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedSymmetricLieTensorsFiniteProjectiveRankStatement
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisActionMatricesRingHomStatement
import Definitions.hex_c4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenEigenRankLevelSetIntegersActionStatement
import Definitions.hex_0f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRankInteriorEqSignatureStatement
import Definitions.hex_5b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAffineChartPreimageInteriorStatement
import Definitions.hex_f4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSignatureSumEqTwiceDimensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.BalProj
end GlobalTheory.BalProj


