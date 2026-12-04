-- Prove2me | Definitions.hex_e0.hex_73.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistK
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_TwistK
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:55:54.832074+00:00
-- url     : https://prove2.me/theorems/e073808c-ccbe-5f9d-b09f-874a96d7db77
-- title:
--   Twist K
-- statement:
--   Definitions and structural lemmas for Twist K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistK.lean

import Mathlib
import Definitions.hex_cd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightGoodReductionAtPrime
import Definitions.hex_50.hex_a8.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct GlobalTheory.TwistTors
namespace UpperTheory.N.TwistK
section
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
end
end UpperTheory.N.TwistK
end


