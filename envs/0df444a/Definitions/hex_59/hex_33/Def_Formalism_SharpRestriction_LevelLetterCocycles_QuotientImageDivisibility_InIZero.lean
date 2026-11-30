-- Prove2me | Definitions.hex_59.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_InIZero
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_InIZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:06:40.886849+00:00
-- url     : https://prove2.me/theorems/5933933b-51e3-5654-aa28-65f0a0f33cd1
-- title:
--   In IZero
-- statement:
--   Definitions and structural lemmas for In IZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/InIZero.lean

import Definitions.hex_ce.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemPreG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
section P4
variable (W : LocWach PD LL O v n)
end P4
section Pass4
variable (W : LocWach PD LL O v n)
end Pass4
end Formalism.MainNotions.N.Pv.LocalLengthBound


