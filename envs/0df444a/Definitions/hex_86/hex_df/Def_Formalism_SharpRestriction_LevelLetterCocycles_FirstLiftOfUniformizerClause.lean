-- Prove2me | Definitions.hex_86.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstLiftOfUniformizerClause
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_FirstLiftOfUniformizerClause
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:44:15.694958+00:00
-- url     : https://prove2.me/theorems/86df6c15-a71f-53e7-bd90-33832a317698
-- title:
--   First Lift Of Uniformizer Clause
-- statement:
--   Definitions and structural lemmas for First Lift Of Uniformizer Clause, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FirstLiftOfUniformizerClause.lean

import Definitions.hex_ab.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstLiftOfHypotheses
import Definitions.hex_b3.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RToolModDStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
end


