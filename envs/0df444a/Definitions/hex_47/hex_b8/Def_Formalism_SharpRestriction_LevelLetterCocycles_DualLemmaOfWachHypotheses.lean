-- Prove2me | Definitions.hex_47.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfWachHypotheses
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfWachHypotheses
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:37:14.247343+00:00
-- url     : https://prove2.me/theorems/47b81f65-d6bb-5a93-aac8-0c62700c25ea
-- title:
--   Dual Lemma Of Wach Hypotheses
-- statement:
--   Definitions and structural lemmas for Dual Lemma Of Wach Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DualLemmaOfWachHypotheses.lean

import Mathlib
import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
import Definitions.hex_6a.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_At0HomApply
import Definitions.hex_da.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DlOfQp
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.RouteD
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.RouteD


