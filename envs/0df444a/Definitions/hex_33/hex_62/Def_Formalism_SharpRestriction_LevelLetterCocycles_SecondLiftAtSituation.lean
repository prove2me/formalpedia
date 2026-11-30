-- Prove2me | Definitions.hex_33.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondLiftAtSituation
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_SecondLiftAtSituation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:53:05.017117+00:00
-- url     : https://prove2.me/theorems/3362bf60-0514-4bad-bb6e-aa806f349309
-- title:
--   Second Lift At Situation
-- statement:
--   Definitions and structural lemmas for Second Lift At Situation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondLiftAtSituation.lean

import Definitions.hex_50.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelMembershipPackage
import Definitions.hex_ac.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoboundaryMemInvariantCocycles
import Definitions.hex_99.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsLinearLiftOfFree
import Definitions.hex_c2.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationQuotientFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX InI)
open Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2I
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
end


