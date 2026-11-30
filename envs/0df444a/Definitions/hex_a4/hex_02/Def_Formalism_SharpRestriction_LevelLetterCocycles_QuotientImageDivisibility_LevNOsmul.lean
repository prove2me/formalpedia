-- Prove2me | Definitions.hex_a4.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevNOsmul
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevNOsmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:35:40.378134+00:00
-- url     : https://prove2.me/theorems/a402dcc8-4da7-559c-bd82-97a2b1e434f0
-- title:
--   Lev NOsmul
-- statement:
--   Definitions and structural lemmas for Lev NOsmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LevNOsmul.lean

import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_6d.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDN
import Definitions.hex_cc.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_NDlCoords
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
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
section Fam
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
end Fam
end Formalism.MainNotions.N.Pv.LocalLengthBound


