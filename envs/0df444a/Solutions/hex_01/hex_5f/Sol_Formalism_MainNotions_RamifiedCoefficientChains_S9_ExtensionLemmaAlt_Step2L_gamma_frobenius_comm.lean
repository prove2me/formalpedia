-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L.gamma_frobenius_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:24:24.286111+00:00
-- url     : https://prove2.me/submissions/40c82c83-ca51-46ca-8dff-a4ebb368dc83

import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective
import Definitions.hex_49.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsInIInPNPowSmulSubMap
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_42.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentOfFixed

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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX)
open Formalism.MainNotions.N.Pv.LocalLengthBound
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
theorem _root_.solution (x : W.DD T) : W.γ T (W.φD T x) = W.φD T (W.γ T x) := (W.φγ_comm T W.gam x).symm
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
