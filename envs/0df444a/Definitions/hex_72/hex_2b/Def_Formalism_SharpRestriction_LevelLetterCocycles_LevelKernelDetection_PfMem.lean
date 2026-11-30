-- Prove2me | Definitions.hex_72.hex_2b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMem
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:32.58076+00:00
-- url     : https://prove2.me/theorems/722b5375-039e-51a5-921b-1b762f90e005
-- title:
--   Pf Mem
-- statement:
--   Definitions and structural lemmas for Pf Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMem.lean

import Definitions.hex_2b.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_LevBMemFil
import Definitions.hex_4b.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_EvaluationExpansionAtRoot
import Definitions.hex_9b.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_XPowDvdOfComponents
import Definitions.hex_50.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CombineProd
import Definitions.hex_9d.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PowerSeriesCancelBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03.K8
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
    {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n}
end Formalism.MainNotions.N.Ln03.Pf
end


