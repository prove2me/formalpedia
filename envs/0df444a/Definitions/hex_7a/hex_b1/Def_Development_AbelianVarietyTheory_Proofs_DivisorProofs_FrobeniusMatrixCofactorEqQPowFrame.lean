-- Prove2me | Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixCofactorEqQPowFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixCofactorEqQPowFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:20:09.324765+00:00
-- url     : https://prove2.me/theorems/7ab1d0e8-e23b-5a49-bb53-5a15e46bfd10
-- title:
--   Frobenius Matrix Cofactor Eq QPow Frame
-- statement:
--   Definitions and structural lemmas for Frobenius Matrix Cofactor Eq QPow Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusMatrixCofactorEqQPowFrame.lean

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumps
import Definitions.hex_d1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpIffMultNeZero
import Definitions.hex_b7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLe
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
namespace GlobalTheory.WachPlace.FrameHeight
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD LL O v f)
end Generic
end GlobalTheory.WachPlace.FrameHeight
namespace GlobalTheory.WachPlace.FrameHeight
end GlobalTheory.WachPlace.FrameHeight
end


