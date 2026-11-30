-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo.EL_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:52:46.052502+00:00
-- url     : https://prove2.me/submissions/0f4bfd6e-b237-41d9-9403-8ee75e971758

import Definitions.hex_4f.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RepVVSmulA
import Definitions.hex_97.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffXSubCPowSelf
import Theorems.hex_5a.hex_53.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_cst_C__200969ac401d
import Theorems.hex_81.hex_60.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwo_EL_mulA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
open scoped TensorProduct
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O] (Br : PhiBridge W) (a : ZMod n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
theorem _root_.solution (x : O) (F : PowerSeries O) :
    algebraMap O W.EE x * EL Br a F = EL Br a (C x * F) := by
  rw [IsScalarTower.algebraMap_apply O (LetA O n) W.EE]
  exact EL_mulA Br a _ (C x) F (cst_C' Br x)
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwo
