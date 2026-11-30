-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.inFr_one_ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:26:16.574972+00:00
-- url     : https://prove2.me/submissions/4f999273-406c-4c18-9796-06f09409f209

import Definitions.hex_86.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvOSmulO
import Definitions.hex_cc.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PhiSqPi0PowPowerSeries
import Theorems.hex_d9.hex_cc.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_ea_def
import Theorems.hex_bf.hex_f1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_cst_mul_ea
import Theorems.hex_e6.hex_38.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiBridge_cst_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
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
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
open PowerSeries
variable {W : LocWach PD LL O v n} (Br : PhiBridge W)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
theorem _root_.solution (a : ZMod n) (G F : PowerSeries O) :
    InFr W a 1 (Br.cst G) (ea Br a F) :=
  ⟨Br.cst (G * F), Br.cst_mem _, by rw [cst_mul_ea, ea_def]⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
