-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UGen.denI_upd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:53:29.061325+00:00
-- url     : https://prove2.me/submissions/c1b7137c-59af-49d3-9a44-f325e2bface6

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_8d.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_GenOfKiller
import Definitions.hex_af.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevAtOf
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
local notation "aev" => Polynomial.aeval (AlgHom.toLinearMap (W.γE W.gam) : Module.End O W.EE)
namespace Formalism.MainNotions.UnusedSlot80.UGen
theorem _root_.solution (H : ℕ → ℕ) (e s : ℕ) (hs : s < e) (x : ℤ) :
    denI W e (Function.update (fun t => -((H t : ℕ) : ℤ)) s x) =
      ps W s ^ (-x).toNat * ∏ t ∈ (Finset.range e).erase s, ps W t ^ H t := by
  unfold denI
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hs), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ht), neg_neg, Int.toNat_natCast]
end Formalism.MainNotions.UnusedSlot80.UGen
