-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.TC.inFr_lE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:42:47.05339+00:00
-- url     : https://prove2.me/submissions/c6cd99b7-82f6-4e86-9b7e-80d7ca1a2ed1

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_4c.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsBis
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e2.hex_1e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitPi0InEE
import Theorems.hex_36.hex_35.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_lE_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.TC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.TC
theorem _root_.solution {a : ZMod n} {num den : LetA O n} {f : W.EE} (κ : ℕ) (h : InFr W a num den f) :
    InFr W a num den (lE W κ * f) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨u * lA W ^ κ, mul_mem hu (pow_mem (by unfold lA; exact natCast_mem _ _) _), ?_⟩
  rw [lE_eq, mul_left_comm, h, ← map_mul]
  congr 1
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.TC
