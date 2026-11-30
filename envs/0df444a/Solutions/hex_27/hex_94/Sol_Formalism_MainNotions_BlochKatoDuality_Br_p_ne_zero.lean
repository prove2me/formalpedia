-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.p_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:14.198513+00:00
-- url     : https://prove2.me/submissions/044b05c0-8472-4577-bed7-a9b769f6fe17

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
variable (LL)
include LL
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution : ((PD.p : ℕ) : O) ≠ 0 := by
  intro h0
  have hQ : ((PD.p : ℕ) : Qp) ≠ 0 := by
    intro hq
    apply PD.not_mem_filtration_two
    have ht : PD.t = 0 := by
      apply PD.φ_inj
      rw [PD.t_φ, map_zero, hq, zero_smul]
    rw [ht, map_zero]
    exact (PD.Fil 2).zero_mem
  have hL : ((PD.p : ℕ) : LL) ≠ 0 := by
    rw [← map_natCast (algebraMap Qp LL)]
    exact (map_ne_zero _).mpr hQ
  apply hL
  rw [← map_natCast (algebraMap O LL), h0, map_zero]
end Formalism.MainNotions.BlochKatoDuality.Br
