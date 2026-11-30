-- Prove2me | solution 1 for GlobalTheory.BaseABC.trD_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:01.992655+00:00
-- url     : https://prove2.me/submissions/ef84eb8a-b447-466e-bcf2-03e22a3d55e6

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaReductionBaseLatticeBounds
import Theorems.hex_67.hex_a1.Thm_GlobalTheory_BaseABC_trD_coe
import Theorems.hex_46.hex_ed.Thm_P2M_GlobalTheory_BaseABC__D_smulA_c5dc344c3ff2
import Theorems.hex_03.hex_f5.Thm_P2M_GlobalTheory_Present_RedLat__D_smulA_638003917c6e
import Theorems.hex_ac.hex_9a.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_ce49ee7cff76


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseABC
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀)
namespace GlobalTheory.BaseABC
theorem _root_.solution (T : LocLat G Qp LL O) (a : LetA O n₀) (x : ↥(DΔ W T)) :
    (trD W T (a • (x : W.DD T)) : W.DD T) = trA W a • (x : W.DD T) := by
  have h : trA W a = ∑ δ ∈ W.DelF, W.γA δ a := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [trD_coe, h, Finset.sum_smul]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [γD_smulA, x.2 δ hδ]
end GlobalTheory.BaseABC
