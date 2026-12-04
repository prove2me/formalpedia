-- Prove2me | solution 2 for P2M_GlobalTheory_SenCompare__D_mem_Ni_68d1a2f2b8a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:33:01.516784+00:00
-- url     : https://prove2.me/submissions/4746775c-e211-4d22-b1a2-59c45d8aba7b

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_a1.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SenWeights
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Definitions.hex_60.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInvMultOfIsGenWith
import Theorems.hex_23.hex_66.Thm_P2M_GlobalTheory_SenCompare__D_smulA_7a71ffd2725c
import Theorems.hex_21.hex_1c.Thm_P2M_GlobalTheory_SenCompare__A_letE_4dcecd1fd61c
import Theorems.hex_96.hex_e0.Thm_GlobalTheory_SenCompare_mem_Ni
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
open GlobalTheory GlobalTheory.SenCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc TensorProduct GlobalTheory.IndefiniteRowSideFullHecke
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace GlobalTheory.SenCompare
theorem _root_.solution {i : ZMod n} (g : W.Gam) {x : W.DD T} (hx : x ∈ SenWeightsAlt.Ni W T i) :
    W.γD T g x ∈ SenWeightsAlt.Ni W T i := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_Ni W T).1 hx
  refine (mem_Ni W T).2 ⟨⟨W.N_Γ T g x h1, fun δ hδ => ?_⟩, ?_⟩
  · rw [← W.γD_mul, mul_comm, W.γD_mul, h2 δ hδ]
  · rw [← γA_letE W g i, ← γD_smulA, h3]
end GlobalTheory.SenCompare
