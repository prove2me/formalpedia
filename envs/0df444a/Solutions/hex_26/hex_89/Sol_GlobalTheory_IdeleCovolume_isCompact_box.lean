-- Prove2me | solution 1 for GlobalTheory.IdeleCovolume.isCompact_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:01:52.490054+00:00
-- url     : https://prove2.me/submissions/6135e7a8-9b6f-4c09-bbf3-31ce9fb4c3f8

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_67.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitOfSumEqZero
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.IdeleCovolume
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.IdeleCovolume
theorem _root_.solution (r : ℝ) :
    IsCompact {x : Ad E | (∀ w, ‖pInf E x w‖ ≤ r) ∧ ∀ v, pFin E x v ∈ v.adicCompletionIntegers E} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : InfinitePlace E => Metric.closedBall (0 : ℂ) r) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h2 := (h1.image (continuous_infEq E)).prod (GlobalTheory.AdeleCocompact.isCompact_integral E)
  have h3 : IsCompact (X := Ad E) _ := h2
  refine Eq.mpr (congrArg IsCompact (Set.ext fun x => ?_)) h3
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨pInf E x, fun w _ => mem_closedBall_zero_iff.2 (h w), (infEq E).apply_symm_apply _⟩, h'⟩
  · rintro ⟨⟨y, hy, e⟩, h'⟩
    refine ⟨fun w => ?_, h'⟩
    have : pInf E x = y := (infEq E).symm_apply_eq.2 e.symm
    rw [this]
    exact mem_closedBall_zero_iff.1 (hy w trivial)
end GlobalTheory.IdeleCovolume
