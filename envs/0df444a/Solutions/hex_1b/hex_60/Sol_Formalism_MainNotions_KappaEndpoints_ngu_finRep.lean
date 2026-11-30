-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ngu_finRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:30:32.529143+00:00
-- url     : https://prove2.me/submissions/98d59e3a-5cfc-4c01-b897-a9fe9195572a

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_5c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_O_top
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_LocalModelPeriodLattices_algebraMap_mem_O
import Theorems.hex_5a.hex_8c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_measure_eq_relIndex_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.MainNotions.S.LocNG
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hOK : M.OK) (a : 𝒪[F]) (ha0 : (a : F) ≠ 0) : NguFinRep M (algebraMap F E (a : F)) := by
  have := hOK.loc
  have := hOK.char0
  have := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK M hOK
  have := hOK.borel
  have := hOK.haar.haar
  obtain ⟨hO, hC, -⟩ := Formalism.MainNotions.LocalModelPeriodLattices.O_top M.L
  obtain ⟨u, hu⟩ := (ha0.isUnit.map (algebraMap F E))
  let OO : AddSubgroup E := M.L.O.toAddSubgroup
  let am : E →+ E := AddMonoidHom.mulLeft (algebraMap F E (a : F))
  have haO : OO.map am ≤ OO := by
    rintro _ ⟨x, hx, rfl⟩
    exact M.L.O.mul_mem (Formalism.MainNotions.LocalModelPeriodLattices.algebraMap_mem_O M.L a) hx
  have hset : ((OO.map am : AddSubgroup E) : Set E) = (fun y => (u : E) * y) '' (M.L.O : Set E) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hu]; rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hu]; rfl⟩
  have haOo : IsOpen ((OO.map am : AddSubgroup E) : Set E) := by
    rw [hset]
    have h : (fun y => (u : E) * y) '' (M.L.O : Set E) = (fun y => ((u⁻¹ : Eˣ) : E) * y) ⁻¹' (M.L.O : Set E) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        show ((u⁻¹ : Eˣ) : E) * ((u : E) * z) ∈ M.L.O
        rw [← mul_assoc, Units.inv_mul, one_mul]; exact hz
      · intro hy
        exact ⟨_, hy, by show (u : E) * (((u⁻¹ : Eˣ) : E) * y) = y; rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    rw [h]
    exact hO.preimage (by fun_prop)
  have hN0 := (Formalism.MainNotions.LocalModelPeriodLattices.measure_eq_relIndex_mul M.mu (OO.map am) OO haO haOo hC).1
  have hfin : Finite (OO ⧸ (OO.map am).addSubgroupOf OO) := Nat.finite_of_card_ne_zero hN0
  refine ⟨OO ⧸ (OO.map am).addSubgroupOf OO, hfin, fun q => ((Quotient.out q : OO) : E), ?_⟩
  intro o ho
  refine ⟨QuotientAddGroup.mk (⟨o, ho⟩ : OO), ?_⟩
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk (⟨o, ho⟩ : OO) : OO ⧸ (OO.map am).addSubgroupOf OO)) :
      OO ⧸ (OO.map am).addSubgroupOf OO) = QuotientAddGroup.mk (⟨o, ho⟩ : OO) := QuotientAddGroup.out_eq' _
  have h2 := QuotientAddGroup.eq.1 h1
  obtain ⟨o', ho', he⟩ := AddSubgroup.mem_addSubgroupOf.1 h2
  refine ⟨o', ho', ?_⟩
  have he' : algebraMap F E (a : F) * o' =
      -((Quotient.out (QuotientAddGroup.mk (⟨o, ho⟩ : OO) : OO ⧸ (OO.map am).addSubgroupOf OO) : OO) : E) + o := he
  rw [he']; ring
end Formalism.MainNotions.KappaEndpoints
