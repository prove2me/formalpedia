-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ng_K_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:40.529128+00:00
-- url     : https://prove2.me/submissions/f15c2b2e-2e9f-4304-b966-c0c8fefa061e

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
import Theorems.hex_85.hex_4c.Thm_Formalism_MainNotions_KappaEndpoints_ng_zero
import Theorems.hex_ed.hex_cc.Thm_Formalism_MainNotions_KappaEndpoints_ng_term_split
import Theorems.hex_a6.hex_98.Thm_Formalism_MainNotions_KappaEndpoints_ng_span_base
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_a3.hex_c7.Thm_Formalism_MainNotions_BridgeLemma_Fj_r
import Theorems.hex_2d.hex_79.Thm_Formalism_MainNotions_BridgeLemma_NSet_apply_Fj
import Theorems.hex_52.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_NSet_inv
import Theorems.hex_3c.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_h_sub_left
import Theorems.hex_72.hex_db.Thm_Formalism_MainNotions_BridgeLemma_mem_NSet_of_mem_N
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_LocalModelPeriodLattices_nontrivial_E
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hP : P.PrimeTo) {d : Datum P} {t₁ t₂ : Term V M r} (h₁ : IsTermOver P d t₁) (h₂ : IsTermOver P d t₂)
    {w : V} (hw : w ∈ t₁.abelian₂) (ho : NgOrth P w) : w ∈ t₂.abelian₂ := by
  have hs := hP.1
  obtain ⟨_, _, ⟨n₁, hn₁, hf₁, hL₁⟩, _, _⟩ := h₁
  have h₂' := h₂
  obtain ⟨_, _, ⟨n₂, hn₂, hf₂, hL₂⟩, _, _⟩ := h₂'
  have hN₁ := mem_NSet_of_mem_N P.A hn₁
  have hN₂ := mem_NSet_of_mem_N P.A hn₂
  rw [hL₁] at hw
  obtain ⟨w0, hw0, rfl⟩ := hw
  change NgOrth P (n₁ w0) at ho

  have hperp : n₁ w0 ∈ H.perp (H.X P.A.f) := by
    intro x hx
    unfold HermSp.X at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ho.1 _
    | zero => rw [H.h_herm 0 _, H.h_zero_left, map_zero]
    | add x y _ _ hx hy => rw [H.h_herm (x + y) _, H.h_add_left, map_add, ← H.h_herm, ← H.h_herm, hx, hy, add_zero]
    | smul c x _ hx => rw [H.h_herm (c • x) _, H.h_smul_left, map_mul, ← H.h_herm, hx, mul_zero]
  have hx1 : w0 - n₁ w0 ∈ H.X P.A.f := by
    have := (NSet_inv P.A hN₁).2.2 _ hperp
    have e : (n₁⁻¹ : V ≃ₗ[E] V) (n₁ w0) = w0 := LinearEquiv.symm_apply_apply n₁ w0
    rwa [e] at this
  have hx2 : n₂ (n₁ w0) - n₁ w0 ∈ H.X P.A.f := hN₂.2.2 _ hperp
  have hx3 : n₂ (w0 - n₁ w0) ∈ H.X P.A.f := by
    rw [← Fj_r] at hx1 ⊢
    exact NSet_apply_Fj P.A hN₂ le_rfl hx1
  have hx : n₂ w0 - n₁ w0 ∈ H.X P.A.f := by
    have e : n₂ w0 - n₁ w0 = n₂ (w0 - n₁ w0) + (n₂ (n₁ w0) - n₁ w0) := by rw [map_sub]; abel
    rw [e]; exact Submodule.add_mem _ hx3 hx2
  have hu2 : n₂ w0 ∈ t₂.abelian₂ := by rw [hL₂]; exact ⟨w0, hw0, rfl⟩
  obtain ⟨m0, hm0, hk, hko⟩ := ng_term_split hP h₂ hu2
  have hXle : H.X P.A.f ≤ Submodule.span E (Set.range (Sum.elim P.A.f P.B.f)) := by
    unfold HermSp.X
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl a.castSucc, rfl⟩
  have hz : n₁ w0 - (n₂ w0 - m0) = 0 := by
    refine ng_zero (H := H) (Sum.elim P.A.f P.B.f) ?_ ?_ ?_
    · rw [ng_gram_base]
      exact IsUnit.mul (IsUnit.pow _ isUnit_one.neg) (ng_G_unit (by
        intro h0
        obtain ⟨_, y, _, hy⟩ := hP.2.1
        rw [h0, zero_mul] at hy
        have := Formalism.MainNotions.LocalModelPeriodLattices.nontrivial_E M.L
        exact zero_ne_one hy))
    · have e : n₁ w0 - (n₂ w0 - m0) = m0 - (n₂ w0 - n₁ w0) := by abel
      rw [e]
      exact Submodule.sub_mem _ (ng_span_base h₂ hm0) (hXle hx)
    · rintro (b | b)
      · rw [Sum.elim_inl, h_sub_left, ho.1, hko.1, sub_zero]
      · rw [Sum.elim_inr, h_sub_left, ho.2, hko.2, sub_zero]
  have : (n₁ : V → V) w0 = n₂ w0 - m0 := sub_eq_zero.1 hz
  show n₁ w0 ∈ t₂.abelian₂
  rw [this]; exact hk
end Formalism.MainNotions.KappaEndpoints
