-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.relIndex_prodGrp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:42:08.493792+00:00
-- url     : https://prove2.me/submissions/6f58ba60-b229-4421-af0c-0e89522b54f5

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_44.hex_4f.Thm_GlobalTheory_DegCnt_MidLayer_relIndex_le_of_map
import Theorems.hex_ea.hex_eb.Thm_GlobalTheory_DegCnt_MidLayer_exists_gen_one
import Theorems.hex_8a.hex_6c.Thm_GlobalTheory_DegCnt_MidLayer_exists_gen
import Theorems.hex_f2.hex_42.Thm_GlobalTheory_DegCnt_MidLayer_smul_mem_prodGrp
import Theorems.hex_ab.hex_c4.Thm_GlobalTheory_DegCnt_MidLayer_relIndex_pi_const
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution [FiniteDimensional K V] {k : ℕ} {W : Submodule K V}
    (hW : Module.finrank K W ≤ k) {A : Submodule (𝓞 K) K} (hA : A.FG) {C : AddSubgroup K}
    (hC : C ≤ A.toAddSubgroup) (hCA : C.relIndex A.toAddSubgroup ≠ 0) {L M : Submodule (𝓞 K) V}
    (hM : M.FG) (hMW : ∀ x ∈ M, x ∈ W) (hML : M ≤ L)
    (hi : M.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    (prodGrp C M.toAddSubgroup).relIndex (prodGrp A.toAddSubgroup L.toAddSubgroup) ≠ 0 ∧
    (prodGrp C M.toAddSubgroup).relIndex (prodGrp A.toAddSubgroup L.toAddSubgroup) ≤
      C.relIndex A.toAddSubgroup ^ k * M.toAddSubgroup.relIndex L.toAddSubgroup := by
  classical
  have hCmem : ∀ t ∈ A, C.relIndex A.toAddSubgroup • t ∈ C := fun t ht =>
    AddSubgroup.nsmul_relIndex_mem C (show t ∈ A.toAddSubgroup from ht)
  have hMmem : ∀ l ∈ L, M.toAddSubgroup.relIndex L.toAddSubgroup • l ∈ M := fun l hl =>
    AddSubgroup.nsmul_relIndex_mem M.toAddSubgroup (show l ∈ L.toAddSubgroup from hl)
  obtain ⟨v, hvM, hv⟩ := exists_gen (C.relIndex A.toAddSubgroup) hCA k W hW M hM hMW
  let φ : (Fin k → K) →+ V := AddMonoidHom.mk' (fun t : Fin k → K => ∑ i, t i • v i)
    (by intro a b; simp [add_smul, Finset.sum_add_distrib])
  have hφ : ∀ t, φ t = ∑ i, t i • v i := fun t => rfl
  have h2 := relIndex_le_of_map φ (P₁ := AddSubgroup.pi Set.univ fun _ => A.toAddSubgroup)
    (Q₁ := AddSubgroup.pi Set.univ fun _ => C) (P := prodGrp A.toAddSubgroup M.toAddSubgroup)
    (Q := prodGrp C M.toAddSubgroup) ?_ ?_ ?_
  rotate_left
  · show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨t, ht, m, hm, rfl⟩
    obtain ⟨a, m', hm', he⟩ := hv m hm
    have e : t • m = φ (fun i => a i • t) + (C.relIndex A.toAddSubgroup • t) • m' := by
      rw [he, hφ, smul_add, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← algebraMap_smul K (a i) (v i), smul_smul, Algebra.smul_def, mul_comm]
      · rw [smul_comm t (C.relIndex A.toAddSubgroup) m', smul_assoc]
    rw [SetLike.mem_coe, e]
    refine AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_map.2 ⟨_, ?_, rfl⟩))
      (AddSubgroup.mem_sup_left (smul_mem_prodGrp (hCmem t ht) hm'))
    exact (AddSubgroup.mem_pi _).2 fun i _ => A.smul_mem (a i) ht
  · intro c hc
    rw [AddSubgroup.mem_comap, hφ]
    exact AddSubgroup.sum_mem _ fun i _ =>
      smul_mem_prodGrp ((AddSubgroup.mem_pi _).1 hc i (Set.mem_univ _)) (hvM i)
  · rw [relIndex_pi_const]
    exact pow_ne_zero _ hCA
  obtain ⟨x, hxA, hx⟩ := exists_gen_one (M.toAddSubgroup.relIndex L.toAddSubgroup) hi A hA
  have h1 := relIndex_le_of_map (DistribSMul.toAddMonoidHom V x) (P₁ := L.toAddSubgroup)
    (Q₁ := M.toAddSubgroup) (P := prodGrp A.toAddSubgroup L.toAddSubgroup)
    (Q := prodGrp A.toAddSubgroup M.toAddSubgroup) ?_ ?_ hi
  rotate_left
  · show AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨t, ht, l, hl, rfl⟩
    obtain ⟨a, t', ht', he⟩ := hx t ht
    have e : t • l = x • (a • l) + t' • (M.toAddSubgroup.relIndex L.toAddSubgroup • l) := by
      rw [he, add_smul, smul_assoc, smul_comm a x l, smul_assoc, smul_comm _ t' l]
    rw [SetLike.mem_coe, e]
    exact AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_map.2 ⟨a • l, L.smul_mem a hl, rfl⟩))
      (AddSubgroup.mem_sup_left (smul_mem_prodGrp ht' (hMmem l hl)))
  · intro m hm
    exact smul_mem_prodGrp hxA hm
  have hCM : prodGrp C M.toAddSubgroup ≤ prodGrp A.toAddSubgroup M.toAddSubgroup := by
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨t, ht, m, hm, rfl⟩
    exact ⟨t, hC ht, m, hm, rfl⟩
  have hAM : prodGrp A.toAddSubgroup M.toAddSubgroup ≤ prodGrp A.toAddSubgroup L.toAddSubgroup := by
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨t, ht, m, hm, rfl⟩
    exact ⟨t, ht, m, hML hm, rfl⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hCM hAM]
  refine ⟨mul_ne_zero h2.1 h1.1, Nat.mul_le_mul (h2.2.trans_eq ?_) h1.2⟩
  rw [relIndex_pi_const, Fintype.card_fin]
end GlobalTheory.DegCnt.MidLayer
