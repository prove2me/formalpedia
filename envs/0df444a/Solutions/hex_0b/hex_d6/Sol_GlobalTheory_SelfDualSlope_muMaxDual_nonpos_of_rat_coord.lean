-- Prove2me | solution 1 for GlobalTheory.SelfDualSlope.muMaxDual_nonpos_of_rat_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:45.388416+00:00
-- url     : https://prove2.me/submissions/345f6efa-7b9e-4f48-b5a2-3c66939464ab

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlopeStatement
import Definitions.hex_ed.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeMajorant
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_0b.hex_34.Thm_Formalism_L2_DIV_frameOfSpec
import Theorems.hex_5d.hex_a1.Thm_Formalism_L2_DIV_stdFrameRatHerm
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_f6.hex_1c.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_rank_eq
import Theorems.hex_59.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_isSesq_comp
import Theorems.hex_96.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_iso_inv_dual
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt
import Theorems.hex_63.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_posAt_comp
import Theorems.hex_56.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_posAt_maj
import Theorems.hex_44.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_sesq_eq_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2f.hex_33.Thm_GlobalTheory_T_hermitian_self_dual_max_slope
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.SelfDualSlope
open Formalism.L2.GlobalTheoryTheory.HLatOps
namespace GlobalTheory.SelfDualSlope
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (K0 : Subfield K), IsCMSub K0 → ∀ v0 : InfinitePlace K, IsConjAt v0 → ∀ (A : HLat K) (n : ℕ) (H : Matrix (Fin n) (Fin n) K) (e : (Fin n → K) ≃ₗ[K] A.V) (M : Submodule (𝓞 K) (Fin n → K)), A.Good → 0 < A.rank → (∀ i j, H i j ∈ K0) → (∀ (v : InfinitePlace K) (i j : Fin n), Formalism.HermitianLatticesTheory.majAt A.b A.X v (e (Pi.single i 1)) (e (Pi.single j 1)) = v.embedding (H i j)) → A.L = M.map (e.toLinearMap.restrictScalars (𝓞 K)) → Formalism.HermitianLatticesTheory.dual (hform H) M ≤ M → A.muMaxDual ≤ 0 := by
  intro K _ _ _ _ K0 hK0 v0 hv0 A n H e M hG hr hH0 hgram hL hdual
  have hs : IsSesq (fun v (x y : Fin n → K) => Formalism.HermitianLatticesTheory.majAt A.b A.X v (e.toLinearMap x) (e.toLinearMap y)) :=
    isSesq_comp (isSesq_maj A.b A.X) e.toLinearMap
  have hg : ∀ v : InfinitePlace K, gramOf (Pi.basisFun K (Fin n))
      (fun (x y : Fin n → K) => Formalism.HermitianLatticesTheory.majAt A.b A.X v (e.toLinearMap x) (e.toLinearMap y)) =
      H.map v.embedding := by
    intro v
    ext i j
    simp only [gramOf, Matrix.of_apply, Pi.basisFun_apply, Matrix.map_apply]
    exact hgram v i j
  have hpos : ∀ v : InfinitePlace K, (H.map v.embedding).PosDef := by
    intro v
    rw [← hg v]
    exact posAt_comp A.b (Pi.basisFun K (Fin n)) (isSesq_maj A.b A.X) (posAt_maj A.b A.X hG.1)
      e.toLinearMap e.injective v
  have hX := Formalism.L2.DIV.stdFrameRatHerm K K0 n H hH0 hpos
  let B : HLat K := Formalism.L2.DIV.toHLat (Formalism.L2.DIV.stdFrame H) M
  let I : Iso B A :=
    { e := e
      map_L := hL.symm
      norm := by
        intro v x
        rw [normAt_eq_sqrt, normAt_eq_sqrt]
        congr 2
        have h1 := sesq_eq_sum hs (Pi.basisFun K (Fin n)) v x x
        have h2 := sesq_eq_sum (isSesq_maj (Pi.basisFun K (Fin n)) (Formalism.L2.DIV.stdFrame H))
          (Pi.basisFun K (Fin n)) v x x
        rw [gramOf_maj] at h2
        have h3 : ((Formalism.L2.DIV.stdFrame H v)⁻¹).conjTranspose * (Formalism.L2.DIV.stdFrame H v)⁻¹ =
          H.map v.embedding := (Formalism.L2.DIV.frameOfSpec n _ (hpos v)).2
        rw [h3] at h2
        rw [hg v] at h1
        exact h1.trans h2.symm }
  have hB : B.Good := I.symm.good hG
  have hlat : Submodule.IsLattice K M := ⟨hB.2.1, hB.2.2⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      subst h
      have h1 : B.rank = A.rank := I.rank_eq
      have h2 : B.rank ≤ Module.finrank K (Fin 0 → K) :=
        Submodule.finrank_le (R := K) (M := Fin 0 → K) _
      simp at h2
      omega
    · exact h
  have hmain := GlobalTheory.T.hermitian_self_dual_max_slope K K0 hK0 v0 hv0 n H _ hX M hlat hdual hn
  rw [← (iso_inv_dual K B A I hB).2.1]
  exact hmain
end GlobalTheory.SelfDualSlope
