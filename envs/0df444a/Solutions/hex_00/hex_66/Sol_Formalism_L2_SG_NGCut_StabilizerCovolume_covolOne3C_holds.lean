-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.StabilizerCovolume.covolOne3C_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:17:27.935803+00:00
-- url     : https://prove2.me/submissions/5a899344-da01-41d9-80bb-5bfef5f9869d

import Mathlib
import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_5c.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartCG
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Definitions.hex_be.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOne3CHolds
import Theorems.hex_62.hex_7c.Thm_Formalism_L2_S_Pv_Chart_chartC_holds
import Theorems.hex_0b.hex_bb.Thm_Formalism_L2_SG_LatBAsm_Iq_ne
import Theorems.hex_35.hex_b6.Thm_Formalism_L2_SG_LatBAsm_exists_sigma
import Theorems.hex_81.hex_90.Thm_Formalism_L2_SG_LatBAsm_factor_q
import Theorems.hex_09.hex_c7.Thm_Formalism_L2_SG_LatBAsm_gS_odd
import Theorems.hex_cd.hex_50.Thm_Formalism_L2_SG_LatBAsm_prod_cfac
import Theorems.hex_0a.hex_c9.Thm_Formalism_L2_SG_LatBAsm_recov_congr
import Theorems.hex_97.hex_a6.Thm_Formalism_L2_SG_LatBAsm_recov_eq
import Theorems.hex_84.hex_13.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_covolOne3C_of
import Theorems.hex_bd.hex_f4.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_stabilizerLatticeCoordinates_of
import Theorems.hex_04.hex_6c.Thm_Formalism_L2_SG_Pf_BlockPermutation_X_of_st
import Theorems.hex_a2.hex_56.Thm_Formalism_L2_SG_Pf_StabIntLat_E_q
import Theorems.hex_c6.hex_5f.Thm_Formalism_L2_SG_Pf_StabIntLat_Psi_blk
import Theorems.hex_a5.hex_cb.Thm_Formalism_L2_SG_Pf_StabIntLat_Xmat_blk
import Theorems.hex_49.hex_1c.Thm_Formalism_L2_SG_Pf_StabIntLat_Xmat_coordX
import Theorems.hex_7a.hex_fb.Thm_Formalism_L2_SG_Pf_StabIntLat_Xmat_grD
import Theorems.hex_2c.hex_d0.Thm_Formalism_L2_SG_Pf_StabIntLat_Xmat_upU
import Theorems.hex_6e.hex_8d.Thm_Formalism_L2_SG_Pf_StabIntLat_blk_inv
import Theorems.hex_29.hex_a1.Thm_Formalism_L2_SG_Pf_StabIntLat_cf_mem
import Theorems.hex_39.hex_74.Thm_Formalism_L2_SG_Pf_StabIntLat_condX_iff
import Theorems.hex_09.hex_7c.Thm_Formalism_L2_SG_Pf_StabIntLat_coordX_Xmat
import Theorems.hex_4d.hex_1c.Thm_Formalism_L2_SG_Pf_StabIntLat_exists_of_coord
import Theorems.hex_46.hex_a0.Thm_Formalism_L2_SG_Pf_StabIntLat_gS_mul_qd
import Theorems.hex_36.hex_14.Thm_Formalism_L2_SG_Pf_StabIntLat_hgt_le
import Theorems.hex_d1.hex_4b.Thm_Formalism_L2_SG_Pf_StabIntLat_hgt_qbar
import Theorems.hex_51.hex_5e.Thm_Formalism_L2_SG_Pf_StabIntLat_hpr_lt
import Theorems.hex_1f.hex_59.Thm_Formalism_L2_SG_Pf_StabIntLat_lower_qbar
import Theorems.hex_3f.hex_bd.Thm_Formalism_L2_SG_Pf_StabIntLat_nat_mul_mem
import Theorems.hex_b5.hex_cb.Thm_Formalism_L2_SG_Pf_StabIntLat_qbar_qbar
import Theorems.hex_65.hex_8d.Thm_Formalism_L2_SG_Pf_StabIntLat_qd_le_dd
import Theorems.hex_0d.hex_9c.Thm_Formalism_L2_SG_Pf_StabIntLat_self_id
import Theorems.hex_72.hex_af.Thm_Formalism_L2_SG_Pf_StabIntLat_sg_dd
import Theorems.hex_c5.hex_86.Thm_Formalism_L2_SG_Pf_StabIntLat_sg_qd
import Theorems.hex_02.hex_59.Thm_Formalism_L2_SG_Pf_StabIntLat_sgq_qbar
import Theorems.hex_88.hex_49.Thm_Formalism_L2_SG_Pf_StabIntLat_sgq_sq
import Theorems.hex_be.hex_f3.Thm_Formalism_L2_SG_Pf_StabIntLat_unitCons
import Theorems.hex_75.hex_51.Thm_Formalism_L2_SG_Pf_StabIntLat_upper_qbar
import Theorems.hex_e1.hex_32.Thm_Formalism_L2_SG_Pf_StabIntSh_entryShape_iff
import Theorems.hex_3c.hex_c9.Thm_Formalism_L2_SG_Pf_StabIntSh_stabIntShape
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_6c.hex_2f.Thm_P2M_Formalism_L2_SG_LatBAsm__q_le_76145d23a06d
import Theorems.hex_58.hex_eb.Thm_P2M_Formalism_L2_SG_LatBAsm_relIndex__q_125f90a44562
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
namespace Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))
end Formalism.L2.SG.Pf.StabIntLat
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
namespace Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem twistC : TwistC D := by
  intro δ M hA hodd w y
  have hm : 2 * mOdd D = gS D + 1 := by unfold mOdd; obtain ⟨k, hk⟩ := hodd; omega
  have hm' : (1 : D.host.E) - 2 * (mOdd D : D.host.E) = -((gS D : ℕ) : D.host.E) := by
    have : ((2 * mOdd D : ℕ) : D.host.E) = ((gS D + 1 : ℕ) : D.host.E) := by rw [hm]
    push_cast at this; linear_combination -this
  have hEq := E_q w y
  have hτs : ∀ q, selfP w q → τA w q y = (mOdd D : D.host.E) * cf w y q := fun q h => by simp [τA, h]
  have hτu : ∀ q, ¬ selfP w q → upperM w q →
      τA w q y = sgq w (qbar w q) * D.conjF (-(y (qbar w q)) + cf w y (qbar w q)) := fun q h1 h2 => by
    simp [τA, h1, h2]
  have hτl : ∀ q, ¬ selfP w q → ¬ upperM w q → τA w q y = 0 := fun q h1 h2 => by simp [τA, h1, h2]
  have hΛs : ∀ q, selfP w q → ∀ z, z ∈ Λq w q ↔
      z ∈ ddPow D (hgt w q) ∧ z + sgq w q * D.conjF z ∈ qdPow D (hgt w q) := fun q h z => by
    simp only [Λq, h, if_true]; rfl
  have hΛu : ∀ q, ¬ selfP w q → upperM w q → ∀ z, z ∈ Λq w q ↔ z ∈ qdPow D (hgt w q) := fun q h1 h2 z => by
    simp only [Λq, Iq, h1, h2, if_false, not_true_eq_false, or_self]; rfl
  have hΛl : ∀ q, ¬ selfP w q → ¬ upperM w q → ∀ z, z ∈ Λq w q ↔ z ∈ ddPow D (hgt w q) := fun q h1 h2 z => by
    simp only [Λq, Iq, h1, h2, if_false, not_false_eq_true, or_true, if_true]; rfl
  have hup : ∀ q, ¬ selfP w q → upperM w q →
      y q - τA w q y = (Xmat w y - Psi w (Xmat w y)⁻¹) q.1.1 q.1.2 := by
    intro q h1 h2
    rw [hτu q h1 h2, hEq, sgq_qbar, neg_add_eq_sub]
  have hsq : ∀ q, ¬ selfP w q → ¬ selfP w (qbar w q) := fun q h1 h => h1 (by
    unfold selfP at h ⊢; rw [qbar_qbar] at h; exact h.symm)
  have hgc : ∀ q, (1 - 2 * (mOdd D : D.host.E)) * cf w y q ∈ qdPow D (hgt w q) ∨
      ¬ (cf w y q ∈ ddPow D (hgt w q)) := fun q => by
    by_cases hc : cf w y q ∈ ddPow D (hgt w q)
    · left; rw [hm', neg_mul]; exact (qdPow D _ : Submodule (𝓞 D.host.E) D.host.E).neg_mem (gS_mul_qd _ hc)
    · right; exact hc
  rw [condX_iff]
  constructor
  · rintro ⟨hy, hE⟩ q
    by_cases h1 : selfP w q
    · rw [hτs q h1, hΛs q h1]
      have hc := cf_mem w y q (fun p _ => hy p)
      refine ⟨(ddPow D _ : Submodule (𝓞 D.host.E) D.host.E).sub_mem (hy q) (nat_mul_mem _ (mOdd D) hc), ?_⟩
      have hqq : qbar w q = q := h1
      have hEq' := hEq q
      rw [hqq] at hEq'
      rw [self_id (sgq w q) (y q) (cf w y q) _ (mOdd D) (sgq_sq w q) (sgq_conj w q) hEq']
      have e1 := hE q
      have e2 : sgq w q * D.conjF ((Xmat w y - Psi w (Xmat w y)⁻¹) q.1.1 q.1.2) -
          (Xmat w y - Psi w (Xmat w y)⁻¹) q.1.1 q.1.2 ∈ qdPow D (hgt w q) :=
        (qdPow D _ : Submodule (𝓞 D.host.E) D.host.E).sub_mem (sg_qd w δ M hA (hgt_le w q) q e1) e1
      have e3 : (1 - 2 * (mOdd D : D.host.E)) * cf w y q ∈ qdPow D (hgt w q) := by
        rcases hgc q with h | h
        · exact h
        · exact absurd hc h
      exact (qdPow D _ : Submodule (𝓞 D.host.E) D.host.E).add_mem
        ((qdPow D _ : Submodule (𝓞 D.host.E) D.host.E).sub_mem
          ((qdPow D _ : Submodule (𝓞 D.host.E) D.host.E).add_mem e1 e2) (nat_mul_mem _ (mOdd D) e2)) e3
    · by_cases h2 : upperM w q
      · rw [hΛu q h1 h2, hup q h1 h2]; exact hE q
      · rw [hτl q h1 h2, sub_zero, hΛl q h1 h2]; exact hy q
  · intro ht
    have hy : ∀ q, y q ∈ ddPow D (hgt w q) := by
      have key : ∀ n, ∀ q, hgt w q = n → y q ∈ ddPow D (hgt w q) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro q hq
          have hlow : ∀ p, hgt w p < hgt w q → y p ∈ ddPow D (hgt w p) := fun p hp => ih _ (hq ▸ hp) p rfl
          by_cases h1 : selfP w q
          · have h3 := (hΛs q h1 _).1 (ht q)
            rw [hτs q h1] at h3
            have hc := cf_mem w y q hlow
            have := (ddPow D _ : Submodule (𝓞 D.host.E) D.host.E).add_mem h3.1 (nat_mul_mem _ (mOdd D) hc)
            rwa [sub_add_cancel] at this
          · by_cases h2 : upperM w q
            · have h3 := (hΛu q h1 h2 _).1 (ht q)
              rw [hτu q h1 h2] at h3
              obtain ⟨hp1, hp2⟩ := upper_qbar w h2
              have hyp : y (qbar w q) ∈ ddPow D (hgt w (qbar w q)) := by
                have := (hΛl _ hp1 hp2 _).1 (ht (qbar w q))
                rwa [hτl _ hp1 hp2, sub_zero] at this
              rw [hgt_qbar] at hyp
              have hcp := cf_mem w y (qbar w q) (fun p hp => hlow p (by rwa [hgt_qbar] at hp))
              rw [hgt_qbar] at hcp
              have hτ := sg_dd w δ M hA (hgt_le w q) (qbar w q)
                ((ddPow D _ : Submodule (𝓞 D.host.E) D.host.E).add_mem
                  ((ddPow D _ : Submodule (𝓞 D.host.E) D.host.E).neg_mem hyp) hcp)
              have := (ddPow D _ : Submodule (𝓞 D.host.E) D.host.E).add_mem (qd_le_dd _ h3) hτ
              rwa [sub_add_cancel] at this
            · have := (hΛl q h1 h2 _).1 (ht q)
              rwa [hτl q h1 h2, sub_zero] at this
      exact fun q => key _ q rfl
    have hG := Xmat_grD w y hy
    refine ⟨hy, ?_⟩
    have hB2 : IsBlockDiagonalMatrix w (Xmat w y - Psi w (Xmat w y)⁻¹) := fun a c h => by
      rw [Matrix.sub_apply, Xmat_blk w y a c h,
        Psi_blk w (blk_inv w (Xmat_upU w y) (Xmat_blk w y)) a c h, sub_self]
    have key2 : ∀ n, ∀ q, hgt w q = n →
        (Xmat w y - Psi w (Xmat w y)⁻¹) q.1.1 q.1.2 ∈ qdPow D (hgt w q) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro q hq
        have hU := unitCons w δ M hA (Xmat_upU w y) (Xmat_blk w y) hG q.2.1 (fun i j hij hh => by
          by_cases hb : blkOf w.1 i.val = blkOf w.1 j.val
          · exact ih _ (by rw [← hq]; exact hh) ⟨(i, j), hij, hb⟩ rfl
          · rw [hB2 i j hb]; exact FractionalIdeal.zero_mem _)
        have hPsiq : Psi w (Xmat w y - Psi w (Xmat w y)⁻¹) q.1.1 q.1.2 = sgq w q *
            D.conjF ((Xmat w y - Psi w (Xmat w y)⁻¹) (qbar w q).1.1 (qbar w q).1.2) := rfl
        rw [hPsiq] at hU
        by_cases h1 : selfP w q
        · have hqq : qbar w q = q := h1
          rw [hqq] at hU
          have hT := ((hΛs q h1 _).1 (ht q)).2
          rw [hτs q h1] at hT
          have hEq' := hEq q
          rw [hqq] at hEq'
          rw [self_id (sgq w q) (y q) (cf w y q) _ (mOdd D) (sgq_sq w q) (sgq_conj w q) hEq'] at hT
          have hc := cf_mem w y q (fun p _ => hy p)
          have e3 : (1 - 2 * (mOdd D : D.host.E)) * cf w y q ∈ qdPow D (hgt w q) := by
            rcases hgc q with h | h
            · exact h
            · exact absurd hc h
          set Ee := (Xmat w y - Psi w (Xmat w y)⁻¹) q.1.1 q.1.2 with hEe
          have h5 := (qdPow D (hgt w q) : Submodule (𝓞 D.host.E) D.host.E).sub_mem
            ((qdPow D (hgt w q) : Submodule (𝓞 D.host.E) D.host.E).add_mem
              ((qdPow D (hgt w q) : Submodule (𝓞 D.host.E) D.host.E).sub_mem hT e3) (nat_mul_mem _ (mOdd D) hU)) hU
          have eq : Ee + (sgq w q * D.conjF Ee - Ee) - (mOdd D : D.host.E) * (sgq w q * D.conjF Ee - Ee) +
              (1 - 2 * (mOdd D : D.host.E)) * cf w y q - (1 - 2 * (mOdd D : D.host.E)) * cf w y q +
              (mOdd D : D.host.E) * (sgq w q * D.conjF Ee - Ee) - (sgq w q * D.conjF Ee - Ee) = Ee := by ring
          rw [eq] at h5
          exact h5
        · by_cases h2 : upperM w q
          · rw [← hup q h1 h2]; exact (hΛu q h1 h2 _).1 (ht q)
          · have hpu := lower_qbar w h1 h2
            have hps := hsq q h1
            have hEp : (Xmat w y - Psi w (Xmat w y)⁻¹) (qbar w q).1.1 (qbar w q).1.2 ∈
                qdPow D (hgt w (qbar w q)) := by
              rw [← hup _ hps hpu]; exact (hΛu _ hps hpu _).1 (ht _)
            rw [hgt_qbar] at hEp
            have hs := sg_qd w δ M hA (hgt_le w q) q hEp
            have := (qdPow D _ : Submodule (𝓞 D.host.E) D.host.E).sub_mem hs hU
            rwa [sub_sub_cancel] at this
    exact fun q => key2 _ q rfl
end Formalism.L2.SG.Pf.StabIntLat
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem mem_stabInt_iff_X (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word)
    (w : Point D.host.E (D.R.rS + 1)) (β : GLR D) (hβ : IsLoUni (β : MatR D)) {b : MatR D} (hb : IsUpUni b)
    (hW : (β : MatR D) * ptMat w * b = ptMat w) :
    β ∈ stabInt D u u' δ M w ↔ CondX w ((ptMat w)⁻¹ * (β : MatR D) * ptMat w) := by
  rw [stabIntShape D δ M hA u u' w β]
  constructor
  · rintro ⟨-, b', hb', hW', hE⟩
    exact (entryShape_iff w hβ hb' hW').1 hE
  · intro h
    exact ⟨hβ, b, hb, hW, (entryShape_iff w hβ hb hW).2 h⟩
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
namespace Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))
theorem mem_stabInt_iff_twist (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ p, Agree δ M p) (hodd : Odd (gS D))
    (u u' : D.what₂.Word) (β : GLR D) (hβ : IsLoUni (β : MatR D)) {b : MatR D} (hb : IsUpUni b)
    (hW : (β : MatR D) * ptMat w * b = ptMat w) :
    β ∈ stabInt D u u' δ M w ↔
      ∀ q, coordX w ((ptMat w)⁻¹ * (β : MatR D) * ptMat w) q -
        τA w q (coordX w ((ptMat w)⁻¹ * (β : MatR D) * ptMat w)) ∈ Λq w q := by
  obtain ⟨-, hU, hB⟩ := X_of_st w hβ hb hW
  rw [mem_stabInt_iff_X δ M hA u u' w β hβ hb hW, ← Xmat_coordX w hU hB, coordX_Xmat]
  exact twistC δ M hA hodd w _
end Formalism.L2.SG.Pf.StabIntLat
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
namespace Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))
theorem trunc_eq {y y' : FreeE w → D.host.E} (q : FreeE w) (h : ∀ p, hpr w p < hpr w q → y p = y' p) :
    trunc w y (hgt w q) = trunc w y' (hgt w q) := by
  funext p
  unfold trunc
  split_ifs with hp
  · exact h p (hpr_lt w hp)
  · rfl
end Formalism.L2.SG.Pf.StabIntLat
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
namespace Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))
theorem τA_lowdep (q : FreeE w) {y y' : FreeE w → D.host.E} (h : ∀ p, hpr w p < hpr w q → y p = y' p) :
    τA w q y = τA w q y' := by
  unfold τA
  by_cases h1 : selfP w q
  · simp only [h1, if_true, cf, trunc_eq w q h]
  · by_cases h2 : upperM w q
    · obtain ⟨hp1, hp2⟩ := upper_qbar w h2
      have hlt : hpr w (qbar w q) < hpr w q := by
        unfold hpr; rw [hgt_qbar]; simp only [h2, hp2, if_true, if_false]; omega
      have hc : cf w y (qbar w q) = cf w y' (qbar w q) := by
        unfold cf
        rw [trunc_eq w (qbar w q) (fun p hp => h p (lt_trans hp hlt))]
      simp only [h1, h2, if_false, if_true, h _ hlt, hc]
    · simp only [h1, h2, if_false]
end Formalism.L2.SG.Pf.StabIntLat
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
namespace Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Main
theorem stabilizer_lattice_twisted_prod : Formalism.L2.SG.NGCut.StabilizerCovolume.StabilizerLatticeTwistedProduct := by
  intro D X Y u u' hg3 _hP t _ht _hG w _hw
  classical
  have hodd : Odd (Formalism.MainNotions.S.Lat.gS D) := gS_odd hg3
  obtain ⟨σι, hσι⟩ := exists_sigma X
  obtain ⟨v0⟩ : Nonempty (InfinitePlace X.B.I.F) := inferInstance
  refine ⟨hpr w, fun p => Units.mk0 (Iq w p) (Iq_ne w p), Λq w,
    fun p => (Λq w p).relIndex ((Iq w p : Submodule (𝓞 D.host.E) D.host.E)).toAddSubgroup,
    fun p y v => Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y)),
    σι, fun p q h => hpr_lt w h, hσι, fun p a ha => Λq_le w p ha, fun p => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    show (Λq w p).relIndex _ ≠ 0
    rw [relIndex_Λq]
    split_ifs
    · exact pow_ne_zero _ (Formalism.MainNotions.LocalModelPeriodLattices.gS_pos D).ne'
    · exact one_ne_zero
  · intro p x x' h
    show (fun v => Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) x))) =
      fun v => Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) x'))
    rw [τA_lowdep w p (fun q hq => recov_congr _ x x' q (h q hq))]
  · intro y
    constructor
    · rintro ⟨β, hβ, rfl⟩ p
      obtain ⟨hlo, b, hb, hW⟩ : ((β : Formalism.L2.SG.PairVal.GLR D)) ∈ Formalism.L2.SG.Pf.StabilizerIndexVolumes.StSet (ptMat w) := β.2
      have hmem := (mem_stabInt_iff_twist w Y.δ Y.M Y.agree hodd u u' (β : Formalism.L2.SG.PairVal.GLR D) hlo hb hW).mp hβ p
      have hrec : recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) (fun v p => Formalism.L2.SG.Pf.VolPinAsm.phiV X v
          (((ptMat w)⁻¹ * (((β : Formalism.L2.SG.PairVal.GLR D)) : Formalism.L2.SG.PairVal.MatR D) * ptMat w) p.1.1 p.1.2)) =
          coordX w ((ptMat w)⁻¹ * (((β : Formalism.L2.SG.PairVal.GLR D)) : Formalism.L2.SG.PairVal.MatR D) * ptMat w) := by
        funext q
        exact recov_eq _ v0 _ q _ (fun v => rfl)
      refine AddSubgroup.mem_map.mpr ⟨_, hmem, ?_⟩
      funext v
      show 1 * _ = _ - Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) _))
      rw [hrec, one_mul, map_sub]
      rfl
    · intro hy
      have hz : ∀ p, ∃ a : D.host.E, (∀ v, y v p = Formalism.L2.SG.Pf.VolPinAsm.phiV X v a) ∧
          a - τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y) ∈ Λq w p := by
        intro p
        obtain ⟨l, hl, he⟩ := AddSubgroup.mem_map.mp (hy p)
        refine ⟨τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y) + l, fun v => ?_, by simpa using hl⟩
        have hv := congrFun he v
        change 1 * Formalism.L2.SG.Pf.VolPinAsm.phiV X v l = y v p -
          Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y)) at hv
        rw [map_add]
        linear_combination -hv
      have hzv : ∀ p v, y v p = Formalism.L2.SG.Pf.VolPinAsm.phiV X v (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y p) := by
        intro p v
        obtain ⟨a, ha, -⟩ := hz p
        rw [recov_eq _ v0 y p a ha]
        exact ha v
      have hzL : ∀ p, recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y p -
          τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y) ∈ Λq w p := by
        intro p
        obtain ⟨a, ha, hl⟩ := hz p
        rw [recov_eq _ v0 y p a ha]
        exact hl
      obtain ⟨β, hlo, hup, hW, hX⟩ := exists_of_coord w (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y)
      refine ⟨⟨β, show β ∈ Formalism.L2.SG.Pf.StabilizerIndexVolumes.StSet (ptMat w) from ⟨hlo, _, hup, hW⟩⟩, ?_, ?_⟩
      · show β ∈ _
        rw [mem_stabInt_iff_twist w Y.δ Y.M Y.agree hodd u u' β hlo hup hW, hX, coordX_Xmat]
        exact hzL
      · funext v p
        show y v p = Formalism.L2.SG.Pf.VolPinAsm.phiV X v
          (((ptMat w)⁻¹ * ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * ptMat w) p.1.1 p.1.2)
        rw [hX, hzv p v]
        congr 1
        exact (congrFun (coordX_Xmat w _) p).symm
  · have := Formalism.MainNotions.LocalModelPeriodLattices.rdE_pos D
    unfold Formalism.BasicNotions.Host.ka Formalism.BasicNotions.Host.v
    exact div_nonneg (div_nonneg (div_nonneg Real.pi_pos.le (by linarith)) (Nat.cast_nonneg _)) Real.pi_pos.le
  · exact (Finset.prod_congr rfl fun p _ => factor_q X w p).trans (prod_cfac w)
end Main
end Formalism.L2.SG.LatBAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.StabilizerCovolume
theorem solution : Formalism.L2.SG.Pf.VolPinAsm.CovolOne3C := by
  exact covolOne3C_of Formalism.L2.S.Pv.Chart.chartC_holds (stabilizerLatticeCoordinates_of Formalism.L2.SG.LatBAsm.stabilizer_lattice_twisted_prod)
