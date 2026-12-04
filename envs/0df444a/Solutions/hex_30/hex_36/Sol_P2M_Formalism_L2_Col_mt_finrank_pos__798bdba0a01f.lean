-- Prove2me | solution 1 for P2M_Formalism_L2_Col_mt_finrank_pos__798bdba0a01f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:13:35.253668+00:00
-- url     : https://prove2.me/submissions/8858b367-2fe5-404e-9446-be9a7defc4e8

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_d8.hex_75.Thm_Formalism_L2_Col_nz_lamPar_ev
import Theorems.hex_43.hex_12.Thm_Formalism_L2_Col_nz_lamQ_ev
import Theorems.hex_99.hex_8e.Thm_Formalism_L2_Col_nz_form_pos
import Theorems.hex_e3.hex_f9.Thm_Formalism_L2_Col_nz_chiAt_sgn
import Theorems.hex_30.hex_21.Thm_Formalism_L2_Col_XiSign_prod
import Theorems.hex_69.hex_59.Thm_Formalism_L2_Col_nz_two_primes
import Theorems.hex_cb.hex_af.Thm_Formalism_L2_Col_HPar_mono
import Theorems.hex_5f.hex_35.Thm_Formalism_L2_Col_nz_r_pos
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_8b.hex_67.Thm_Formalism_L2_Col_mtOk
import Theorems.hex_ac.hex_a4.Thm_Formalism_L2_Col_nV_pos
import Theorems.hex_4e.hex_2f.Thm_Formalism_L2_Col_nzExt_ne_zero
import Theorems.hex_d0.hex_e0.Thm_Formalism_L2_Col_nz_ge_of_fix
import Theorems.hex_82.hex_f5.Thm_Formalism_L2_Col_nz_lamV_const
import Theorems.hex_1b.hex_0c.Thm_Formalism_L2_Col_nz_rhoVr_perm
import Theorems.hex_aa.hex_14.Thm_Formalism_L2_Col_uniUT_eq_HPar
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hW : W.Ok) (hg : ∀ i, 2 * X.f + 1 < Pr.g i)
    (hξ : XiSign Pr sel (mu : Chr X.F X.E X.K)) (P : LevFam X.E X.K R.r Pr.vGs) (hP : ∀ w, (P w).H ≤ HU _ R.r)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ R.m)
    (hpar : ∀ a : Fin R.nV, R.r ≤ a.val → Even (∑ τ, (W.lamV j τ).w (posV R j a))) :
    0 < finrank X.K (MtV W Ch sel mu P j) := by
  have : NeZero R.nV := ⟨(nV_pos R).ne'⟩
  obtain ⟨w1, h1, w2, h2, hne⟩ := nz_two_primes hX hPr
  have m1 : w1 ∈ Pr.vGs := Finset.mem_union_left _ h1
  have m2 : w2 ∈ Pr.vGs := Finset.mem_union_right _ h2
  let W1 : rowSG Pr sel mu := ⟨w1, Finset.mem_union_left _ m1⟩
  let W2 : rowSG Pr sel mu := ⟨w2, Finset.mem_union_left _ m2⟩
  refine nz_form_pos (mtVal W j _) (mtTy Ch sel mu P j).inv (mtOk W Ch sel mu hX P j) hX (posV R j) [R.t]
    ⟨0, nV_pos R⟩ (nz_r_pos R) W1 W2 (fun h => hne (congrArg Subtype.val h)) (hPr.g_prime 0) (hPr.g_prime 1) (hPr.g_mem h1)
    (hPr.g_mem h2) (hg 0) (hg 1) ?_ ?_ (nzExt X.K (W.lamV j)) (nzExt_ne_zero _ _) ?_ ?_
  · show (mtTy Ch sel mu P j W2).H ≤ _
    rw [mtTy, LevFam.glue_of_mem _ _ W2 m2, uniUT_eq_HPar (r_le_nV R)]
    exact HPar_mono _ _ (hP _)
  · show (mtTy Ch sel mu P j W1).H ≤ _
    rw [mtTy, LevFam.glue_of_mem _ _ W1 m1]
    exact HPar_le _ _ _
  · intro s γ hfix hco hγ
    show rhoVr X.emb (W.lamV j) (ufGL X.E _ γ) (nzExt X.K (W.lamV j)) = _
    rw [hγ]
    have hx : ∀ x, (posV R j * s * (posV R j)⁻¹) x = posV R j (s ((posV R j)⁻¹ x)) := fun _ => rfl
    have hx' : ∀ x, posV R j ((posV R j)⁻¹ x) = x := fun x => by simp
    apply nz_rhoVr_perm
    · intro τ x
      rw [hx]
      by_cases hb : ((posV R j)⁻¹ x).val < R.r
      · rw [hfix _ hb, hx']
      · rw [nz_lamV_const hW hj1 hj2 τ _ _ ((nz_ge_of_fix s hfix _).mpr (Nat.not_lt.mp hb)) (Nat.not_lt.mp hb), hx']
    · intro x hne'
      rw [hx] at hne'
      have hb : ¬ ((posV R j)⁻¹ x).val < R.r := fun hb => hne' (by rw [hfix _ hb, hx'])
      have := hpar _ (Nat.not_lt.mp hb)
      rwa [hx'] at this
  · intro s h hfix hco hh
    obtain ⟨ε, hε⟩ := nz_lamQ_ev (K := X.K) (a := R.r) (b := R.t) (le_refl R.nV) s hfix
    have key : ∀ w : rowSG Pr sel mu, ((mtTy Ch sel mu P j).inv w).ev (h.1 w) =
        (if w.1 ∈ Pr.vGs then (1 : X.Kˣ) else resChar (mu : Chr X.F X.E X.K) w.1 (sgnU _ ε))⁻¹ := by
      intro w
      rw [hh w]
      show ((mtTy Ch sel mu P j w).inv).ev _ = _
      rw [Lev.inv_ev]
      by_cases hw : w.1 ∈ Pr.vGs
      · rw [if_pos hw, mtTy, LevFam.glue_of_mem _ _ w hw]
        show (((⟨HPar _ _ (r_le_nV R) [R.t] (P ⟨w.1, hw⟩).H,
          lamPar (r_le_nV R) [R.t] (P ⟨w.1, hw⟩).lam fun _ => chiAt Ch ⟨w.1, hw⟩ (j - 1)⟩ : Lev _ X.K _).inv).ev _)⁻¹ = 1⁻¹
        rw [Lev.inv_ev, nz_lamPar_ev _ _ _ _ _ s hfix hco (fun _ => nz_chiAt_sgn hPr hCh ⟨w.1, hw⟩ (j - 1)), inv_one, inv_one]
      · rw [if_neg hw, mtTy, LevFam.glue_of_not _ _ w hw]
        show ((⟨HQ _ _ R.r R.t, lamQ (resChar (mu : Chr X.F X.E X.K) w.1) _ R.r R.t⟩ : Lev _ X.K _).ev _)⁻¹ = _
        rw [hε]
    rw [LevFam.chr_ev, Finset.prod_congr rfl fun w _ => key w, Finset.prod_inv_distrib, hξ.prod ε, inv_one]
end Formalism.L2.Col
