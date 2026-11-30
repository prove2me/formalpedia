-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_absorb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:02:16.750975+00:00
-- url     : https://prove2.me/submissions/72e04a8f-9341-4a75-a968-bd54a091ef8f

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_10.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_zero
import Theorems.hex_4a.hex_50.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mono
import Theorems.hex_eb.hex_94.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mul
import Theorems.hex_39.hex_fb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_Cpow
import Theorems.hex_96.hex_9e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_mul
import Theorems.hex_ec.hex_88.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_of_isKeyProduct
import Theorems.hex_7e.hex_d3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_mul
import Theorems.hex_2c.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_pow
import Theorems.hex_15.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_prod
import Theorems.hex_78.hex_c2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_inWj
import Theorems.hex_5e.hex_76.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_mono_absorb
import Theorems.hex_9b.hex_40.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_Phi_rho
import Theorems.hex_23.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_Phi_add
import Theorems.hex_64.hex_13.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_sym_of_KP
import Theorems.hex_55.hex_d9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_DtopProd_pow
import Theorems.hex_f4.hex_58.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_inWj_monomial
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_d7.hex_70.Thm_Formalism_G0_LengthLayersP_main
import Theorems.hex_93.hex_1f.Thm_Formalism_G0_TopsWeightFunctionBounds_main
import Theorems.hex_81.hex_d6.Thm_Formalism_G0_WalkSharpP_main
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hrk : r ≤ k) (c' o mu la L : ℕ)
    (hDl : ∀ j : ℕ, bc_IT Fr (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))))
    (hDD : bc_IT Fr (subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1)))
    (hD1 : ∀ v : TV n' k, IsNormal r v → v.1 ∈ Fr.TT →
      C (algebraMap O (KK O) w) * X v * subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1) ∈
        AddSubmonoid.closure (bc_agen w Fr Q g 1 0))
    (i a : ℕ) (hL : L = i + a) {Hh : PP} (hh : bc_IT Fr Hh)
    (hmu : (2 * Q + 1) * (o + c' - 1 - L) ≤ mu) (hla : o + c' - 1 - L ≤ la)
    (β : ℕ → ℕ) (hβ : ∀ j : ℕ, β j = alpha p Fr k (j : ℤ) * c') {γ : PP}
    (hγ : γ ∈ bc_gen w Fr Q g (fun j : ℕ => subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) (a, β) 1) :
    bc_Phi w Fr Q g hrk c' o mu la L (C (algebraMap O (KK O) (w ^ i)) * γ *
      (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g j)) ^ la) *
      subst p n' O w n' r g (DtopProd p n' O Fr hrk g mu) * Hh) := by
  obtain ⟨x, s, e, A0, ν, y, H, hk, hi, hn, hx, hE, hJ, hq, hy, rfl⟩ := hγ
  simp only at hx hy
  by_cases hcut : o + c' ≤ L + e
  · apply bc_Phi_rho
    have hDDmu : bc_IT Fr (subst p n' O w n' r g (DtopProd p n' O Fr hrk g mu)) := by
      rw [bc_DtopProd_pow w Fr g hrk mu]; exact bc_IT_pow hDD mu
    have h1 := inWj_mul (inWj_mul (inWj_mul (inWj_mul (inWj_Cpow (σ := TV n' k) (w := w) i)
      (inWj_mul (inWj_mul (inWj_mul (inWj_mul (inWj_Cpow (σ := TV n' k) (w := w) x) (inWj_of_isKeyProduct hk))
        (bc_inWj_monomial w ν))
        (bc_IT_inWj (w := w) (bc_IT_prod (Finset.range Fr.J) _ fun j _ => bc_IT_pow (hDl j) (y j))))
        (bc_IT_inWj (w := w) hi)))
      (bc_IT_inWj (w := w) (bc_IT_prod (Finset.range Fr.J) _ fun j _ => bc_IT_pow (hDl j) la)))
      (bc_IT_inWj (w := w) hDDmu)) (bc_IT_inWj (w := w) hh)
    exact inWj_mono (by omega) h1
  · have hcut' : L + e < o + c' := not_le.1 hcut
    have he : e ≤ o + c' - 1 - L := by omega
    have hmu2 : (2 * Q + 1) * e ≤ mu := le_trans (Nat.mul_le_mul_left _ he) hmu
    obtain ⟨mu', hmu'⟩ := Nat.exists_eq_add_of_le hmu2
    obtain ⟨la', hla'⟩ := Nat.exists_eq_add_of_le (le_trans he hla)
    obtain ⟨x', hx'⟩ := Nat.exists_eq_add_of_le hJ
    obtain ⟨n2, hn2⟩ := Nat.exists_eq_add_of_le hq
    have hZ := bc_mono_absorb w Fr Q g _ hD1 ν hn
    have hSur : bc_IT Fr (∏ j ∈ Finset.range Fr.J,
        (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) ^ (y j + e - alpha p Fr k (j : ℤ) * c')) :=
      bc_IT_prod _ _ fun j _ => bc_IT_pow (hDl j) _
    have main : ∀ z ∈ AddSubmonoid.closure (bc_agen w Fr Q g (ν.sum fun _ m => m) 0),
        bc_Phi w Fr Q g hrk c' o mu la L (C (algebraMap O (KK O) (w ^ (i + x'))) * (A0 * z) *
          (subst p n' O w n' r g (R0 p n' O Fr g)) ^ c' *
          (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g j)) ^ la') *
          subst p n' O w n' r g (DtopProd p n' O Fr hrk g mu') *
          ((∏ j ∈ Finset.range Fr.J,
            (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) ^ (y j + e - alpha p Fr k (j : ℤ) * c')) *
            (subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1)) ^ n2 * H * Hh)) := by
      intro z hz
      refine AddSubmonoid.closure_induction (motive := fun z _ =>
        bc_Phi w Fr Q g hrk c' o mu la L (C (algebraMap O (KK O) (w ^ (i + x'))) * (A0 * z) *
          (subst p n' O w n' r g (R0 p n' O Fr g)) ^ c' *
          (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g j)) ^ la') *
          subst p n' O w n' r g (DtopProd p n' O Fr hrk g mu') *
          ((∏ j ∈ Finset.range Fr.J,
            (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) ^ (y j + e - alpha p Fr k (j : ℤ) * c')) *
            (subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1)) ^ n2 * H * Hh))) ?_ ?_ ?_ hz
      · rintro _ ⟨A1, H1, hA1, hH1, rfl⟩
        obtain ⟨τ', hv, ht, hlev, hsym⟩ := bc_sym_of_KP w Fr Q g hrk c' mu' la' (i + x') (isKeyProduct_mul hk hA1)
          (bc_IT_mul hH1 (bc_IT_mul (bc_IT_mul (bc_IT_mul hSur (bc_IT_pow hDD n2)) hi) hh))
        have hlev2 : τ'.level = L + e := by rw [hlev]; omega
        refine ⟨[(τ', mu', la')], 0, inWj_zero _, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [hsym]; ring
        · intro yy hyy
          rw [List.mem_singleton] at hyy
          subst hyy
          refine ⟨hv, ht, by simp only; omega, by simp only; omega, ?_, ?_⟩
          · simp only
            rw [hlev2, hmu']
            push_cast
            ring
          · simp only
            rw [hlev2, hla']
            push_cast
            ring
      · simp only [mul_zero, zero_mul]
        exact bc_Phi_rho w Fr Q g hrk c' o mu la L (inWj_zero _)
      · intro z1 z2 _ _ h1 h2
        have := bc_Phi_add w Fr Q g hrk c' o mu la L h1 h2
        convert this using 1
        ring
    have hDel : (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) ^ y j) *
        (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) ^ la) =
        (subst p n' O w n' r g (R0 p n' O Fr g)) ^ c' *
        (∏ j ∈ Finset.range Fr.J, (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) ^ la') *
        (∏ j ∈ Finset.range Fr.J,
            (subst p n' O w n' r g (Del p n' O Fr g (j : ℤ))) ^ (y j + e - alpha p Fr k (j : ℤ) * c')) := by
      unfold R0
      rw [map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have h1 := hy j (Finset.mem_range.1 hj)
      rw [hβ j] at h1
      rw [map_pow, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have hfin := main _ hZ
    convert hfin using 1
    rw [bc_DtopProd_pow w Fr g hrk mu, bc_DtopProd_pow w Fr g hrk mu', hmu', hn2]
    conv_lhs => rw [hx']
    simp only [pow_add, map_mul]
    linear_combination (C (algebraMap O (KK O) (w ^ i)) * C (algebraMap O (KK O) (w ^ (ν.sum fun _ m => m))) *
      C (algebraMap O (KK O) (w ^ x')) * A0 * monomial ν 1 * H * Hh *
      (subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1)) ^ (ν.sum fun _ m => m) *
      (subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1)) ^ n2 *
      (subst p n' O w n' r g (DtopProd p n' O Fr hrk g 1)) ^ mu') * hDel
end Formalism.MainNotions.G.WittFrameLocaliserOrders
