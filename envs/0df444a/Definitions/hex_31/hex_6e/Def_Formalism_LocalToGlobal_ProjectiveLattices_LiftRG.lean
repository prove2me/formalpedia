-- Prove2me | Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:55.130964+00:00
-- url     : https://prove2.me/theorems/316ed221-9145-5db6-9d20-9091733fcc73
-- title:
--   Lift RG
-- statement:
--   Definitions and structural lemmas for Lift RG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftRG.lean

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_0d.Thm_Formalism_L2_Pj_nval_add
import Theorems.hex_66.hex_24.Thm_Formalism_L2_Pj_nval_mul
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_28.hex_cb.Thm_P2M_Formalism_L2_Pj_vV_one__09a95b1411a2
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
noncomputable section
namespace Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
section Gen
variable {Λ : Type*} [CommRing Λ] {σ : Type*} [DecidableEq σ] (hd : (σ →₀ ℕ) → Λ →+ Λ)
def iterHd (l : List (σ →₀ ℕ)) (x : Λ) : Λ := l.foldr (fun β y => hd β y) x
theorem iterHd_cons (β : σ →₀ ℕ) (l : List (σ →₀ ℕ)) (x : Λ) :
    iterHd hd (β :: l) x = hd β (iterHd hd l x) := rfl
theorem iterHd_add (l : List (σ →₀ ℕ)) (x y : Λ) : iterHd hd l (x + y) = iterHd hd l x + iterHd hd l y := by
  induction l with
  | nil => rfl
  | cons β l ih => rw [iterHd_cons, iterHd_cons, iterHd_cons, ih, map_add]
theorem iterHd_neg (l : List (σ →₀ ℕ)) (x : Λ) : iterHd hd l (-x) = -iterHd hd l x := by
  induction l with
  | nil => rfl
  | cons β l ih => rw [iterHd_cons, iterHd_cons, ih, map_neg]
theorem iterHd_zero (l : List (σ →₀ ℕ)) : iterHd hd l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons β l ih => rw [iterHd_cons, ih, map_zero]
variable {hd}
theorem hd_one' (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (β : σ →₀ ℕ) (hβ : β ≠ 0) :
    hd β 1 = 0 := by
  induction hn : Finsupp.degree β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  have h := hdm β 1 1
  rw [mul_one] at h
  have h0 : ((0 : σ →₀ ℕ), β) ∈ antidiagonal β := mem_antidiagonal.2 (zero_add β)
  have h1 : (β, (0 : σ →₀ ℕ)) ∈ (antidiagonal β).erase (0, β) :=
    mem_erase.2 ⟨fun h => hβ (congrArg Prod.fst h), mem_antidiagonal.2 (add_zero β)⟩
  rw [← add_sum_erase _ _ h0, ← add_sum_erase _ _ h1, hd0, one_mul, mul_one] at h
  have hr : ∑ q ∈ ((antidiagonal β).erase (0, β)).erase (β, 0), hd q.1 1 * hd q.2 1 = 0 := by
    refine sum_eq_zero fun q hq => ?_
    have hq2 := mem_erase.1 hq
    have hq1 := mem_erase.1 hq2.2
    have h12 : q.1 + q.2 = β := mem_antidiagonal.1 hq1.2
    have hne1 : q.1 ≠ 0 := fun h => hq1.1 (Prod.ext h (by rw [← h12, h, zero_add]))
    have hne2 : q.2 ≠ 0 := fun h => hq2.1 (Prod.ext (by rw [← h12, h, add_zero]) h)
    have hd2 : Finsupp.degree q.2 ≠ 0 := fun h => hne2 ((Finsupp.degree_eq_zero_iff _).1 h)
    have hlt : Finsupp.degree q.1 < n := by
      rw [← hn, ← h12, map_add]; omega
    rw [ih _ hlt q.1 hne1 rfl, zero_mul]
  rw [hr, add_zero] at h
  have : hd β 1 + hd β 1 = hd β 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this
theorem iterHd_one (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (l : List (σ →₀ ℕ)) :
    iterHd hd l 1 = 0 ∨ iterHd hd l 1 = 1 := by
  induction l with
  | nil => exact Or.inr rfl
  | cons β l ih =>
    rw [iterHd_cons]
    rcases ih with h | h
    · left; rw [h, map_zero]
    · rw [h]
      by_cases hβ : β = 0
      · right; rw [hβ, hd0]
      · left; exact hd_one' hd0 hdm β hβ
def stabSub (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (M : Subring Λ) : Subring Λ where
  carrier := {r | ∀ l, iterHd hd l r ∈ M}
  zero_mem' := fun l => by rw [iterHd_zero]; exact M.zero_mem
  one_mem' := fun l => by
    rcases iterHd_one hd0 hdm l with h | h <;> rw [h]
    · exact M.zero_mem
    · exact M.one_mem
  add_mem' := fun ha hb l => by rw [iterHd_add]; exact M.add_mem (ha l) (hb l)
  neg_mem' := fun ha l => by rw [iterHd_neg]; exact M.neg_mem (ha l)
  mul_mem' := by
    intro a b ha hb
    let A : AddSubgroup Λ := AddSubgroup.closure {z | ∃ l₁ l₂, z = iterHd hd l₁ a * iterHd hd l₂ b}
    have hA : ∀ β, ∀ z ∈ A, hd β z ∈ A := by
      intro β z hz
      refine AddSubgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_) hz
      · obtain ⟨l₁, l₂, rfl⟩ := hx
        rw [hdm]
        exact AddSubgroup.sum_mem _ fun q _ => AddSubgroup.subset_closure ⟨q.1 :: l₁, q.2 :: l₂, rfl⟩
      · rw [map_zero]; exact A.zero_mem
      · rw [map_add]; exact A.add_mem hx hy
      · rw [map_neg]; exact A.neg_mem hx
    have hAl : ∀ l, iterHd hd l (a * b) ∈ A := by
      intro l
      induction l with
      | nil => exact AddSubgroup.subset_closure ⟨[], [], rfl⟩
      | cons β l ih => rw [iterHd_cons]; exact hA β _ ih
    have hAM : A ≤ M.toAddSubgroup := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨l₁, l₂, rfl⟩
      exact M.mul_mem (ha l₁) (hb l₂)
    exact fun l => hAM (hAl l)
def appSub {L : Type*} [CommRing L] (ι : L →+* Λ) (F : Subring L) (I : Ideal Λ) : Subring Λ where
  carrier := {r | ∀ n : ℕ, ∃ f ∈ F, r - ι f ∈ I ^ n}
  zero_mem' := fun n => ⟨0, F.zero_mem, by rw [map_zero, sub_zero]; exact Ideal.zero_mem _⟩
  one_mem' := fun n => ⟨1, F.one_mem, by rw [map_one, sub_self]; exact Ideal.zero_mem _⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨f, hf, hfa⟩ := ha n
    obtain ⟨g, hg, hgb⟩ := hb n
    refine ⟨f + g, F.add_mem hf hg, ?_⟩
    have : a + b - ι (f + g) = (a - ι f) + (b - ι g) := by rw [map_add]; ring
    rw [this]; exact Ideal.add_mem _ hfa hgb
  neg_mem' := by
    intro a ha n
    obtain ⟨f, hf, hfa⟩ := ha n
    refine ⟨-f, F.neg_mem hf, ?_⟩
    have : -a - ι (-f) = -(a - ι f) := by rw [map_neg]; ring
    rw [this]; exact Submodule.neg_mem _ hfa
  mul_mem' := by
    intro a b ha hb n
    obtain ⟨f, hf, hfa⟩ := ha n
    obtain ⟨g, hg, hgb⟩ := hb n
    refine ⟨f * g, F.mul_mem hf hg, ?_⟩
    have : a * b - ι (f * g) = a * (b - ι g) + (a - ι f) * ι g := by rw [map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgb) (Ideal.mul_mem_right _ _ hfa)
end Gen
section Int
lemma nval_neg_rg {T : CDVR} (e : ℕ) (x : T.Fr) : nval T.V e (-x) = nval T.V e x := by
  by_cases hx : x = 0
  · subst hx; rw [neg_zero]
  · rw [nval_of_ne (neg_ne_zero.2 hx), nval_of_ne hx]
    unfold vV; rw [Valuation.map_neg]
def intSub {Λ : Type*} [CommRing Λ] {Z : Type*} (T : Z → CDVR) (ev : ∀ ζ, Λ →+* (T ζ).Fr) : Subring Λ where
  carrier := {x | ∀ ζ, 0 ≤ nval (T ζ).V 1 (ev ζ x)}
  zero_mem' := fun ζ => by rw [map_zero, nval_zero]; exact le_top
  one_mem' := fun ζ => by rw [map_one, nval_of_ne one_ne_zero, vV_one']; simp
  add_mem' := fun ha hb ζ => by
    rw [map_add]; exact (le_min (ha ζ) (hb ζ)).trans (nval_add 1 _ _)
  neg_mem' := fun ha ζ => by rw [map_neg, nval_neg_rg]; exact ha ζ
  mul_mem' := fun ha hb ζ => by rw [map_mul, nval_mul]; exact add_nonneg (ha ζ) (hb ζ)
end Int
section Approx
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
end Approx
end Formalism.L2.Pj


