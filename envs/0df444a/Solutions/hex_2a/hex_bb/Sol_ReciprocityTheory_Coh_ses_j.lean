-- Prove2me | solution 1 for ReciprocityTheory.Coh.ses_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:02:48.42314+00:00
-- url     : https://prove2.me/submissions/e76707b6-2013-405e-a4d0-1d0b5d931de8

import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3b.hex_e4.Def_ReciprocityTheory_GroupCohomology_ConnNatHolds
import Definitions.hex_18.hex_ef.Def_ReciprocityTheory_GroupCohomology_IsSuccSubset
import Definitions.hex_76.hex_64.Def_ReciprocityTheory_GroupCohomology_FinGen
import Theorems.hex_06.hex_6d.Thm_ReciprocityTheory_Coh_pow_torsionfree
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open Cx Function
universe u
variable {R : Type u} [CommRing R] (t : R) {A : ℕ → Cx R} {τ : ∀ m, Hom (A (m + 1)) (A m)}
  {L : Cx R} {π : ∀ m, Hom L (A m)}
variable (hT : IsTowerLim A τ L π) (htf : ∀ n (x : L.X n), t • x = 0 → x = 0)
  (hk : ∀ m n (x : L.X n), (π m).f n x = 0 ↔ ∃ y, x = t ^ (m + 1) • y)
include hT htf hk
namespace ReciprocityTheory.Coh
theorem _root_.solution (m : ℕ) : SES (jHom t hT htf hk m) (τ m) where
  inj n := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨x, rfl⟩ := tower_pi_surj hT 0 n a
    change jf t hT htf hk m n _ = 0 at ha
    rw [jf_apply, hk] at ha
    obtain ⟨y, hy⟩ := ha
    have : x = t • y := by
      refine sub_eq_zero.1 (pow_torsionfree t htf n (m + 1) _ ?_)
      rw [smul_sub, hy, smul_smul, ← pow_succ, sub_self]
    rw [hk 0 n]
    exact ⟨y, by simpa using this⟩
  exact n z := by
    obtain ⟨x, rfl⟩ := tower_pi_surj hT (m + 1) n z
    rw [hT.compat, hk]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(π 0).f n y, jf_apply t hT htf hk m n y⟩
    · rintro ⟨a, ha⟩
      obtain ⟨y, rfl⟩ := tower_pi_surj hT 0 n a
      change jf t hT htf hk m n _ = _ at ha
      rw [jf_apply] at ha
      have h2 : (π (m + 1)).f n (x - t ^ (m + 1) • y) = 0 := by rw [map_sub, ha, sub_self]
      obtain ⟨w, hw⟩ := (hk (m + 1) n _).1 h2
      refine ⟨y + t • w, ?_⟩
      rw [smul_add, smul_smul, ← pow_succ, ← hw]
      abel
  surj n := hT.surj m n
end ReciprocityTheory.Coh
