-- Prove2me | Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:51:51.106446+00:00
-- url     : https://prove2.me/theorems/b3973f2c-d258-5581-9b23-0de69b17a777
-- title:
--   Lift Loc
-- statement:
--   Definitions and structural lemmas for Lift Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftLoc.lean

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_c2.hex_0d.Thm_Formalism_L2_Pj_nval_add
import Theorems.hex_66.hex_24.Thm_Formalism_L2_Pj_nval_mul
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la}
lemma nval_neg' {T : CDVR} (e : ℕ) (x : T.Fr) : nval T.V e (-x) = nval T.V e x := by
  by_cases hx : x = 0
  · subst hx; rw [neg_zero]
  · rw [nval_of_ne (neg_ne_zero.2 hx), nval_of_ne hx]
    simp only [vV, Valuation.map_neg]
variable (hs : ∀ ζ, SecPt ζ (y ζ))
def liftC (ζ : PtsG G la) : Lc (xplus X E hM) la G.w →+* (hs ζ).T.Fr :=
  IsLocalization.Away.lift (sec (xplus X E hM) la G.w 0) (S := Lc (xplus X E hM) la G.w) (hs ζ).s0
def locSub : Submonoid (Lc (xplus X E hM) la G.w) where
  carrier := {x | ∀ ζ, liftC hs ζ x ≠ 0}
  mul_mem' := fun {a b} ha hb ζ => by
    show liftC hs ζ (a * b) ≠ 0
    rw [map_mul]; exact mul_ne_zero (ha ζ) (hb ζ)
  one_mem' := fun ζ => by
    show liftC hs ζ 1 ≠ 0
    rw [map_one]; exact one_ne_zero
abbrev LamL : Type := Localization (locSub hs)
def ιL : Lc (xplus X E hM) la G.w →+* LamL hs := algebraMap (Lc (xplus X E hM) la G.w) (LamL hs)
def tayL : LamL hs →+* MvPowerSeries (Idx D j G.N) (LamL hs) :=
  Tay.loc (locSub hs) (LamL hs) (tayLc (xplus X E hM) la G.w) (tayLc_isTay _ _ _)
def hdL (β : Idx D j G.N →₀ ℕ) : LamL hs →+ LamL hs := Tay.co (tayL hs) β
lemma hdL_mul (β : Idx D j G.N →₀ ℕ) (x z : LamL hs) :
    hdL hs β (x * z) = ∑ q ∈ antidiagonal β, hdL hs q.1 x * hdL hs q.2 z := Tay.co_mul _ β x z
lemma hdL_one (β : Idx D j G.N →₀ ℕ) : hdL hs β 1 = if β = 0 then 1 else 0 := by
  show MvPowerSeries.coeff β (tayL hs 1) = _
  rw [map_one, MvPowerSeries.coeff_one]
def evL (ζ : PtsG G la) : LamL hs →+* (hs ζ).T.Fr :=
  IsLocalization.lift (M := locSub hs) (g := liftC hs ζ) (fun m => IsUnit.mk0 _ (m.2 ζ))
def hdList : List (Idx D j G.N →₀ ℕ) → LamL hs → LamL hs
  | [] => id
  | β :: l => fun x => hdL hs β (hdList l x)
lemma hdList_cons (β : Idx D j G.N →₀ ℕ) (l : List (Idx D j G.N →₀ ℕ)) (x : LamL hs) :
    hdList hs (β :: l) x = hdL hs β (hdList hs l x) := rfl
lemma hdList_add (l : List (Idx D j G.N →₀ ℕ)) (x z : LamL hs) :
    hdList hs l (x + z) = hdList hs l x + hdList hs l z := by
  induction l with
  | nil => rfl
  | cons β l ih => rw [hdList_cons, hdList_cons, hdList_cons, ih, map_add]
lemma hdList_zero (l : List (Idx D j G.N →₀ ℕ)) : hdList hs l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons β l ih => rw [hdList_cons, ih, map_zero]
lemma hdList_neg (l : List (Idx D j G.N →₀ ℕ)) (x : LamL hs) : hdList hs l (-x) = -hdList hs l x := by
  induction l with
  | nil => rfl
  | cons β l ih => rw [hdList_cons, hdList_cons, ih, map_neg]
lemma hdList_one (l : List (Idx D j G.N →₀ ℕ)) : hdList hs l 1 = 0 ∨ hdList hs l 1 = 1 := by
  induction l with
  | nil => exact Or.inr rfl
  | cons β l ih =>
    rw [hdList_cons]
    rcases ih with h | h
    · left; rw [h, map_zero]
    · rw [h, hdL_one]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
def IntAllL (x : LamL hs) : Prop := ∀ ζ, 0 ≤ nval (hs ζ).T.V 1 (evL hs ζ x)
lemma intAll_zero : IntAllL hs 0 := fun ζ => by rw [map_zero, nval_zero]; exact le_top
lemma intAll_one : IntAllL hs 1 := fun ζ => by
  rw [map_one, nval_of_ne one_ne_zero, vV_one']; simp
lemma intAll_add {x z : LamL hs} (hx : IntAllL hs x) (hz : IntAllL hs z) : IntAllL hs (x + z) := fun ζ => by
  rw [map_add]; exact (le_min (hx ζ) (hz ζ)).trans (nval_add 1 _ _)
lemma intAll_mul {x z : LamL hs} (hx : IntAllL hs x) (hz : IntAllL hs z) : IntAllL hs (x * z) := fun ζ => by
  rw [map_mul, nval_mul]; exact add_nonneg (hx ζ) (hz ζ)
lemma intAll_neg {x : LamL hs} (hx : IntAllL hs x) : IntAllL hs (-x) := fun ζ => by
  rw [map_neg, nval_neg']; exact hx ζ
def prodSet (x z : LamL hs) : Set (LamL hs) := {u | ∃ l₁ l₂, u = hdList hs l₁ x * hdList hs l₂ z}
lemma hdL_closure (x z : LamL hs) (β : Idx D j G.N →₀ ℕ) {u : LamL hs}
    (hu : u ∈ AddSubmonoid.closure (prodSet hs x z)) : hdL hs β u ∈ AddSubmonoid.closure (prodSet hs x z) := by
  induction hu using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨l₁, l₂, rfl⟩ := hu
    rw [hdL_mul]
    exact AddSubmonoid.sum_mem _ fun q _ => AddSubmonoid.subset_closure ⟨q.1 :: l₁, q.2 :: l₂, rfl⟩
  | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact AddSubmonoid.add_mem _ ha hb
lemma hdList_mul_mem (x z : LamL hs) (l : List (Idx D j G.N →₀ ℕ)) :
    hdList hs l (x * z) ∈ AddSubmonoid.closure (prodSet hs x z) := by
  induction l with
  | nil => exact AddSubmonoid.subset_closure ⟨[], [], rfl⟩
  | cons β l ih => rw [hdList_cons]; exact hdL_closure hs x z β ih
lemma intAll_of_mem_closure {x z : LamL hs} (hx : ∀ l, IntAllL hs (hdList hs l x)) (hz : ∀ l, IntAllL hs (hdList hs l z))
    {u : LamL hs} (hu : u ∈ AddSubmonoid.closure (prodSet hs x z)) : IntAllL hs u := by
  induction hu using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨l₁, l₂, rfl⟩ := hu
    exact intAll_mul hs (hx l₁) (hz l₂)
  | zero => exact intAll_zero hs
  | add u v _ _ hu hv => exact intAll_add hs hu hv
def RGL : Subring (LamL hs) where
  carrier := {r | ∀ l, IntAllL hs (hdList hs l r)}
  zero_mem' := fun l => by rw [hdList_zero]; exact intAll_zero hs
  one_mem' := fun l => by
    rcases hdList_one hs l with h | h
    · rw [h]; exact intAll_zero hs
    · rw [h]; exact intAll_one hs
  add_mem' := fun {a b} ha hb l => by rw [hdList_add]; exact intAll_add hs (ha l) (hb l)
  neg_mem' := fun {a} ha l => by rw [hdList_neg]; exact intAll_neg hs (ha l)
  mul_mem' := fun {a b} ha hb l => intAll_of_mem_closure hs ha hb (hdList_mul_mem hs a b l)
def eFormL (F : X.Forms) : LamL hs :=
  ιL hs (algebraMap (Rp (xplus X E hM) la G.N) (Lc (xplus X E hM) la G.w) (emb (xplus X E hM) la G.N F))
def ιW : Lw (xplus X E hM) la G.w →+* LamL hs := ιL hs
end Formalism.L2.Pj
namespace Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps
end Formalism.L2.Pj
namespace Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))
end Formalism.L2.Pj


