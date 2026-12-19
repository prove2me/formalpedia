-- Prove2me | solution 1 for GlobalTheory.Mem.KeepRef.exists_thPW_keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T06:41:41.830148+00:00
-- url     : https://prove2.me/submissions/4b6f9b00-b8d2-41d9-908a-e16496d11ebe

import Mathlib
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_5d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoPOfIsIoWAt
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealDatumPrerequisitesUpdateModels
import Theorems.hex_e0.hex_9c.Thm_GlobalTheory_Mem_KeepRef_realDatum_prerequisites_update_models
import Theorems.hex_6d.hex_1d.Thm_GlobalTheory_Mem_KeepRef_exists_models
import Theorems.hex_93.hex_f5.Thm_GlobalTheory_Mem_KeepRef_exists_at
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_84.hex_7d.Thm_GlobalTheory_IoAllTuples_ioP_of_isIoW_at
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_62.hex_7f.Thm_GlobalTheory_JointHarm_exists_ioP
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KeepRef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 400000
namespace GlobalTheory.Mem.KeepRef
theorem p2m_models_gE (R : RealDat D A Ks) (HX) (HV) (HE) (gE) (jX) (jV) (νY) (fdY) (ν0) (fd0) (νX) (fdX) (νV) (fdV) (ωP) (vP) (thF) (thG) :
    (updM R HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV ωP vP thF thG).models_gE ↔ ∀ (g : G) (x : HE.H), HE.e ((gE g) x) =
      (Formalism.IndefR.Mult.postOn (R.MY 0) (Formalism.IndefR.Links.actL (Formalism.IndefR.Links.Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g))) (HE.e x) := by
  set_option backward.isDefEq.lazyWhnfCore false in exact Iff.rfl
theorem _root_.solution (hI : Inputs D) (hX : IdemClass A) {F : Face D A} (hL : LiftsAt D A Ks F) (hF : SeedFacts D A Ks F)
    (R : RealDat D A Ks) (h : R.Pre0 F) (hW : ModW R) (hω : WeilAt R A.μ0) (hV : ModVAt R A.μ0) (hl : LiftAt R A.μ0)
    (hr : RatAt R A.μ0) :
    ∃ HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV ωP vP thF thG, ∀ R' : RealDat D A Ks,
      R' = updM R HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV ωP vP thF thG →
      R'.Pre1 F ∧ R'.IsThPW ∧ R'.FullP ∧ SameAt R R' A.μ0 ∧
      ∀ i x, ∃ y, (R'.FW i).j (sg0 D A) y = R'.thG i A.μ0 (R'.jV i A.μ0 x) := by
  ((have x_mx := (exists_models hI hX hL R h); obtain ⟨HX, HV, HE, gE, jX, jV, νY, fdY, ν0, fd0, νX, fdX, νV, fdV, m⟩ := x_mx))
  ((have x_mx := (m _ rfl); obtain ⟨mHX, mHV, mHE, mgE, mjX, mjV, mνY, mνY', mν0, mνX, mνV⟩ := x_mx))
  have key := fun i t => exists_at hI hF R h hω hV hl hr i t (HV i t) (jV i t) (νV i t) (fdV i t)
    ((by with_unfolding_all exact (mHV i t :))) ((by with_unfolding_all exact (mjV i t :))) ((by with_unfolding_all exact (mνV i t :)))
  choose ωP vP HV' jV' νV' fdV' thF thG k1 k2 k3 k4 k5 k6 k7 k8 using key
  refine ⟨HX, HV', HE, gE, jX, jV', νY, fdY, ν0, fd0, νX, fdX, νV', fdV', ωP, vP, thF, thG, fun R2 e => ?_⟩
  have p0 : R2.Pre0 F := e ▸ realDatum_prerequisites_update_models h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have p2 : R2.IsModels := by
    subst e
    refine ⟨p0.inf, p0.vpos, p0.cX, p0.cV, p0.prX, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p0.order⟩
    · exact (by with_unfolding_all exact (mHX :))
    · exact (by with_unfolding_all exact (k3 :))
    · exact (by with_unfolding_all exact (mHE :))
    · exact (by with_unfolding_all exact (hW.1 :))
    · exact (p2m_models_gE R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 ((p2m_models_gE R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 mgE)
    · exact (by with_unfolding_all exact (hW.2.1 :))
    · exact (by with_unfolding_all exact (mjX :))
    · exact (by with_unfolding_all exact (k4 :))
    · exact (by with_unfolding_all exact (mνY :))
    · exact (by with_unfolding_all exact (mνY' :))
    · exact (by with_unfolding_all exact (mν0 :))
    · exact (by with_unfolding_all exact (mνX :))
    · exact (by with_unfolding_all exact (k5 :))
    · exact (by with_unfolding_all exact (hW.2.2.1 :))
    · exact (by with_unfolding_all exact (hW.2.2.2 :))
  have f2 : R2.FullP := by subst e; exact (by with_unfolding_all exact (k1 :))
  have v2 : R2.thP_vP := by subst e; exact (by with_unfolding_all exact (k2 :))
  have i0 : ∀ i, IsIoW R2.θ (R2.MW i (sg0 D A)) (R2.cV i) (R2.ωP i A.μ0) (R2.ptP i A.μ0) (RealDat.Delta i) (R2.ioP i) := fun i => by
    have e' := (hω i).2.2
    unfold RealDat.ptP at e'
    rw [← (k8 i _ rfl).1, ← (k8 i _ rfl).2.1] at e'
    subst e
    exact (by with_unfolding_all exact (e' :))
  have hio : ∀ i, R2.PIoP i (R2.ioP i) := fun i =>
    GlobalTheory.IoAllTuples.ioP_of_isIoW_at D G Pl0 T A Ks R2 p0.lev p0.fam p2 (fun i t => (f2 i t).datum) v2 i A.μ0 _ (i0 i)
  have pt := (GlobalTheory.JointHarm.exists_ioP D G Pl0 T A Ks R2 p0.lev p0.fam p2 (fun i t => (f2 i t).datum) v2).1
  have a6 : R2.tw_thF := by subst e; exact (by with_unfolding_all exact (k6 :))
  have a7 : R2.tw_thG := by subst e; exact (by with_unfolding_all exact (k7 :))
  refine ⟨⟨p0, p2⟩, ⟨fun i t => (f2 i t).datum, v2, pt, fun i => ⟨fun _ => hio i, fun hn => absurd ⟨_, hio i⟩ hn⟩, a6, a7⟩, f2, ?_, ?_⟩
  · subst e
    intro i
    ((have x_mx := (k8 i _ rfl); obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := x_mx))
    exact ⟨b1, b2, b3, b4, b5, b6, b7⟩
  · subst e
    intro i
    exact (by with_unfolding_all exact ((k8 i _ rfl).2.2.2.2.2.2.2 :))
end GlobalTheory.Mem.KeepRef
