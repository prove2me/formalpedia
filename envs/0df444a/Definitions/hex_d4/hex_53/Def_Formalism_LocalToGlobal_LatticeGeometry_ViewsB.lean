-- Prove2me | Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
-- name    : Formalism_LocalToGlobal_LatticeGeometry_ViewsB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:22:49.439926+00:00
-- url     : https://prove2.me/theorems/d45307ff-1672-5915-9a66-6671d8ab724d
-- title:
--   Views B
-- statement:
--   Definitions and structural lemmas for Views B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ViewsB.lean

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}
def indefiniteDataFamily (U : ∀ w : Dat D Lev, ShimU D G jC ng w) (I : Type) (dat : I → Dat D Lev)
    (hI : ∀ i, (dat i).Indef) : ModuliIntegralCharts.Prov D where
  Dat := I
  rk i := (dat i).N
  jj i := (dat i).j
  jj_range i := ⟨(hI i).1, (hI i).2⟩
  loc w p := (U (dat w)).pad.loc p
  ex w p := (U (dat w)).pad.ex p
  NgC := ng.NgC
  NgC_ne := ng.NgC_ne
  KF := ng.KF
  kfNorm := ng.kfNorm
  pbKF w p := (U (dat w)).pad.pbKF p
  levIn w M := (U (dat w)).pad.levIn M
  Xg w := (U (dat w)).pad.Xg
  bc := @fun w p Z => (U (dat w)).pad.bc p Z
  DivX := @fun w Z => (U (dat w)).pad.DivG Z
  effD := @fun w _ d => (U (dat w)).pad.effD d
  noVertD := @fun w _ d => (U (dat w)).pad.noVertD d
  posBdD := @fun w _ d => (U (dat w)).pad.posBdD d
  ampleOnAbelianBase := @fun w Z n d => (U (dat w)).pad.ampleOnAbelianBase Z n d
  Met w := (U (dat w)).pad.Met
  nefFib := @fun w M => (U (dat w)).pad.nefFibM M
  ampleGen := @fun w M => (U (dat w)).pad.ampleGen M
  limRA := @fun w M => (U (dat w)).pad.limRA M
def boundaryLocalDataOverIndefiniteData (U : ∀ w : Dat D Lev, ShimU D G jC ng w) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) :
    BoundaryLocalData.Prov D (indefiniteDataFamily U I dat hI) where
  loc w p hp := (U (dat w)).pad.locB p hp
section Comparison₂
variable {w : Dat D Lev} (U : ShimU D G jC ng w) (h : w.Indef) (lev : Finset ℕ) (hlev : ∀ p ∈ lev, p.Prime)
def fcCast {Y : DV.ShimX D.what₂.Tau} (e : Y = toShimX U h lev hlev) (p : ℕ) (η : U.pad.FibComp p) :
    Y.FibComp p :=
  cast (congrArg (fun Z : DV.ShimX D.what₂.Tau => Z.FibComp p) e).symm η
theorem fcCast_surj {Y : DV.ShimX D.what₂.Tau} (e : Y = toShimX U h lev hlev) (p : ℕ) :
    Function.Surjective (fcCast U h lev hlev e p) := by
  subst e; intro y; exact ⟨y, rfl⟩
theorem fcCast_bd {Y : DV.ShimX D.what₂.Tau} (e : Y = toShimX U h lev hlev) (p : ℕ) (η : U.pad.FibComp p) :
    Y.fibInBd p (fcCast U h lev hlev e p η) ↔ ¬ (U.pad.loc p).abAt η := by
  subst e; exact Iff.rfl
theorem curveDR_of {Y : DV.ShimX D.what₂.Tau} (e : Y = toShimX U h lev hlev) (p : ℕ) (c : Y.CurveDR p) :
    ∃ (CC : (U.pad.loc p).Crv) (m : ℕ), 0 < m ∧ ∀ τ (i : Fin Y.N),
      (m : ℝ) * Y.degDR p c (τ, i) = (U.pad.ex p).degGrD CC (D.eTau τ) (i + 1) := by
  subst e; exact ⟨c, 1, one_pos, fun τ i => by simp [toShimX, PadPkg.degDR]⟩
theorem curveHT_of {Y : DV.ShimX D.what₂.Tau} (e : Y = toShimX U h lev hlev) (hHT : CurveHTDom U) (p n : ℕ)
    (Z' : (U.pad.loc p).Mdl) (hp : p.Prime) (hn : 3 ≤ n)
    (hZ : (U.pad.loc p).IsHTBlowup Z' ((U.pad.loc p).Xn n)) (c : Y.CurveHT p) :
    ∃ (C : (U.pad.ex p).CrvS Z') (m : ℕ), 0 < m ∧ ∀ τ (i : Fin Y.N),
      (m : ℝ) * Y.degHT p c (τ, i) = (U.pad.ex p).degGr C (D.eTau τ) (i + 1) := by
  subst e; exact hHT p n Z' hp hn hZ c
end Comparison₂
def shimuraDatumOfSetting (X : DivX D) (S : letI := D.host.cmStar; HSpace D.host.E) (κ : X.Lev)
    (hS : DV.HidaSetting D X S κ) : {w : Dat D X.Lev // w.Indef} :=
  letI := D.host.cmStar
  have hN : (X.shv S κ).N = S.rank := X.shv_N S κ hS.1
  ⟨{ S := S, κ := κ, j := (X.shv S κ).j, two_le := hS.1, sigOK := hS.2.1
     j_le := by have := (X.shv S κ).j_lt; omega
     hsig := fun τ => by rw [hS.2.2.1 τ, hN] },
   ⟨(X.shv S κ).j_pos, by have := (X.shv S κ).j_lt; show (X.shv S κ).j < S.rank; omega⟩⟩
def tieOf (X : DivX D) (levPr : X.Lev → Finset ℕ) (hlev : ∀ κ, ∀ p ∈ levPr κ, p.Prime)
    (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w) (hT : CompatibleLevelPrimes X levPr hlev U)
    (hHT : ∀ w : Dat D X.Lev, w.Indef → CurveHTDom (U w))
    (I : Type) (dat : I → Dat D X.Lev) (hI : ∀ i, (dat i).Indef) (i : I) :
    IntegralModelsLocalData.Comparison₂ D (indefiniteDataFamily U I dat hI) i (X.shv (dat i).S (dat i).κ) where
  rk_eq := by show (dat i).N = (X.shv (dat i).S (dat i).κ).N; rw [hT.shv (dat i) (hI i)]; rfl
  jj_eq := by show (dat i).j = (X.shv (dat i).S (dat i).κ).j; rw [hT.shv (dat i) (hI i)]; rfl
  fcOf p _ η := fcCast (U (dat i)) (hI i) _ _ (hT.shv (dat i) (hI i)) p η
  fcOf_surj p _ := fcCast_surj (U (dat i)) (hI i) _ _ (hT.shv (dat i) (hI i)) p
  fibInBd_iff p _ η := fcCast_bd (U (dat i)) (hI i) _ _ (hT.shv (dat i) (hI i)) p η
  curveHT p n Z' hp hn hZ c :=
    curveHT_of (U (dat i)) (hI i) _ _ (hT.shv (dat i) (hI i)) (hHT (dat i) (hI i)) p n Z' hp hn hZ c
  curveDR p _ _ _ _ c := curveDR_of (U (dat i)) (hI i) _ _ (hT.shv (dat i) (hI i)) p c
def settingVarietiesOverData (X : DivX D) (I : Type) (dat : I → Dat D X.Lev) (hI : ∀ i, (dat i).Indef)
    (U : ∀ w : Dat D X.Lev, ShimU D X.geo jC ng w)
    (hsurj : letI := D.host.cmStar; ∀ S κ, DV.HidaSetting D X S κ →
      ∃ i, Nonempty (IntegralModelsLocalData.Comparison₂ D (indefiniteDataFamily U I dat hI) i (X.shv S κ))) :
    IntegralModelsLocalData.Prov D X where
  P := indefiniteDataFamily U I dat hI
  dat_surj := hsurj
end Formalism.L2.Geo


