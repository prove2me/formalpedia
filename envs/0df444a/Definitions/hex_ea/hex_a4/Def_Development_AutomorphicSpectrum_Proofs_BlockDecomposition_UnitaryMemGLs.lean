-- Prove2me | Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:56:09.235305+00:00
-- url     : https://prove2.me/theorems/eaa4ccc2-30e0-4fde-9379-7da067330b5d
-- title:
--   Unitary Mem GLs
-- statement:
--   Definitions and structural lemmas for Unitary Mem GLs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMemGLs.lean

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7e.hex_7b.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_add
import Theorems.hex_d2.hex_61.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_add_left
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_smul
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
namespace GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
section Gen
variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
end Gen
variable (n V) in

def Sm : Submodule ℂ (Mat n → V) where
  carrier := {f | ContDiffOn ℝ ∞ f (GLs n) ∧ ∀ g, g ∉ GLs n → f g = 0}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun g hg => by simp [ha.2 g hg, hb.2 g hg]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun g hg => by simp [hf.2 g hg]⟩
def res {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) : Sm n V :=
  ⟨(GLs n).indicator f, hf.congr fun _ hg => Set.indicator_of_mem hg f, fun _ hg => Set.indicator_of_notMem hg f⟩
theorem res_apply {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n} (hg : g ∈ GLs n) :
    (res hf).1 g = f g := Set.indicator_of_mem hg f
theorem Sm_ext {h h' : Sm n V} (e : Set.EqOn h.1 h'.1 (GLs n)) : h = h' := by
  apply Subtype.ext
  funext g
  by_cases hg : g ∈ GLs n
  · exact e hg
  · rw [h.2.2 g hg, h'.2.2 g hg]
def Dmf (X : Mat n) (h : Sm n V) : Sm n V := res (Rd_contDiffOn X h.2.1)
theorem Dmf_apply (X : Mat n) (h : Sm n V) {g : Mat n} (hg : g ∈ GLs n) : (Dmf X h).1 g = Rd X h.1 g :=
  res_apply (Rd_contDiffOn X h.2.1) hg
def Dm (X : Mat n) : Module.End ℂ (Sm n V) where
  toFun h := Dmf X h
  map_add' a b := Sm_ext fun g hg => by
    show (Dmf X (a + b)).1 g = (Dmf X a).1 g + (Dmf X b).1 g
    rw [Dmf_apply _ _ hg, Dmf_apply _ _ hg, Dmf_apply _ _ hg]
    exact Rd_add X a.2.1 b.2.1 hg
  map_smul' c a := Sm_ext fun g hg => by
    show (Dmf X (c • a)).1 g = c • (Dmf X a).1 g
    rw [Dmf_apply _ _ hg, Dmf_apply _ _ hg]
    exact Rd_smul c X a.2.1 hg
theorem Dm_apply (X : Mat n) (h : Sm n V) {g : Mat n} (hg : g ∈ GLs n) : (Dm X h).1 g = Rd X h.1 g :=
  Dmf_apply X h hg
variable (n V) in

def DA : Mat n →+ Module.End ℂ (Sm n V) where
  toFun := Dm
  map_zero' := by
    ext h : 1
    refine Sm_ext fun g hg => ?_
    rw [Dm_apply _ _ hg]
    simp [Rd]
  map_add' X Y := by
    ext h : 1
    refine Sm_ext fun g hg => ?_
    show (Dm (X + Y) h).1 g = (Dm X h).1 g + (Dm Y h).1 g
    rw [Dm_apply _ _ hg, Dm_apply _ _ hg, Dm_apply _ _ hg, Rd_add_left]
    rfl
def Gl (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (s : Bool) (m : ℕ) : Module.End ℂ (Sm n V) :=
  ∑ c, Pw (Tc (DA n V) s) m c c
def preF (φ : Mat n →L[ℝ] Mat n) (hφ : Set.MapsTo φ (GLs n) (GLs n)) (h : Sm n V) : Sm n V :=
  res (h.2.1.comp φ.contDiff.contDiffOn hφ)
theorem preF_apply (φ : Mat n →L[ℝ] Mat n) (hφ : Set.MapsTo φ (GLs n) (GLs n)) (h : Sm n V) {g : Mat n} (hg : g ∈ GLs n) :
    (preF φ hφ h).1 g = h.1 (φ g) :=
  res_apply (h.2.1.comp φ.contDiff.contDiffOn hφ) hg
def preE (φ : Mat n →L[ℝ] Mat n) (hφ : Set.MapsTo φ (GLs n) (GLs n)) : Module.End ℂ (Sm n V) where
  toFun h := preF φ hφ h
  map_add' a b := Sm_ext fun g hg => by
    show (preF φ hφ (a + b)).1 g = (preF φ hφ a).1 g + (preF φ hφ b).1 g
    rw [preF_apply _ _ _ hg, preF_apply _ _ _ hg, preF_apply _ _ _ hg]
    rfl
  map_smul' c a := Sm_ext fun g hg => by
    show (preF φ hφ (c • a)).1 g = c • (preF φ hφ a).1 g
    rw [preF_apply _ _ _ hg, preF_apply _ _ _ hg]
    rfl
def postF (L : V →L[ℂ] V) (h : Sm n V) : Sm n V :=
  res ((L.restrictScalars ℝ).contDiff.comp_contDiffOn h.2.1)
theorem postF_apply (L : V →L[ℂ] V) (h : Sm n V) {g : Mat n} (hg : g ∈ GLs n) : (postF L h).1 g = L (h.1 g) :=
  res_apply ((L.restrictScalars ℝ).contDiff.comp_contDiffOn h.2.1) hg
def postE (L : V →L[ℂ] V) : Module.End ℂ (Sm n V) where
  toFun h := postF L h
  map_add' a b := Sm_ext fun g hg => by
    show (postF L (a + b)).1 g = (postF L a).1 g + (postF L b).1 g
    rw [postF_apply _ _ hg, postF_apply _ _ hg, postF_apply _ _ hg]
    exact map_add L _ _
  map_smul' c a := Sm_ext fun g hg => by
    show (postF L (c • a)).1 g = c • (postF L a).1 g
    rw [postF_apply _ _ hg, postF_apply _ _ hg]
    exact map_smul L c _
end GlobalTheory.CompanionTheory.RCalc


