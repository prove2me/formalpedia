-- Prove2me | Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:52:45.026591+00:00
-- url     : https://prove2.me/theorems/0d1cfeed-a89b-5e97-9145-7b276bf847a2
-- title:
--   Gelfand Operators Commute
-- statement:
--   Definitions and structural lemmas for Gelfand Operators Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7e.hex_7b.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_add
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
open Matrix Finset
open scoped ContDiff ComplexConjugate
namespace GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
section Alg
variable {A : Type*} [Ring A] [Algebra ℂ A]
end Alg
section End
variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
end End
section Sm
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
variable (n V) in

def Sm : Submodule ℂ (Mat n → V) where
  carrier := {f | ContDiffOn ℝ ∞ f (GLs n) ∧ ∀ g, g ∉ GLs n → f g = 0}
  add_mem' := fun {f h} hf hh => ⟨hf.1.add hh.1, fun g hg => by simp [hf.2 g hg, hh.2 g hg]⟩
  zero_mem' := ⟨contDiffOn_const (c := (0 : V)), fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun g hg => by simp [hf.2 g hg]⟩
theorem Sm.sm (x : Sm n V) : ContDiffOn ℝ ∞ x.1 (GLs n) := x.2.1
theorem Sm.ext' {x y : Sm n V} (h : ∀ g ∈ GLs n, x.1 g = y.1 g) : x = y := by
  apply Subtype.ext
  funext g
  by_cases hg : g ∈ GLs n
  · exact h g hg
  · rw [x.2.2 g hg, y.2.2 g hg]
def cut (F : Mat n → V) (hF : ContDiffOn ℝ ∞ F (GLs n)) : Sm n V :=
  ⟨(GLs n).indicator F, hF.congr (fun g hg => Set.indicator_of_mem hg F), fun g hg => Set.indicator_of_notMem hg F⟩
theorem cut_apply {F : Mat n → V} (hF : ContDiffOn ℝ ∞ F (GLs n)) {g : Mat n} (hg : g ∈ GLs n) : (cut F hF).1 g = F g :=
  Set.indicator_of_mem hg F
def lift (D : (Mat n → V) → (Mat n → V')) (hs : ∀ f, ContDiffOn ℝ ∞ f (GLs n) → ContDiffOn ℝ ∞ (D f) (GLs n))
    (ha : ∀ f f', ContDiffOn ℝ ∞ f (GLs n) → ContDiffOn ℝ ∞ f' (GLs n) → Set.EqOn (D (f + f')) (D f + D f') (GLs n))
    (hc : ∀ (c : ℂ) f, ContDiffOn ℝ ∞ f (GLs n) → Set.EqOn (D (c • f)) (c • D f) (GLs n)) : Sm n V →ₗ[ℂ] Sm n V' where
  toFun x := cut (D x.1) (hs _ (Sm.sm x))
  map_add' x y := Sm.ext' fun g hg => by
    have e : ∀ z : Sm n V, (cut (D z.1) (hs _ (Sm.sm z))).1 g = D z.1 g := fun z => cut_apply _ hg
    show (cut (D (x + y).1) _).1 g = (cut (D x.1) _).1 g + (cut (D y.1) _).1 g
    rw [e, e, e]
    exact ha _ _ (Sm.sm x) (Sm.sm y) hg
  map_smul' c x := Sm.ext' fun g hg => by
    have e : ∀ z : Sm n V, (cut (D z.1) (hs _ (Sm.sm z))).1 g = D z.1 g := fun z => cut_apply _ hg
    show (cut (D (c • x).1) _).1 g = c • (cut (D x.1) _).1 g
    rw [e, e]
    exact hc c _ (Sm.sm x) hg
def rd (X : Mat n) : Module.End ℂ (Sm n V) :=
  lift (Rd X) (fun _ hf => Rd_contDiffOn X hf) (fun _ _ hf hf' => Rd_add X hf hf') (fun c _ hf => Rd_smul c X hf)
def eps (s : Bool) : ℂ := if s then -Complex.I else Complex.I
def T (s : Bool) (Z : Mat n) : Module.End ℂ (Sm n V) := (1 / 2 : ℂ) • (rd Z + eps s • rd (Complex.I • Z))
def kap : Bool → ℂ →+* ℂ
  | true => RingHom.id ℂ
  | false => starRingEnd ℂ
def eM (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (n : ℕ) (s : Bool) : Matrix (Fin n) (Fin n) (Module.End ℂ (Sm n V)) :=
  Matrix.of fun a b => T s (Matrix.single a b 1)
def tr (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (n : ℕ) (s : Bool) (m : ℕ) : Module.End ℂ (Sm n V) :=
  ((eM V n s) ^ m).trace
end Sm
section Main
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
theorem mul_mem {x y : Mat n} (hx : x ∈ GLs n) (hy : y ∈ GLs n) : x * y ∈ GLs n := by
  simp only [GLs, Set.mem_setOf_eq, Matrix.det_mul] at *
  exact mul_ne_zero hx hy
theorem rtr_smooth (h : Mat n) (hh : h ∈ GLs n) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) :
    ContDiffOn ℝ ∞ (fun y => f (y * h)) (GLs n) :=
  hf.comp (mulR h).contDiff.contDiffOn fun _ hy => mul_mem hy hh
theorem ltr_smooth (h : Mat n) (hh : h ∈ GLs n) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) :
    ContDiffOn ℝ ∞ (fun y => f (h * y)) (GLs n) :=
  hf.comp (mulL h).contDiff.contDiffOn fun _ hy => mul_mem hh hy
def rtr (h : Mat n) (hh : h ∈ GLs n) : Module.End ℂ (Sm n V) :=
  lift (fun f y => f (y * h)) (fun _ hf => rtr_smooth h hh hf) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
def ltr (h : Mat n) (hh : h ∈ GLs n) : Module.End ℂ (Sm n V) :=
  lift (fun f y => f (h * y)) (fun _ hf => ltr_smooth h hh hf) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
def cmap (A : V →L[ℂ] V') : Sm n V →ₗ[ℂ] Sm n V' :=
  lift (fun f y => A (f y))
    (fun _ hf => (A.restrictScalars ℝ).contDiff.comp_contDiffOn hf)
    (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
end Main
end GlobalTheory.CompanionTheory.GelC


