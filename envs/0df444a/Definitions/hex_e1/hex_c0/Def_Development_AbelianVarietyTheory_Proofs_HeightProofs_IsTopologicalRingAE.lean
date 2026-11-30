-- Prove2me | Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:23:22.312204+00:00
-- url     : https://prove2.me/theorems/e1c06de7-51cc-5cf8-a3ff-00e8959c09ce
-- title:
--   Is Topological Ring AE
-- statement:
--   Definitions and structural lemmas for Is Topological Ring AE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTopologicalRingAE.lean

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FockOrthogonalDecomposition
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
namespace GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abstract
variable {G R : Type} [AddCommGroup G] [NormedAddCommGroup R] [NormedSpace ℝ R]
def Sm (ι : R →+ G) (f : G → ℂ) : Prop := ∀ w, ContDiff ℝ ∞ fun x : R => f (w + ι x)
def hD (ι : R →+ G) (π : G →+ R) (om : R →ₗ[ℝ] R →ₗ[ℝ] ℝ) (u : R) (f : G → ℂ) : G → ℂ :=
  fun w => deriv (fun t : ℝ =>
    Complex.exp (-(Real.pi * Complex.I) * (om (π w) (t • u) : ℝ)) * f (w + ι (t • u))) 0
def Killed {I M : Type} [AddCommGroup M] [Module ℂ M] (a : I → Module.End ℂ M) (N : ℕ) (m : M) : Prop :=
  ∀ l : List I, l.length = N → l.foldr (fun i x => a i x) m = 0
end Abstract
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
structure Chart (θ : InfFam D) (σ : (D.what₂.Tau → ℂ) →+ AE D) : Prop where
  inf : IsInfFam θ
  cont : Continuous σ
  fin : ∀ z, finPart D (σ z) = 0
  comp : ∀ z τ, θ τ (infPart D (σ z)) = z τ
  ext : ∀ a : AE D, finPart D a = 0 → (∀ τ, θ τ (infPart D a) = 0) → a = 0
abbrev RW (V W : HSp D) : Type := D.what₂.Tau → Fin V.rank → Fin W.rank → ℂ
def piW (θ : InfFam D) (V W : HSp D) : WA V W →+ RW V W where
  toFun x := fun τ i j => θ τ (infPart D (x i j))
  map_zero' := by funext τ i j; simp
  map_add' x y := by
    funext τ i j
    show θ τ (infPart D (x i j + y i j)) = θ τ (infPart D (x i j)) + θ τ (infPart D (y i j))
    rw [RingHom.map_add, RingHom.map_add]
def iotaW (σ : (D.what₂.Tau → ℂ) →+ AE D) (V W : HSp D) : RW V W →+ WA V W where
  toFun z := Matrix.of fun i j => σ fun τ => z τ i j
  map_zero' := by ext i j; exact σ.map_zero
  map_add' x y := by ext i j; exact σ.map_add (fun τ => x τ i j) (fun τ => y τ i j)
theorem symplC_add_left (V W : HSp D) (τ : D.what₂.Tau) (x x' y : WC V W) :
    symplC V W τ (x + x') y = symplC V W τ x y + symplC V W τ x' y := by
  unfold symplC hC
  split_ifs <;> simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
theorem symplC_add_right (V W : HSp D) (τ : D.what₂.Tau) (x y y' : WC V W) :
    symplC V W τ x (y + y') = symplC V W τ x y + symplC V W τ x y' := by
  unfold symplC hC
  split_ifs <;> simp only [Matrix.add_apply, mul_add, add_mul, map_add, Finset.sum_add_distrib, Complex.add_re]
theorem hC_smul_right (V W : HSp D) (τ : D.what₂.Tau) (c : ℂ) (x y : WC V W) :
    hC V W τ x (c • y) = c * hC V W τ x y := by
  unfold hC
  split_ifs <;> simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
theorem hC_smul_left (V W : HSp D) (τ : D.what₂.Tau) (c : ℂ) (x y : WC V W) :
    hC V W τ (c • x) y = starRingEnd ℂ c * hC V W τ x y := by
  unfold hC
  split_ifs <;> simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul] <;>
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
theorem symplC_smul_left (V W : HSp D) (τ : D.what₂.Tau) (c : ℝ) (x y : WC V W) :
    symplC V W τ (c • x) y = c * symplC V W τ x y := by
  unfold symplC
  rw [← Complex.coe_smul, hC_smul_right, mul_left_comm, Complex.re_ofReal_mul]; ring
theorem symplC_smul_right (V W : HSp D) (τ : D.what₂.Tau) (c : ℝ) (x y : WC V W) :
    symplC V W τ x (c • y) = c * symplC V W τ x y := by
  unfold symplC
  rw [← Complex.coe_smul, hC_smul_left, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]; ring
def omR (V W : HSp D) : RW V W →ₗ[ℝ] RW V W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ τ, symplC V W τ (x τ) (y τ))
    (fun x x' y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun τ _ => symplC_add_left V W τ _ _ _)
    (fun c x y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => symplC_smul_left V W τ c _ _)
    (fun x y y' => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun τ _ => symplC_add_right V W τ _ _ _)
    (fun c x y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => symplC_smul_right V W τ c _ _)
theorem jAt_add (V W : HSp D) (τ : D.what₂.Tau) (s s') (x y : WC V W) :
    jAt V W τ s s' (x + y) = jAt V W τ s s' x + jAt V W τ s s' y := by
  unfold jAt actC
  split_ifs <;> simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
theorem jAt_smul (V W : HSp D) (τ : D.what₂.Tau) (s s') (c : ℝ) (x : WC V W) :
    jAt V W τ s s' (c • x) = c • jAt V W τ s s' x := by
  unfold jAt actC
  split_ifs <;> simp only [Matrix.mul_smul, Matrix.smul_mul] <;> exact smul_comm _ _ _
def jR (V W : HSp D) (s : InvFam V) (s' : InvFam W) : RW V W →ₗ[ℝ] RW V W where
  toFun x := fun τ => jAt V W τ (s τ) (s' τ) (x τ)
  map_add' x y := by funext τ; exact jAt_add V W τ _ _ _ _
  map_smul' c x := by funext τ; exact jAt_smul V W τ _ _ c _
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
instance isModuleTopology_AE : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
instance isTopologicalRing_AE : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
def IsCart {n : ℕ} (G t : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  t * t = 1 ∧ tᴴ * G * t = G ∧ (G * t).PosDef
def Rel (V : HSp D) (τ : D.what₂.Tau) (A : Matrix (Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2) (Fin V.rank) ℂ)
    (s : Module.End D.host.E V.V) : Prop :=
  Aᴴ * Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * A = gramAt D V τ ∧
    Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * A = A * thAt V τ s
def Adapted (V : HSp D) (b : Module.Basis (Fin V.rank) D.host.E V.V) (s : InvFam V) : Prop :=
  (∀ i j, i ≠ j → V.hT (b i) (b j) = 0) ∧ ∀ τ i, s τ (b i) = b i ∨ s τ (b i) = -b i
end GlobalTheory.FockCompare
end


