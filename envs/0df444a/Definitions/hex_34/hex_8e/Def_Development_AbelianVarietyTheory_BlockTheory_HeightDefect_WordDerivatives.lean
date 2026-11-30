-- Prove2me | Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:09:19.924712+00:00
-- url     : https://prove2.me/theorems/348e8ddd-345e-407e-a916-685b9dd65bc3
-- title:
--   Word Derivatives
-- statement:
--   Definitions and structural lemmas for Word Derivatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/WordDerivatives.lean

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
def lieU {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | Xᴴ * J + J * X = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at hX hY ⊢
    rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm, hX, hY, add_zero]
  smul_mem' := by
    intro c X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, ← smul_add, hX, smul_zero]
  lie_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq] at hX hY ⊢
    have h1 : Xᴴ * J = -(J * X) := eq_neg_of_add_eq_zero_left hX
    have h2 : Yᴴ * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, sub_mul, mul_assoc, mul_assoc, h1, h2,
      mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h1, h2, mul_sub]
    simp only [neg_mul, neg_neg, mul_assoc]
    abel
variable {D : D7}
abbrev LieAt (V : HSp D) (τ : D.what₂.Tau) : Type := lieU (gramAt D V τ)
abbrev LieInf (V : HSp D) : Type := ∀ τ : D.what₂.Tau, LieAt V τ
open Classical in

def atPlace (V : HSp D) (τ : D.what₂.Tau) (X : LieAt V τ) : LieInf V := Pi.single τ X
def IsExpFam (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (e : LieInf V → GA D V) : Prop :=
  ∀ X, e X ∈ GinfC V ∧
    ∀ τ, infMat D.sp.cm.sig V.gram (θ τ) (e X) = NormedSpace.exp (X τ : Matrix (Fin V.rank) (Fin V.rank) ℂ)
section Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def IsSmoothInf (V : HSp D) (e : LieInf V → GA D V) (φ : GA D V → ℂ) : Prop :=
  ∀ g, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun X : (∀ τ : D.what₂.Tau, (lieU (gramAt D V τ)).toSubmodule) => φ (g * e fun τ => ⟨(X τ).1, (X τ).2⟩))
end Smooth
def lieDer (V : HSp D) (e : LieInf V → GA D V) (X : LieInf V) (φ : GA D V → ℂ) : GA D V → ℂ :=
  fun g => deriv (fun t : ℝ => φ (g * e (t • X))) 0
def wordDer (V : HSp D) (e : LieInf V → GA D V) (l : List (LieInf V)) (φ : GA D V → ℂ) : GA D V → ℂ :=
  l.foldr (lieDer V e) φ
abbrev EnvAt (V : HSp D) (τ : D.what₂.Tau) : Type := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LieAt V τ)
def envOf (V : HSp D) (τ : D.what₂.Tau) (w : List (LieAt V τ) →₀ ℂ) : EnvAt V τ :=
  w.sum fun l c => c • (l.map fun X => UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)).prod
def envDer (V : HSp D) (e : LieInf V → GA D V) (τ : D.what₂.Tau) (w : List (LieAt V τ) →₀ ℂ) (φ : GA D V → ℂ) :
    GA D V → ℂ :=
  w.sum fun l c => c • wordDer V e (l.map (atPlace V τ)) φ
def IsZFiniteAt (V : HSp D) (e : LieInf V → GA D V) (τ : D.what₂.Tau) (φ : GA D V → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ {ψ : GA D V → ℂ |
    ∃ w : List (LieAt V τ) →₀ ℂ, envOf V τ w ∈ Subalgebra.center ℂ (EnvAt V τ) ∧ ψ = envDer V e τ w φ})
def finCoord (D : D7) (y : Af D.host.F ⊗[D.host.F] D.host.E) : Fin (Module.finrank D.host.F D.host.E) → Af D.host.F :=
  (Algebra.TensorProduct.basis (Af D.host.F) (Module.finBasis D.host.F D.host.E)).repr y
def finNorm (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D V) : NNReal :=
  Finset.univ.sup fun p : Fin V.rank × Fin V.rank × Fin (Module.finrank D.host.F D.host.E) =>
    ‖evalV D.host.F v (finCoord D (finMat D.sp.cm.sig V.gram g p.1 p.2.1) p.2.2)‖₊
def finHt (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D V) : NNReal :=
  max 1 (max (finNorm V v g) (finNorm V v g⁻¹))
def infNorm (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau) (g : GA D V) :
    NNReal :=
  ‖Matrix.toEuclideanCLM (n := Fin V.rank) (𝕜 := ℂ) (infMat D.sp.cm.sig V.gram (θ τ) g)‖₊
def infHt (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau) (g : GA D V) :
    NNReal :=
  max 1 (max (infNorm θ V τ g) (infNorm θ V τ g⁻¹))
def height (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (g : GA D V) : NNReal :=
  (∏ τ, infHt θ V τ g) * ∏ᶠ v, finHt V v g
def IsUnifModerate (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (e : LieInf V → GA D V)
    (φ : GA D V → ℂ) : Prop :=
  ∃ N : ℕ, ∀ l : List (LieInf V), ∃ C : ℝ, ∀ g, ‖wordDer V e l φ g‖ ≤ C * (height θ V g : ℝ) ^ N
def IsSmoothAutForm (V : HSp D) (φ : GA D V → ℂ) : Prop :=
  IsAutFun V φ ∧
    AllSome (IsInfFam (D := D)) fun θ => AllSome (IsExpFam θ V) fun e =>
      IsSmoothInf V e φ ∧ (∀ τ, IsZFiniteAt V e τ φ) ∧ IsUnifModerate θ V e φ
def FormsTied {X : ThetaX D} (T : ThetaTied D X) : Prop :=
  ∀ (V : HSp D) (φ : GA D V → ℂ), (∃ F : X.AF V, T.ev V F = φ) ↔ IsSmoothAutForm V φ
end GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
end


