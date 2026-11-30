-- Prove2me | Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:00:54.208333+00:00
-- url     : https://prove2.me/theorems/67ac8270-ba13-5226-a990-c904bd9a5e2c
-- title:
--   Exists Is Haar Measure SUJ
-- statement:
--   Definitions and structural lemmas for Exists Is Haar Measure SUJ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def SUset (ε : Fin n → Bool) : Set (Matrix (Fin n) (Fin n) ℂ) := {g | g ∈ UJset ε ∧ g.det = 1}
def KS (ε : Fin n → Bool) : Set (Matrix (Fin n) (Fin n) ℂ) := {g | g ∈ Kset ε ∧ g.det = 1}
def SUJ (ε : Fin n → Bool) : Subgroup (UJ ε) where
  carrier := {g | (umat g).det = 1}
  one_mem' := by simp [umat]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, umat, Subgroup.coe_mul, Units.val_mul, Matrix.det_mul] at *
    rw [ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, umat] at *
    have h : ((a⁻¹ : UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * (a : (Matrix (Fin n) (Fin n) ℂ)ˣ).val = 1 := by
      rw [← Units.val_mul]; simp
    have h2 := congrArg Matrix.det h
    rwa [Matrix.det_mul, ha, mul_one, Matrix.det_one] at h2
def rhoCh (ε : Fin n → Bool) (lam : Fin n → ℝ) : Fin n → ℝ := fun a =>
  (((univ.filter fun b => lam b < lam a ∧ ε b = ε a).card : ℝ) -
    ((univ.filter fun b => lam a < lam b ∧ ε b = ε a).card : ℝ)) / 2
def rhoNh (ε : Fin n → Bool) (lam : Fin n → ℝ) : Fin n → ℝ := fun a =>
  (((univ.filter fun b => lam b < lam a ∧ ε b ≠ ε a).card : ℝ) -
    ((univ.filter fun b => lam a < lam b ∧ ε b ≠ ε a).card : ℝ)) / 2
def lowCh (ε : Fin n → Bool) (lam : Fin n → ℝ) : Fin n → ℝ := lam + rhoNh ε lam - rhoCh ε lam
def Above (P : Fin n → Fin n → Prop) (μ Λ : Fin n → ℝ) : Prop :=
  ∃ c : Fin n → Fin n → ℕ, (∀ a b, c a b ≠ 0 → P a b) ∧ Λ = μ + ∑ a, ∑ b, (c a b : ℝ) • root a b
def IsParS (lam : Fin n → ℝ) : Prop :=
  ∑ a, lam a = 0 ∧ Function.Injective lam ∧ ∀ a b, ∃ m : ℤ, lam a - lam b = (m : ℝ)
def IsParU (lam : Fin n → ℝ) : Prop :=
  Function.Injective lam ∧ ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)
def E0 (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single a b 1 - (if a = b then (n : ℂ)⁻¹ else 0) • (1 : Matrix (Fin n) (Fin n) ℂ)
def EwordS (ε : Fin n → Bool) (w : List (Fin n × Fin n)) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) :
    Matrix (Fin n) (Fin n) ℂ → ℂ :=
  w.foldr (fun p G => Ec ε (E0 p.1 p.2) G) f
def gelfS (ε : Fin n → Bool) (m : ℕ) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ → ℂ :=
  fun g => ∑ a : Fin (m + 1) → Fin n, EwordS ε (cycWord a) f g
def SmoothS (ε : Fin n → Bool) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop :=
  ∀ g₀ ∈ SUset ε, ∃ (U : Set (Matrix (Fin n) (Fin n) ℂ)) (F : Matrix (Fin n) (Fin n) ℂ → ℂ),
    IsOpen U ∧ g₀ ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ ∀ g ∈ U, g ∈ SUset ε → f g = F g
section Rep
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
def IsSqIntS (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∀ μ : Measure (SUJ ε), μ.IsHaarMeasure → ∀ v w : H, MemLp (fun g : SUJ ε => ⟪w, σ (umat g.1) v⟫_ℂ) 2 μ
def IsSqIntIrrS (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  CompleteSpace H ∧ Nontrivial H ∧ IsURepOn (SUset ε) σ ∧ IsIrredOn (SUset ε) σ ∧ IsSqIntS ε σ
def Stable (K : Set (Matrix (Fin n) (Fin n) ℂ)) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (S : Submodule ℂ H) : Prop :=
  ∀ g ∈ K, ∀ v ∈ S, σ g v ∈ S
def IsKFinS (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) : Prop :=
  ∃ S : Submodule ℂ H, FiniteDimensional ℂ S ∧ v ∈ S ∧ Stable (KS ε) σ S
def HasInfCharS (ε : Fin n → Bool) (χ : Fin n → ℂ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∀ v w : H, IsKFinS ε σ v → IsKFinS ε σ w →
    SmoothS ε (fun g => ⟪w, σ g v⟫_ℂ) ∧
      ∀ m : ℕ, ∀ g ∈ SUset ε, gelfS ε m (fun g => ⟪w, σ g v⟫_ℂ) g = gelfVal χ (m + 1) * ⟪w, σ g v⟫_ℂ
def IsWtS (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (μ : Fin n → ℝ) (v : H) : Prop :=
  ∀ θ : Fin n → ℝ, ∑ a, θ a = 0 →
    σ (Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I))) v =
      Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • v
def IsKTypeS (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (Λ : Fin n → ℝ)
    (S : Submodule ℂ H) : Prop :=
  ∑ a, Λ a = 0 ∧ FiniteDimensional ℂ S ∧ Stable (KS ε) σ S ∧
    (∀ S' : Submodule ℂ H, S' ≤ S → Stable (KS ε) σ S' → S' = ⊥ ∨ S' = S) ∧
    (∃ v ∈ S, v ≠ 0 ∧ IsWtS σ Λ v) ∧
    ∀ (μ : Fin n → ℝ) (v : H), ∑ a, μ a = 0 → v ∈ S → v ≠ 0 → IsWtS σ μ v →
      Above (fun a b => lam b < lam a ∧ ε a = ε b) μ Λ
def IsKTypeU (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (Λ : Fin n → ℝ)
    (S : Submodule ℂ H) : Prop :=
  FiniteDimensional ℂ S ∧ Stable (Kset ε) σ S ∧
    (∀ S' : Submodule ℂ H, S' ≤ S → Stable (Kset ε) σ S' → S' = ⊥ ∨ S' = S) ∧
    (∃ v ∈ S, v ≠ 0 ∧ IsWtOn (Kset ε) σ Λ v) ∧
    ∀ (μ : Fin n → ℝ) (v : H), v ∈ S → v ≠ 0 → IsWtOn (Kset ε) σ μ v →
      Above (fun a b => lam b < lam a ∧ ε a = ε b) μ Λ
def IsHCS (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  IsSqIntIrrS ε σ ∧ HasInfCharS ε (fun a => (lam a : ℂ)) σ ∧
    (∃! S : Submodule ℂ H, IsKTypeS ε lam σ (lowCh ε lam) S) ∧
    ∀ (μ : Fin n → ℝ) (S : Submodule ℂ H), IsKTypeS ε lam σ μ S → Above (fun a b => lam b < lam a) (lowCh ε lam) μ
def IsHCU (ε : Fin n → Bool) (lam : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  IsSqIntIrr ε σ ∧ HasInfChar ε (fun a => (lam a : ℂ)) σ ∧
    (∃! S : Submodule ℂ H, IsKTypeU ε lam σ (lowCh ε lam) S) ∧
    ∀ (μ : Fin n → ℝ) (S : Submodule ℂ H), IsKTypeU ε lam σ μ S → Above (fun a b => lam b < lam a) (lowCh ε lam) μ
def EquivOn (G : Set (Matrix (Fin n) (Fin n) ℂ)) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) : Prop :=
  ∃ T : H ≃ₗᵢ[ℂ] H', ∀ g ∈ G, ∀ v, T (σ g v) = σ' g (T v)
def Ext (ε : Fin n → Bool) (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ g ∈ SUset ε, π (z • g) = z ^ m • π' g
end Rep
structure Fam (n : ℕ) : Type 1 where
  H : (Fin n → ℝ) → Type
  nacg : ∀ lam, NormedAddCommGroup (H lam)
  ips : ∀ lam, InnerProductSpace ℂ (H lam)
  π : ∀ lam, Matrix (Fin n) (Fin n) ℂ → (H lam →L[ℂ] H lam)
attribute [instance] Fam.nacg Fam.ips
def ConjK (ε : Fin n → Bool) (lam lam' : Fin n → ℝ) : Prop :=
  ∃ w : Equiv.Perm (Fin n), (∀ a, ε (w a) = ε a) ∧ lam' = lam ∘ w
def ParamS (ε : Fin n → Bool) (F : Fam n) : Prop :=
  (∀ lam, IsParS lam → IsHCS ε lam (F.π lam)) ∧
    ∀ lam lam', IsParS lam → IsParS lam' → (EquivOn (SUset ε) (F.π lam) (F.π lam') ↔ ConjK ε lam lam')
def ExhaustS (ε : Fin n → Bool) (F : Fam n) : Prop :=
  ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')),
    IsSqIntIrrS ε σ → ∃ lam, IsParS lam ∧ EquivOn (SUset ε) σ (F.π lam)
def ClassS (ε : Fin n → Bool) : Prop := ∃ F : Fam n, ParamS ε F ∧ ExhaustS ε F
def ClassF (ε : Fin n → Bool) : Prop :=
  ∃ F : Fam n, (∀ lam, IsParU lam → IsHCU ε lam (F.π lam)) ∧
    (∀ lam lam', IsParU lam → ConjK ε lam lam' → EquivOn (UJset ε) (F.π lam) (F.π lam')) ∧
    ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')),
      IsSqIntIrr ε σ → ∃ lam, IsParU lam ∧ EquivOn (UJset ε) σ (F.π lam)
def ClassU (n : ℕ) : Prop :=
  ∃ (H : (Fin n → Bool) → (Fin n → ℝ) → Type) (_ : ∀ ε lam, NormedAddCommGroup (H ε lam))
    (_ : ∀ ε lam, InnerProductSpace ℂ (H ε lam)) (π : ∀ ε lam, Matrix (Fin n) (Fin n) ℂ → (H ε lam →L[ℂ] H ε lam)),
    (∀ ε lam, IsHCParam lam → IsHCDS ε lam (π ε lam)) ∧
    ∀ (ε : Fin n → Bool) (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')), IsSqIntIrr ε σ' →
      ∃ (s : Equiv.Perm (Fin n)) (mu : Fin n → ℝ), IsHCParam mu ∧ (∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) ∧
        UEquiv (ε ∘ s) (fun g => σ' (g.submatrix s.symm s.symm)) (π (ε ∘ s) mu)
def stdFam (n : ℕ) : Fam n where
  H := fun _ => EuclideanSpace ℂ (Fin n)
  nacg := fun _ => inferInstance
  ips := fun _ => inferInstance
  π := fun _ => stdRep
end GlobalTheory.DSSU
end


