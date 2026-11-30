-- Prove2me | Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:54:09.769142+00:00
-- url     : https://prove2.me/theorems/618f8d39-e58a-5c1f-a507-2843aa7bd208
-- title:
--   No Invariant Pairing Smaller Fock Source
-- statement:
--   Definitions and structural lemmas for No Invariant Pairing Smaller Fock Source, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cc.hex_64.Thm_GlobalTheory_FockAlg_fock_lie_and_commute
import Theorems.hex_9b.hex_68.Thm_GlobalTheory_FockPolGK_pol_locFin_weights
import Theorems.hex_cb.hex_09.Thm_GlobalTheory_PairingTensor_contrL_tmul
import Theorems.hex_9b.hex_4a.Thm_GlobalTheory_PairingTensor_contrR_tmul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.PairingTensor.contrL_tmul
attribute [local simp] GlobalTheory.PairingTensor.contrR_tmul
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
abbrev Pairing (p q : ℕ) (R : DSRep T₂) : Type :=
  Pol p q r s →ₗ[ℂ] R.HK.V →ₛₗ[starRingEnd ℂ] ℂ
def IsInvPairing {p q : ℕ} (R : DSRep T₂) (b : Pairing p q R) : Prop :=
  ∀ Z ∈ upq r s, ∀ P y, b (fockAct2 p q r s Z P) y + b P (R.HK.act Z y) = 0
def invSub (p q : ℕ) (R : DSRep T₂) : Submodule ℂ (Pairing p q R) where
  carrier := {b | IsInvPairing R b}
  zero_mem' := by intro Z _ P y; simp
  add_mem' := by
    intro a b ha hb Z hZ P y
    have h1 := ha Z hZ P y
    have h2 := hb Z hZ P y
    simp only [LinearMap.add_apply]
    linear_combination h1 + h2
  smul_mem' := by
    intro c b hb Z hZ P y
    have h1 := hb Z hZ P y
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linear_combination c * h1
variable (R : DSRep T₂)
theorem fock_comm (Z : Mat p q) (W : Mat r s) (P : Pol p q r s) :
    fockAct1 p q r s Z (fockAct2 p q r s W P) = fockAct2 p q r s W (fockAct1 p q r s Z P) := by
  have hc := (GlobalTheory.FockAlg.fock_lie_and_commute p q r s).2.2.2 Z W
  simpa using LinearMap.congr_fun hc P
def pre1 (Z : Mat p q) : invSub p q R →ₗ[ℂ] invSub p q R where
  toFun b := ⟨b.1 ∘ₗ fockAct1 p q r s Z, by
    intro W hW P y
    have hb : IsInvPairing R b.1 := b.2
    have := hb W hW (fockAct1 p q r s Z P) y
    simp only [LinearMap.comp_apply]
    rw [fock_comm]
    exact this⟩
  map_add' a b := by apply Subtype.ext; ext P y; simp
  map_smul' c b := by apply Subtype.ext; ext P y; simp
@[simp] theorem invariantFockPairingPrecompAction_coe (Z : Mat p q) (b : invSub p q R) :
    ((pre1 R Z b : invSub p q R) : Pairing p q R) = b.1 ∘ₗ fockAct1 p q r s Z := rfl
theorem invariantFockPairingPrecompAction_add (Z W : Mat p q) (b : invSub p q R) :
    pre1 R (Z + W) b = pre1 R Z b + pre1 R W b := by
  apply Subtype.ext; ext P y; simp
theorem invariantFockPairingPrecompAction_smul (c : ℂ) (Z : Mat p q) (b : invSub p q R) :
    pre1 R (c • Z) b = c • pre1 R Z b := by
  apply Subtype.ext; ext P y; simp
theorem invariantFockPairingPrecompAction_commutator (Z W : Mat p q) (b : invSub p q R) :
    pre1 R (Z * W - W * Z) b = pre1 R W (pre1 R Z b) - pre1 R Z (pre1 R W b) := by
  have hl := (GlobalTheory.FockAlg.fock_lie_and_commute p q r s).2.1 Z W
  apply Subtype.ext; ext P y
  simp [hl]
def evalB (P : Pol p q r s) (y : R.HK.V) : Module.Dual ℂ (invSub p q R) where
  toFun b := b.1 P y
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
@[simp] theorem evalB_apply (P : Pol p q r s) (y : R.HK.V) (b : invSub p q R) :
    evalB R P y b = b.1 P y := rfl
theorem dualMap_evalB (Z : Mat p q) (P : Pol p q r s) (y : R.HK.V) :
    (pre1 R Z).dualMap (evalB R P y) = evalB R (fockAct1 p q r s Z P) y := by
  ext b; rfl
def MM (p q : ℕ) : Submodule ℂ (Module.Dual ℂ (invSub p q R)) :=
  Submodule.span ℂ (Set.range fun x : Pol p q r s × R.HK.V => evalB R x.1 x.2)
theorem evalB_mem (P : Pol p q r s) (y : R.HK.V) : evalB R P y ∈ MM R p q :=
  Submodule.subset_span ⟨(P, y), rfl⟩
theorem dualMap_mem (Z : Mat p q) : ∀ φ ∈ MM R p q, (pre1 R Z).dualMap φ ∈ MM R p q := by
  intro φ hφ
  have : MM R p q ≤ (MM R p q).comap (pre1 R Z).dualMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨P, y⟩, rfl⟩
    show (pre1 R Z).dualMap (evalB R P y) ∈ MM R p q
    rw [dualMap_evalB]
    exact evalB_mem R _ _
  exact this hφ
def MMact : Mat p q →ₗ[ℂ] Module.End ℂ (MM R p q) where
  toFun Z := (pre1 R Z).dualMap.restrict (dualMap_mem R Z)
  map_add' Z W := by
    ext φ b
    simp [LinearMap.restrict_apply, LinearMap.dualMap_apply, invariantFockPairingPrecompAction_add]
  map_smul' c Z := by
    ext φ b
    simp [LinearMap.restrict_apply, LinearMap.dualMap_apply, invariantFockPairingPrecompAction_smul]
@[simp] theorem MMact_coe (Z : Mat p q) (φ : MM R p q) (b : invSub p q R) :
    ((MMact R Z φ : MM R p q) : Module.Dual ℂ (invSub p q R)) b = (φ : Module.Dual ℂ _) (pre1 R Z b) := rfl
def Ly (y : R.HK.V) : Pol p q r s →ₗ[ℂ] MM R p q where
  toFun P := ⟨evalB R P y, evalB_mem R P y⟩
  map_add' _ _ := by apply Subtype.ext; ext b; simp
  map_smul' _ _ := by apply Subtype.ext; ext b; simp
@[simp] theorem Ly_coe (y : R.HK.V) (P : Pol p q r s) :
    ((Ly R y P : MM R p q) : Module.Dual ℂ (invSub p q R)) = evalB R P y := rfl
theorem MMact_Ly (Z : Mat p q) (y : R.HK.V) (P : Pol p q r s) :
    MMact R Z (Ly R y P) = Ly R y (fockAct1 p q r s Z P) := by
  apply Subtype.ext; ext b; rfl
theorem lie_MMact : IsLieAct (MMact R (p := p) (q := q)) := by
  intro Z W
  ext φ b
  rw [MMact_coe, invariantFockPairingPrecompAction_commutator]
  simp
theorem kfin_MMact (v : MM R p q) :
    ∃ W : Submodule ℂ (MM R p q), FiniteDimensional ℂ W ∧ v ∈ W ∧ KStable (MMact R) W := by
  obtain ⟨v, hv⟩ := v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨P, y⟩, rfl⟩ := hx
    obtain ⟨W₀, hfin, hP, hK⟩ := ((GlobalTheory.FockPolGK.pol_locFin_weights p q r s).1 P).1
    refine ⟨W₀.map (Ly R y), inferInstance, ⟨P, hP, rfl⟩, ?_⟩
    rintro Z hZ _ ⟨P', hP', rfl⟩
    exact ⟨_, hK Z hZ P' hP', (MMact_Ly R Z y P').symm⟩
  | zero => exact ⟨⊥, inferInstance, Submodule.zero_mem _, fun Z _ w hw => by
      rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨W₁, f₁, m₁, k₁⟩ := ihx
    obtain ⟨W₂, f₂, m₂, k₂⟩ := ihy
    refine ⟨W₁ ⊔ W₂, inferInstance, ?_, ?_⟩
    · exact Submodule.add_mem_sup m₁ m₂
    · intro Z hZ w hw
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add]
      exact Submodule.add_mem_sup (k₁ Z hZ a ha) (k₂ Z hZ c hc)
  | smul c x hx ih =>
    obtain ⟨W₁, f₁, m₁, k₁⟩ := ih
    exact ⟨W₁, f₁, W₁.smul_mem c m₁, k₁⟩
theorem Ly_wt (y : R.HK.V) (μ : Ix p q → ℚ) :
    (wtSub (fockAct1 p q r s) μ).map (Ly R y) ≤ wtSub (MMact R) μ := by
  rintro _ ⟨P, hP, rfl⟩
  simp only [SetLike.mem_coe, wtSub, Submodule.mem_iInf, LinearMap.mem_ker] at hP ⊢
  intro a
  have := hP a
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at this ⊢
  rw [MMact_Ly, ← map_smul, ← map_sub, this, map_zero]
theorem wts_MMact (v : MM R p q) : v ∈ ⨆ μ : Ix p q → ℚ, wtSub (MMact R) μ := by
  obtain ⟨v, hv⟩ := v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨P, y⟩, rfl⟩ := hx
    have hP := ((GlobalTheory.FockPolGK.pol_locFin_weights p q r s).1 P).2
    have h1 : Ly R y P ∈ (⨆ μ : Ix p q → ℚ, wtSub (fockAct1 p q r s) μ).map (Ly R y) :=
      ⟨P, hP, rfl⟩
    rw [Submodule.map_iSup] at h1
    exact (iSup_mono fun μ => Ly_wt R y μ) h1
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih => exact Submodule.smul_mem _ c ih
def MMgk (p q : ℕ) : GKMod p q where
  V := MM R p q
  act := MMact R
  lie := lie_MMact R
  kfin := kfin_MMact R
  wts := wts_MMact R
def BB : Pol p q r s →ₗ[ℂ] R.HK.V →ₛₗ[starRingEnd ℂ] MM R p q :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun P y => Ly R y P)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by apply Subtype.ext; ext b; simp)
    (fun _ _ _ => by apply Subtype.ext; ext b; simp)
end GlobalTheory.NoInvPairing


