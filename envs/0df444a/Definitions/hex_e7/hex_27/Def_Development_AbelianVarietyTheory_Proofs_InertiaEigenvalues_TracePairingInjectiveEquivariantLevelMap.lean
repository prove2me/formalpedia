-- Prove2me | Definitions.hex_e7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePairingInjectiveEquivariantLevelMap
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePairingInjectiveEquivariantLevelMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T14:00:17.260448+00:00
-- url     : https://prove2.me/theorems/e727d632-505e-4ff2-bf2b-d4ccea01f9d9
-- title:
--   Trace Pairing Injective Equivariant Level Map
-- statement:
--   Definitions and structural lemmas for Trace Pairing Injective Equivariant Level Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TracePairingInjectiveEquivariantLevelMap.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open ReciprocityTheory.Gal
noncomputable section
namespace GlobalTheory.TraceLevel
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
  {A A' : GRep ↥(GK K) ℚ_[l] LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
  {m : A.V →ₗ[LL] A'.V →ₗ[LL] LL} {lam : LL →ₗ[ℚ_[l]] ℚ_[l]}
  (h2 : ∀ y, y ∈ LA'.T ↔ ∀ x ∈ LA.T, ∃ a : O, m x y = algebraMap O LL a)
  (hlam : ∀ a : LL, (∀ b : O, ∃ u : ℤ_[l], lam (a * algebraMap O LL b) = (u : ℚ_[l])) ↔
      ∃ b : O, algebraMap O LL b = a)
include h2 hlam in

theorem norm_le_one (x : ↥LA.T) (y : ↥LA'.T) : ‖lam (m x y)‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := (h2 y).1 y.2 x x.2
  obtain ⟨u, hu⟩ := (hlam (m x y)).2 ⟨a, ha.symm⟩ 1
  rw [map_one, mul_one] at hu
  rw [hu]
  exact u.norm_le_one
def uv (x : ↥LA.T) (y : ↥LA'.T) : ℤ_[l] :=
  ⟨lam (m x y), norm_le_one h2 hlam x y⟩
theorem coe_uv (x : ↥LA.T) (y : ↥LA'.T) :
    ((uv h2 hlam x y : ℤ_[l]) : ℚ_[l]) = lam (m x y) := rfl
theorem lam_natPow_mul (z : LL) (r : ℕ) :
    lam ((l : LL) ^ r * z) = (l : ℚ_[l]) ^ r * lam z := by
  have : (l : LL) ^ r * z = ((l : ℚ_[l]) ^ r) • z := by
    rw [Algebra.smul_def]; simp
  rw [this, map_smul, smul_eq_mul]
theorem uv_add_left (x x' : ↥LA.T) (y : ↥LA'.T) :
    uv h2 hlam (x + x') y = uv h2 hlam x y + uv h2 hlam x' y := by
  apply Subtype.ext; simp [coe_uv]
theorem uv_add_right (x : ↥LA.T) (y y' : ↥LA'.T) :
    uv h2 hlam x (y + y') = uv h2 hlam x y + uv h2 hlam x y' := by
  apply Subtype.ext; simp [coe_uv]
theorem uv_zero_left (y : ↥LA'.T) : uv h2 hlam 0 y = 0 := by
  apply Subtype.ext; simp [coe_uv]
theorem uv_zero_right (x : ↥LA.T) : uv h2 hlam x 0 = 0 := by
  apply Subtype.ext; simp [coe_uv]
theorem uv_smul_left (r : ℕ) (x : ↥LA.T) (y : ↥LA'.T) :
    uv h2 hlam ((((l : ℕ) : O) ^ r) • x) y = (l : ℤ_[l]) ^ r * uv h2 hlam x y := by
  apply Subtype.ext
  rw [coe_uv, PadicInt.coe_mul, coe_uv]
  have : (((((l : ℕ) : O) ^ r) • x : ↥LA.T) : A.V) = ((l : LL) ^ r) • (x : A.V) := by
    rw [Submodule.coe_smul, ← algebraMap_smul LL]; simp
  rw [this, map_smul, LinearMap.smul_apply, smul_eq_mul, lam_natPow_mul]
  simp
theorem uv_smul_right (r : ℕ) (x : ↥LA.T) (y : ↥LA'.T) :
    uv h2 hlam x ((((l : ℕ) : O) ^ r) • y) = (l : ℤ_[l]) ^ r * uv h2 hlam x y := by
  apply Subtype.ext
  rw [coe_uv, PadicInt.coe_mul, coe_uv]
  have : (((((l : ℕ) : O) ^ r) • y : ↥LA'.T) : A'.V) = ((l : LL) ^ r) • (y : A'.V) := by
    rw [Submodule.coe_smul, ← algebraMap_smul LL]; simp
  rw [this, map_smul, smul_eq_mul, lam_natPow_mul]
  simp
theorem toZModPow_natPow_mul (r : ℕ) (u : ℤ_[l]) :
    PadicInt.toZModPow r ((l : ℤ_[l]) ^ r * u) = 0 := by
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
abbrev lr (r : ℕ) {V : Type} [AddCommGroup V] [Module O V] (T : Submodule O V) : Submodule O ↥T :=
  Ideal.span {((l : ℕ) : O) ^ r} • ⊤
theorem mem_lr {r : ℕ} {V : Type} [AddCommGroup V] [Module O V] {T : Submodule O V} {x : ↥T}
    (hx : x ∈ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥T)) :
    ∃ x' : ↥T, (((l : ℕ) : O) ^ r) • x' = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨x', -, hx'⟩ := hx
  exact ⟨x', hx'⟩
def pr (r : ℕ) (y : ↥LA'.T) : ↥LA.T →+ ZMod (l ^ r) where
  toFun x := PadicInt.toZModPow r (uv h2 hlam x y)
  map_zero' := by rw [uv_zero_left, map_zero]
  map_add' a b := by rw [uv_add_left, map_add]
def psi0 (r : ℕ) (y : ↥LA'.T) :
    (↥LA.T ⧸ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)) →+ ZMod (l ^ r) :=
  ((((Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)).restrictScalars ℤ).liftQ
      (pr h2 hlam r y).toIntLinearMap (by
        intro x hx
        obtain ⟨x', rfl⟩ := mem_lr ((Submodule.restrictScalars_mem ℤ _ _).1 hx)
        rw [LinearMap.mem_ker]
        show PadicInt.toZModPow r (uv h2 hlam _ y) = 0
        rw [uv_smul_left, toZModPow_natPow_mul])).toAddMonoidHom.comp
    (Submodule.Quotient.restrictScalarsEquiv ℤ
      (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)).symm.toLinearMap.toAddMonoidHom
theorem tracePairingLevelMap_mk (r : ℕ) (y : ↥LA'.T) (x : ↥LA.T) :
    psi0 h2 hlam r y (Submodule.Quotient.mk x) = PadicInt.toZModPow r (uv h2 hlam x y) := by
  simp [psi0, pr]
variable {r : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod (l ^ r)) M]
  (e : (↥LA.T ⧸ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)) ≃+ M)
def psi1 (y : ↥LA'.T) : TDual (ZMod (l ^ r)) M :=
  TDual.mk (((psi0 h2 hlam r y).comp e.symm.toAddMonoidHom).toZModLinearMap (l ^ r))
theorem tracePairingLevelDual_apply (y : ↥LA'.T) (x : ↥LA.T) :
    psi1 h2 hlam e y (e (Submodule.Quotient.mk x)) = PadicInt.toZModPow r (uv h2 hlam x y) := by
  simp [psi1, tracePairingLevelMap_mk]
theorem tracePairingLevelDual_ext {φ φ' : TDual (ZMod (l ^ r)) M}
    (h : ∀ x : ↥LA.T, φ (e (Submodule.Quotient.mk x)) = φ' (e (Submodule.Quotient.mk x))) :
    φ = φ' := by
  apply TDual.ext
  intro z
  obtain ⟨q, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact h x
theorem tracePairingLevelDual_zero : psi1 h2 hlam e 0 = 0 :=
  tracePairingLevelDual_ext e fun x => by
    rw [tracePairingLevelDual_apply h2 hlam e, uv_zero_right, map_zero]; exact (LinearMap.zero_apply _).symm
theorem tracePairingLevelDual_add (y y' : ↥LA'.T) :
    psi1 h2 hlam e (y + y') = psi1 h2 hlam e y + psi1 h2 hlam e y' :=
  tracePairingLevelDual_ext e fun x => by
    rw [TDual.add_apply, tracePairingLevelDual_apply h2 hlam e, tracePairingLevelDual_apply h2 hlam e, tracePairingLevelDual_apply h2 hlam e,
      uv_add_right, map_add]
def psi1Hom : ↥LA'.T →+ TDual (ZMod (l ^ r)) M where
  toFun := psi1 h2 hlam e
  map_zero' := tracePairingLevelDual_zero h2 hlam e
  map_add' := tracePairingLevelDual_add h2 hlam e
def psiQ : (↥LA'.T ⧸ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)) →+
    TDual (ZMod (l ^ r)) M :=
  ((((Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)).restrictScalars ℤ).liftQ
      (psi1Hom h2 hlam e).toIntLinearMap (by
        intro y hy
        obtain ⟨y', rfl⟩ := mem_lr ((Submodule.restrictScalars_mem ℤ _ _).1 hy)
        rw [LinearMap.mem_ker]
        show psi1 h2 hlam e _ = 0
        refine tracePairingLevelDual_ext e fun x => ?_
        rw [tracePairingLevelDual_apply h2 hlam e, uv_smul_right, toZModPow_natPow_mul]; exact (LinearMap.zero_apply _).symm)).toAddMonoidHom.comp
    (Submodule.Quotient.restrictScalarsEquiv ℤ
      (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)).symm.toLinearMap.toAddMonoidHom
end GlobalTheory.TraceLevel
namespace GlobalTheory
end GlobalTheory


