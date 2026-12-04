-- Prove2me | Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsCyclicClassPolynomial
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NotIsCyclicClassPolynomial
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:36:23.083802+00:00
-- url     : https://prove2.me/theorems/1e843f80-9ef0-5b95-8060-9da351cc1be0
-- title:
--   Not Is Cyclic Class Polynomial
-- statement:
--   Definitions and structural lemmas for Not Is Cyclic Class Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsCyclicClassPolynomial.lean

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HT
def IsWeil (q : ℕ) {L : Type} [Field L] [CharZero L] (π : L) : Prop :=
  IsIntegral ℤ π ∧ ∀ z : ℂ, aeval z (minpoly ℚ π) = 0 → ‖z‖ ^ 2 = q
def IsLieType {R O : Type} [CommRing R] [CommRing O] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (a : OAct O G) {I : Type} [Fintype I] [DecidableEq I] (φ : I → O →+* R) : Prop :=
  ∃ b : Module.Basis I R (GlobalTheory.Serre.Lie a), ∀ x : O,
    (LinearMap.toMatrix b b (DistribSMul.toLinearMap R (GlobalTheory.Serre.Lie a) x)).charpoly = ∏ i, (X - C (φ i x))
def IsLocalInt (O K : Type) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] : Prop :=
  ∃ _ : IsDomain O, IsDiscreteValuationRing O ∧ IsFractionRing O K ∧ Finite (IsLocalRing.ResidueField O) ∧
    IsAdicComplete (IsLocalRing.maximalIdeal O) O
def IsUnrFrob (O K L : Type) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] [Field L] [Algebra K L]
    [Algebra O L] (σ : L ≃ₐ[K] L) : Prop :=
  IsLocalInt O K ∧ IsScalarTower O K L ∧
  FiniteDimensional K L ∧ IsGalois K L ∧ (∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) ∧
    ∀ x : integralClosure O L, ∃ y ∈ (IsLocalRing.maximalIdeal O).map (algebraMap O (integralClosure O L)),
      σ x - (x : L) ^ Nat.card (IsLocalRing.ResidueField O) = y
def IsCyclicClass (K L D : Type) [Field K] [Field L] [Algebra K L] [Ring D] [Algebra K D] (σ : L ≃ₐ[K] L)
    (c : K) : Prop :=
  FiniteDimensional K D ∧ Algebra.IsCentral K D ∧ IsSimpleRing D ∧
  FiniteDimensional K L ∧ IsGalois K L ∧ (∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) ∧ c ≠ 0 ∧
  ∃ (N : Type) (_ : AddCommGroup N) (_ : Module L N) (_ : Module K N) (_ : IsScalarTower K L N)
    (_ : FiniteDimensional L N) (ρ : Dᵐᵒᵖ →ₐ[K] Module.End L N) (Ψ : N →+ N),
    Module.finrank L N ^ 2 = Module.finrank K D ∧ (∀ (x : L) (n : N), Ψ (x • n) = σ x • Ψ n) ∧
    (∀ d n, Ψ (ρ d n) = ρ d (Ψ n)) ∧ ∀ n, Ψ^[Module.finrank K L] n = c • n
def HasInv (O K D : Type) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] [Ring D] [Algebra K D]
    (r : ℚ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra O L) (_ : IsScalarTower O K L) (σ : L ≃ₐ[K] L)
    (ϖ : O) (u : Oˣ) (m z : ℤ), IsUnrFrob O K L σ ∧ Irreducible ϖ ∧
    IsCyclicClass K L D σ (algebraMap O K u * algebraMap O K ϖ ^ m) ∧
    r = (m : ℚ) / (Module.finrank K L : ℚ) + z
def IsPowEnd {p : ℕ} {k : Type} [CommRing k] (q : ℕ) {G : PDivGroup p k} (π : G ⟶ G) : Prop :=
  ∀ (n : ℕ) (x : G.A n), π.app n x = x ^ q
def WittFOn (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (P : PDivGroup p k → Prop) : Prop :=
  ∃ (M : {G // P G} → ModuleCat.{0} (WittVector p k))
    (map : ∀ G H : {G // P G}, (G.1 ⟶ H.1) →+ (M H →ₗ[WittVector p k] M G))
    (red : ∀ G : {G // P G},
      M G →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.1.RigExt)
    (F : ∀ G : {G // P G}, M G →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M G)
    (V : ∀ G : {G // P G},
      M G →ₛₗ[((WittVector.frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k)] M G),
    (∀ G : {G // P G}, Module.Free (WittVector p k) (M G) ∧ Module.Finite (WittVector p k) (M G) ∧
      Module.finrank (WittVector p k) (M G) = G.1.height ∧
      Function.Surjective (red G) ∧ (∀ m, red G m = 0 ↔ ∃ n, m = p • n) ∧
      map G G (𝟙 G.1) = LinearMap.id ∧ (∀ m, F G (V G m) = p • m) ∧ (∀ m, V G (F G m) = p • m) ∧
      ∀ (a : ℕ) (π : G.1 ⟶ G.1), (∀ x : k, x ^ p ^ a = x) → IsPowEnd (p ^ a) π →
        ∀ m, map G G π m = (F G)^[a] m) ∧
    (∀ (G H K : {G // P G}) (f : G.1 ⟶ H.1) (g : H.1 ⟶ K.1),
      map G K (f ≫ g) = map G H f ∘ₗ map H K g) ∧
    ∀ (G H : {G // P G}) (f : G.1 ⟶ H.1) (m : M H),
      red G (map G H f m) = PDivGroup.rigExtMap f (red H m) ∧ map G H f (F H m) = F G (map G H f m) ∧
        map G H f (V H m) = V G (map G H f m)
section Examples
open Quaternion
instance quaternion_isCentral : Algebra.IsCentral ℝ ℍ[ℝ] := ⟨fun z hz => by
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨i, i1, i2, i3, i4⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j1, j2, j3, j4⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have hi := hz i
  have hj := hz j
  rw [Quaternion.ext_iff] at hi hj
  simp [i1, i2, i3, i4, j1, j2, j3, j4] at hi hj
  refine Algebra.mem_bot.2 ⟨z.re, ?_⟩
  ext <;> simp <;> linarith⟩
end Examples
end GlobalTheory.HT


