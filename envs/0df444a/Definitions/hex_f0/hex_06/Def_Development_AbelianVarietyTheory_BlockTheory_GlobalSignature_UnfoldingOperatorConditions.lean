-- Prove2me | Definitions.hex_f0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnfoldingOperatorConditions
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnfoldingOperatorConditions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:03:48.435649+00:00
-- url     : https://prove2.me/theorems/f00666d0-9ea3-5981-b7dd-4870aa3e820a
-- title:
--   Unfolding Operator Conditions
-- statement:
--   Definitions and structural lemmas for Unfolding Operator Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/UnfoldingOperatorConditions.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
open Formalism.L2.Col Formalism.L2.Col.Loc
variable {E : Type} [Field E] [NumberField E]
def IsLatAt (P : HeightOneSpectrum (𝓞 E)) {N : ℕ} (Λ : Submodule (𝓞 E) (Fin N → E)) : Prop :=
  ∃ g : (Fin N → E) ≃ₗ[E] (Fin N → E), ∀ v, v ∈ Λ ↔ ∀ l, IntAt P (g.symm v l)
def aux (E : Type) [Field E] (n c i : ℕ) : Fin (n + c) → E := eN E (n + c) (n + (i - 1))
def unfoldedCoordinate {E : Type} [Field E] (n c i : ℕ) (v : Fin (n + c) → E) : E := atN v (n + (i - 1))
def IsNormalForm (P : HeightOneSpectrum (𝓞 E)) {n' c' : ℕ} (L' : Submodule (𝓞 E) (Fin n' → E)) (e : ℕ → ℤ) (z : Fin n' → E)
    (Λ' : Submodule (𝓞 E) (Fin (n' + c') → E)) : Prop :=
  ∀ v, v ∈ Λ' ↔ ∃ l ∈ L', ∃ s : ℕ → E, (∀ i, IntAt P (s i)) ∧
    v = inX E n' c' l + (s 1 * (qOf P : E) ^ e 1) • (aux E n' c' 1 + inX E n' c' z) +
      ∑ i ∈ Finset.Icc 2 c', (s i * (qOf P : E) ^ e i) • aux E n' c' i
def CoordinateImageOfLattice (P : HeightOneSpectrum (𝓞 E)) {n c : ℕ} (Λ : Submodule (𝓞 E) (Fin (n + c) → E)) (i : ℕ) (m : ℤ) : Prop :=
  ∀ s : E, (∃ v ∈ Λ, v ∈ Ufl E n c i ∧ unfoldedCoordinate n c i v = s) ↔ ∃ u : E, IntAt P u ∧ s = (qOf P : E) ^ m * u
structure CondO {K : Type} [Field K] (P : HeightOneSpectrum (𝓞 E)) (psi : E → K) (D : ℕ) : Prop where
  add : ∀ x y : E, IntAt P ((qOf P : E) ^ D * x) → IntAt P ((qOf P : E) ^ D * y) → psi (x + y) = psi x * psi y
  int : ∀ x : E, IntAt P x → psi x = 1
  ne : psi ((qOf P : E)⁻¹) ≠ 1
def SuppIn {K : Type} [Field K] {N' N : ℕ} (Λ' : Submodule (𝓞 E) (Fin N' → E)) (Λ : Submodule (𝓞 E) (Fin N → E))
    (Ψ : SF E K N' N) : Prop :=
  ∀ x, Ψ x ≠ 0 → ∀ v ∈ Λ', x v ∈ Λ
def InvUnder {K : Type} [Field K] (P : HeightOneSpectrum (𝓞 E)) {N' N : ℕ} (Λ' : Submodule (𝓞 E) (Fin N' → E))
    (Λ : Submodule (𝓞 E) (Fin N → E)) (Ψ : SF E K N' N) : Prop :=
  ∀ y : (Fin N' → E) →ₗ[E] (Fin N → E), (∀ v ∈ Λ', y v ∈ Λ) → ∀ x, Ψ (x + (qOf P : E) • y) = Ψ x
def unfoldingOperatorAtPlace {K : Type} [Field K] (P : HeightOneSpectrum (𝓞 E)) (psi : E → K) (A B : ℕ) {n' n c : ℕ}
    (Ψ : SF E K (n' + (c + 1)) (n + c)) : SF E K n' n :=
  Loc.E1 psi (LocE.valsQ E (qOf P) A B) (((qOf P : K) ^ B)⁻¹) Ψ
def Concl (P : HeightOneSpectrum (𝓞 E)) {n' n c : ℕ} (e' : ℕ → ℤ) (z : Fin n' → E) (Λ : Submodule (𝓞 E) (Fin (n + c) → E))
    (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) : Prop :=
  (∃ e : ℕ → ℤ, ∀ i, 1 ≤ i → i ≤ c → CoordinateImageOfLattice P Λ i (e i) ∧ e' (i + 1) - 1 ≤ e i ∧ e i ≤ e' i) ∧
    ((qOf P : E) ^ e' 1) • (aux E n c 1 + inX E n c (xj z)) ∈ Λ
def UnfoldedBounds : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (K : Type) [Field K] [CharZero K] (P : HeightOneSpectrum (𝓞 E)),
    ((qOf P : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 →
  ∀ (n' n c : ℕ), 1 ≤ c →
  ∀ (L' : Submodule (𝓞 E) (Fin n' → E)) (e' : ℕ → ℤ) (z : Fin n' → E) (Λ' : Submodule (𝓞 E) (Fin (n' + (c + 1)) → E))
    (Λ : Submodule (𝓞 E) (Fin (n + c) → E)),
    IsLatAt P L' → IsNormalForm P L' e' z Λ' → IsLatAt P Λ →
  ∃ A₀ B₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → B₀ ≤ B →
  ∀ (psi : E → K) (D : ℕ) (Ψ : SF E K (n' + (c + 1)) (n + c)) (xj : (Fin n' → E) →ₗ[E] (Fin n → E)),
    CondO P psi D → SuppIn Λ' Λ Ψ → InvUnder P Λ' Λ Ψ →
    (∀ t : FC n' (c + 1) n c → E, Ψ (xx1 xj t) ≠ 0 → IntAt P ((qOf P : E) ^ D * chArg (xx1 xj t))) →
    unfoldingOperatorAtPlace P psi A B Ψ xj ≠ 0 → Concl P e' z Λ xj
example : aux ℚ 2 3 1 = ![0, 0, 1, 0, 0] := by
  funext l; fin_cases l <;> simp [aux, eN]
example : unfoldedCoordinate 2 3 2 (aux ℚ 2 3 2) = 1 := by
  simp [unfoldedCoordinate, aux, atN, eN]
end GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions


