-- Prove2me | Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:31:33.475014+00:00
-- url     : https://prove2.me/theorems/14d3dd19-e272-564e-9bb9-560e419d9996
-- title:
--   Unipotent Character Argument Mul Stabilizer
-- statement:
--   Definitions and structural lemmas for Unipotent Character Argument Mul Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnipotentCharacterArgumentMulStabilizer.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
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
namespace GlobalTheory.QNormal
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K]
def IntV (P : HeightOneSpectrum (𝓞 E)) {N : ℕ} (v : Fin N → E) : Prop := ∀ l, IntAt P (v l)
def IntHom (P : HeightOneSpectrum (𝓞 E)) {a b : ℕ} (y : (Fin a → E) →ₗ[E] (Fin b → E)) : Prop :=
  ∀ v, IntV P v → IntV P (y v)
def HomBdd (P : HeightOneSpectrum (𝓞 E)) (N : ℕ) {a b : ℕ} (Psi : Loc.SF E K a b) : Prop :=
  (∀ x, Psi x ≠ 0 → IntHom P (((qOf P : E) ^ N) • x)) ∧
    ∀ x y, IntHom P y → Psi (x + ((qOf P : E) ^ N) • y) = Psi x
def FunBdd (P : HeightOneSpectrum (𝓞 E)) (N : ℕ) {ι : Type} (f : (ι → E) → K) : Prop :=
  (∀ t, f t ≠ 0 → ∀ i, IntAt P ((qOf P : E) ^ N * t i)) ∧
    ∀ t u : ι → E, (∀ i, IntAt P (u i)) → f (t + ((qOf P : E) ^ N) • u) = f t
def CharTo (P : HeightOneSpectrum (𝓞 E)) (D : ℕ) (psi : E → K) : Prop :=
  (∀ x y : E, IntAt P ((qOf P : E) ^ D * x) → IntAt P ((qOf P : E) ^ D * y) → psi (x + y) = psi x * psi y) ∧
    ∀ x : E, IntAt P x → psi x = 1
def boxSum (P : HeightOneSpectrum (𝓞 E)) (A B : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → E) → K) : K :=
  (((qOf P : K) ^ B)⁻¹) ^ Fintype.card ι * ∑ t ∈ Fintype.piFinset fun _ : ι => LocE.valsQ E (qOf P) A B, f t
def integrand (psi : E → K) {n' c' n c : ℕ} (Psi : Loc.SF E K (n' + c') (n + c)) (xj : (Fin n' → E) →ₗ[E] (Fin n → E))
    (t : Loc.FC n' c' n c → E) : K :=
  Psi (Loc.xx1 xj t) * psi (-Loc.chArg (Loc.xx1 xj t))
def UnfNe (P : HeightOneSpectrum (𝓞 E)) (psi : E → K) {n' c' n c : ℕ} (Psi : Loc.SF E K (n' + c') (n + c)) : Prop :=
  ∃ A₀ B₀ : ℕ, ∀ A B, A₀ ≤ A → B₀ ≤ B → IndefiniteRowSideFullHecke.SourceLatticeInvariance.unfoldAB P psi A B Psi ≠ 0
theorem IntV.add {P : HeightOneSpectrum (𝓞 E)} {N : ℕ} {v w : Fin N → E} (hv : IntV P v) (hw : IntV P w) : IntV P (v + w) :=
  fun l => (hv l).add (hw l)
theorem IntV.neg {P : HeightOneSpectrum (𝓞 E)} {N : ℕ} {v : Fin N → E} (hv : IntV P v) : IntV P (-v) :=
  fun l => IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_neg (hv l)
open Classical in

example (P : HeightOneSpectrum (𝓞 E)) (a b : ℕ) :
    HomBdd P 0 (fun x : (Fin a → E) →ₗ[E] (Fin b → E) => if IntHom P x then (1 : K) else 0) := by
  refine ⟨fun x hx => ?_, fun x y hy => ?_⟩
  · by_contra h
    rw [pow_zero, one_smul] at h
    simp [h] at hx
  · have : IntHom P (x + y) ↔ IntHom P x := by
      refine ⟨fun h v hv => ?_, fun h v hv => (h v hv).add (hy v hv)⟩
      have := (h v hv).add (hy v hv).neg
      simpa using this
    simp [this]
section Flags
variable {F : Type} [Field F] {n c : ℕ}
end Flags
end GlobalTheory.QNormal


