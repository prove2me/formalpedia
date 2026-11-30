-- Prove2me | Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:16:59.738077+00:00
-- url     : https://prove2.me/theorems/831ef6ff-15c4-4530-b966-6be64dbede81
-- title:
--   Block Anti
-- statement:
--   Definitions and structural lemmas for Block Anti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/BlockAnti.lean

import Mathlib
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp
def Zr (k r : ℕ) (g : Mat k r) : Matrix (Fin r) (Fin r) ℂ := fun a b => g (esI k r a) (eI k r b)
def BlockAnti {r : ℕ} (β : Fin r → ℕ) (Z : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  Monotone β ∧ Z.det ≠ 0 ∧ (∀ a b, Z a b ≠ 0 → β a = β b) ∧
    ∀ a b a' b', Z a b ≠ 0 → Z a' b' ≠ 0 → β a = β a' → ‖Z a b‖ = ‖Z a' b'‖ ∧ (a = a' → b = b') ∧ (a < a' → b' < b)
def IsNormal (k r : ℕ) (β : Fin r → ℕ) (g : Mat k r) : Prop :=
  g ∈ GG k r ∧ (∀ a : Fin r, g⁻¹ *ᵥ bvec (eI k r a) ∈ Xst k r ∧ g *ᵥ bvec (eI k r a) ∈ Xst k r) ∧ BlockAnti β (Zr k r g)
def lebR (k r : ℕ) (β : Fin r → ℕ) : Measure (Mt k r) :=
  (volume : Measure (UTin β → ℂ)).map fun x => Matrix.of.symm (uEmb k r (upperIn β x))
def NormR (k r : ℕ) (γ : Mat k r) (s : ℝ) (μR : Measure (Mt k r)) : Prop :=
  ∃ n₁ ∈ Nset k r, ∃ n₂ ∈ Nset k r, ∃ (g₀ : Mat k r) (β : Fin r → ℕ), IsNormal k r β g₀ ∧ γ = n₁ * g₀ * n₂ ∧
    μR = (ENNReal.ofReal s • lebR k r β).map (conjM n₂⁻¹)
def muProd {k r : ℕ} (μW μN : Measure (Mt k r)) : Measure (Mt k r) :=
  (μW.prod μN).map fun p : Mt k r × Mt k r => lmulM (Matrix.of p.1) p.2
def OneSide {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    (z : Fin (2 * r + k + 1) → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (ψ : Mat k r → ℂ) (μG μW μN νS : Measure (Mt k r))
    (Φ : Mat k r → Wp) (c : ℝ) : Prop :=
  inWb k r z ∧ 0 < Tz k r z ∧ Nontrivial Wp ∧ IsURepOn (UWset k r z) π ∧ IsIrredOn (UWset k r z) π ∧
    IsHaarOn (GG k r) μG ∧ IsHaarOn (UWset k r z) μW ∧ μW Set.univ = 1 ∧ IsHaarOn (Nset k r) μN ∧
    IsQuotMeas μG (muProd μW μN) νS ∧ (∀ n ∈ Nset k r, ‖ψ n‖ = 1) ∧ IsSPsiEquiv z ψ π Φ ∧ ContinuousOn Φ (GG k r) ∧
    0 < c ∧ l2SG νS Φ = ENNReal.ofReal (c * Module.finrank ℂ Wp)
def MomBd {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] (z : Fin (2 * r + k + 1) → ℂ) (νS : Measure (Mt k r))
    (Φ : Mat k r → Wp) (q : ℕ) (H₁ : ℝ) : Prop :=
  ∀ a : Fin (r + 1), ∫⁻ x, ENNReal.ofReal (lA k r z (Matrix.of x) a ^ (2 * q)) * (‖Φ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂νS ≤
    ENNReal.ofReal (H₁ ^ (2 * q)) * l2SG νS Φ
def absBd (k r : ℕ) (H₁ De D : ℝ) : ℝ :=
  (4 * r : ℝ) ^ (44 * r ^ 3) * H₁ ^ (24 * r ^ 3) * De ^ (14 * r ^ 2) *
    (8 * Real.pi * Real.exp 1 / k) ^ (r * (k - 2 - r)) * (D ^ (k - 2 - r))⁻¹
example : BlockAnti (r := 1) (fun _ => 0) !![2] := by
  refine ⟨monotone_const, by simp, fun _ _ _ => rfl, fun a b a' b' _ _ _ => ?_⟩
  fin_cases a; fin_cases b; fin_cases a'; fin_cases b'; simp
end GlobalTheory.Amp


