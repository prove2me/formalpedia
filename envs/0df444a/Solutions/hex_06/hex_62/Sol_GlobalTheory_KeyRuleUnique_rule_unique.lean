-- Prove2me | solution 1 for GlobalTheory.KeyRuleUnique.rule_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:11:26.728291+00:00
-- url     : https://prove2.me/submissions/2c678c9f-c4cd-4a42-bedf-56c88eb646f1

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubringsStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NonemptyRingHomComplex
import Theorems.hex_7c.hex_b8.Thm_GlobalTheory_KeyRuleUnique_nonempty_ringHom_complex
import Theorems.hex_ea.hex_f8.Thm_GlobalTheory_KeyRuleUnique_value_of_normalAt
import Theorems.hex_02.hex_63.Thm_GlobalTheory_KeyNormalExists_exists_normalAt
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d4.hex_bc.Thm_GlobalTheory_T_keyData_descend_countable_subrings
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl GlobalTheory.KeyPow
open GlobalTheory GlobalTheory.KeyRuleUnique
namespace GlobalTheory.KeyRuleUnique
theorem _root_.solution : ∀ (N : ℕ → ℕ) (κ κ' : Rule), Homog N κ → Funct κ → ThetaOne κ → Homog N κ' → Funct κ' → ThetaOne κ' → ∀ (K : Type) [Field K] [CharZero K] (x : KeyIn K), κ K x = κ' K x := by
  intro N κ κ' hH hF hT hH' hF' hT' K _ _ x
  obtain ⟨K₀, x₀, hK₀, hx₀⟩ := (GlobalTheory.T.keyData_descend_countable_subrings GlobalTheory.firstFiveLaws.1).2 K x
  obtain ⟨σ⟩ := nonempty_ringHom_complex K₀
  obtain ⟨y, hy⟩ := exists_keyPB_ring x₀ σ
  obtain ⟨⟨τ, M, a, b, c, hab, hc, hM, hN⟩, -⟩ := KeyNormalExists.exists_normalAt GlobalTheory.thetaUnifAV_all y
  have e : (κ ℂ y : ℂ) = κ' ℂ y := by
    rw [value_of_normalAt hH hT y hab hc hM hN, value_of_normalAt hH' hT' y hab hc hM hN]
  rw [hF K₀ ℂ σ x₀ y hy, hF' K₀ ℂ σ x₀ y hy] at e
  apply Units.ext
  rw [hF K₀ K _ x₀ x hx₀, hF' K₀ K _ x₀ x hx₀, σ.injective e]
end GlobalTheory.KeyRuleUnique
