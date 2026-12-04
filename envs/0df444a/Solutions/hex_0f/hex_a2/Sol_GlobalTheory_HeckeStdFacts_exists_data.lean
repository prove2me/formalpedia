-- Prove2me | solution 1 for GlobalTheory.HeckeStdFacts.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:29:42.494543+00:00
-- url     : https://prove2.me/submissions/76384bde-67ac-4ecc-ab8b-eaffe68f6709

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldAdeleSplitPlaceSupportIntegral
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Theorems.hex_a9.hex_cb.Thm_GlobalTheory_HeckeStdFacts_exists_tSet_eq
import Theorems.hex_76.hex_58.Thm_GlobalTheory_HeckeStdFacts_exists_repsU
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeStdFacts
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.HeckeStdFacts
theorem _root_.solution (s : SplitPlace L) (ϖ : s.v.adicCompletion L⁺) (k : ℕ) (hϖ : IsUnif L s.v ϖ) :
    ∃ (α : GAf L n) (R : Finset (GAf L n)), TrivOutside {s.v} α ∧
      (∀ x, x ∈ tSet L n s ϖ k ↔
        ∃ k₁ ∈ Umax L n, ∃ k₂ ∈ Umax L n, TrivOutside {s.v} k₁ ∧ TrivOutside {s.v} k₂ ∧ x = k₁ * α * k₂) ∧
      (∀ γ ∈ R, γ ∈ tSet L n s ϖ k) ∧ ∀ x ∈ tSet L n s ϖ k, ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ Umax L n := by
  obtain ⟨α, hα, hset⟩ := exists_tSet_eq (n := n) s ϖ k hϖ
  obtain ⟨R, h1, h2⟩ := exists_repsU (n := n) s.v α
  refine ⟨α, R, hα, fun x => (hset x).trans ⟨?_, ?_⟩, fun γ hγ => (hset γ).2 (h1 γ hγ), fun x hx => h2 x ((hset x).1 hx)⟩
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, e⟩
  · rintro ⟨a, ha, b, hb, ha', hb', e⟩
    exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, e⟩
end GlobalTheory.HeckeStdFacts
