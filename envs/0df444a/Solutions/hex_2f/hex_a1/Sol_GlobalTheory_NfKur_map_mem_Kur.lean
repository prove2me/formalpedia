-- Prove2me | solution 1 for GlobalTheory.NfKur.map_mem_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:31:54.850534+00:00
-- url     : https://prove2.me/submissions/9806183e-ad08-40d0-b45b-41269b7635b1

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_50.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterionStatement
import Definitions.hex_9f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedEmbeddingValues
import Theorems.hex_97.hex_31.Thm_GlobalTheory_NfKur_l_mem_primeAt
import Theorems.hex_72.hex_92.Thm_GlobalTheory_NfKur_norm_le_of_lt_one
import Theorems.hex_7d.hex_19.Thm_GlobalTheory_NfKur_exists_norm_pow_sub
import Theorems.hex_49.hex_a3.Thm_GlobalTheory_T_unramified_subfield_criterion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM NumberField
noncomputable section
open GlobalTheory GlobalTheory.NfKur
variable {M : Type} [Field M] [NumberField M] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.NfKur
theorem _root_.solution : ∀ (M : Type) [Field M] [NumberField M] (l : ℕ) [Fact l.Prime],
    (∀ P : Ideal (𝓞 M), P.IsPrime → (l : 𝓞 M) ∈ P → (l : 𝓞 M) ∉ P ^ 2) →
      ∀ (φ : M →+* ℂ_[l]) (x : M), φ x ∈ MaximalUnramifiedExtension l := by
  intro M _ _ l _ hM φ x
  obtain ⟨N, hN, h⟩ := exists_norm_pow_sub φ
  have hP := hM (primeAt φ) inferInstance (l_mem_primeAt φ)
  refine GlobalTheory.T.unramified_subfield_criterion l φ.fieldRange N hN ?_ ?_ (φ.mem_fieldRange_self x)
  · rintro _ ⟨y, rfl⟩ hy
    exact norm_le_of_lt_one φ hP y hy
  · rintro _ ⟨y, rfl⟩ hy
    exact h y hy
end GlobalTheory.NfKur
