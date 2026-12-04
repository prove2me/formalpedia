-- Prove2me | solution 1 for GlobalTheory.TameQuot.eq_zero_of_mem_ineKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:14.128638+00:00
-- url     : https://prove2.me/submissions/ece4b5e8-a6ea-43ce-aaaa-59284d966fb9

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_29.hex_e3.Thm_GlobalTheory_TameQuot_exists_coprime_pow_of_mem_proKer
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_96.hex_53.Thm_GlobalTheory_TameQuot_coe_mem_ineKer
import Theorems.hex_a4.hex_15.Thm_GlobalTheory_TameQuot_ineKer_le_Ine
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
omit [IsAlgClosure F Ω]
namespace GlobalTheory.TameQuot
theorem _root_.solution (z : Z1 (trivDec F A l n)) {σ : Dec (F := F) A}
    (hσ : σ.1 ∈ ineKer F A l) : z.1 σ = 0 := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨m, hm, h⟩ := exists_coprime_pow_of_mem_proKer
    ((homOf z).comp (Subgroup.inclusion (Ine_le_Dec A)))
    ((isOpen_discrete {0}).preimage (z.2.1.comp (continuous_subtype_val.subtype_mk _)))
    (coe_mem_ineKer.1 (show ((⟨σ.1, ineKer_le_Ine A l hσ⟩ : Ine (F := F) A) : G F Ω) ∈ _ from hσ))
  have h1 : (m : ZMod (l ^ n)) * z.1 σ = 0 := by
    rw [← nsmul_eq_mul]; exact congrArg Multiplicative.toAdd h
  exact (((ZMod.isUnit_iff_coprime _ _).2 (hm.pow_right n)).mul_right_eq_zero).1 h1
end GlobalTheory.TameQuot
