-- Prove2me | solution 1 for GlobalTheory.TameQuot.exists_isUnit_kummer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:17.924826+00:00
-- url     : https://prove2.me/submissions/91936257-b3bb-4826-b85b-44043cf66889

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_93.hex_42.Thm_GlobalTheory_InertiaMovesRoot_exists_mem_Ine_apply_ne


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
namespace GlobalTheory.TameQuot
theorem _root_.solution (hA : IsPlaceOver A v) {ζ x : Ω} (hζ : IsPrimitiveRoot ζ (l ^ n))
    (hx : IsUnifRoot v (l ^ n) x) {κ : Dec (F := F) A → ZMod (l ^ n)}
    (hκ : ∀ g : Dec (F := F) A, g.1 x = ζ ^ (κ g).val * x) :
    ∃ σ : Dec (F := F) A, σ.1 ∈ Ine (F := F) A ∧ IsUnit (κ σ) := by
  have hlp : l.Prime := Fact.out
  rcases n with _ | n
  · have : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, one_mem _, isUnit_of_subsingleton _⟩
  have : NeZero (l ^ (n + 1)) := ⟨pow_ne_zero _ hlp.ne_zero⟩
  obtain ⟨ϖ, h1, h2, h⟩ := hx
  obtain ⟨σ, hσ, hne⟩ := GlobalTheory.InertiaMovesRoot.exists_mem_Ine_apply_ne F Ω A v hA l hlp ϖ h1 h2
    (x ^ l ^ n) (by rw [← pow_mul, ← pow_succ, h])
  refine ⟨⟨σ, hσ.1⟩, hσ, ?_⟩
  rw [← ZMod.natCast_zmod_val (κ _), ZMod.isUnit_natCast_iff_not_dvd_pow hlp n.succ_pos]
  rintro ⟨j, hj⟩
  apply hne
  rw [map_pow, hκ ⟨σ, hσ.1⟩, hj, mul_pow, ← pow_mul, mul_right_comm, ← pow_succ', pow_mul,
    hζ.pow_eq_one, one_pow, one_mul]
end GlobalTheory.TameQuot
