-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.exists_dualFamily_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:07:12.148985+00:00
-- url     : https://prove2.me/submissions/be42df45-6465-4b88-9920-ad6765d5b3e3

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_e0.hex_06.Thm_GlobalTheory_AdelicU_SelfDual_exists_dualFamily_of_isLattice
import Theorems.hex_ea.hex_b4.Thm_GlobalTheory_AdelicU_SelfDual_exists_den
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution :
    ∃ (k : ℕ) (s : Fin k → 𝓞 E) (φ : Fin k → E →ₗ[F] F),
      (∀ (x : 𝓞 E) j, φ j x ∈ (algebraMap (𝓞 F) F).range) ∧ ∀ x, ∑ j, φ j x • (s j : E) = x := by
  let M : Submodule (𝓞 F) E := LinearMap.range (IsScalarTower.toAlgHom (𝓞 F) (𝓞 E) E).toLinearMap
  have hM : Submodule.IsLattice F M := by
    refine ⟨Submodule.fg_range _, eq_top_iff.2 fun y _ => ?_⟩
    obtain ⟨N, x, -, rfl⟩ := exists_den (F := F) y
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨k, s, φ, hs, hφ, hsum⟩ := exists_dualFamily_of_isLattice M hM
  choose t ht using hs
  exact ⟨k, t, φ, fun x j => hφ x ⟨x, rfl⟩ j, fun x =>
    (Finset.sum_congr rfl fun j _ => by rw [← ht j]; rfl).trans (hsum x)⟩
end GlobalTheory.AdelicU.SelfDual
