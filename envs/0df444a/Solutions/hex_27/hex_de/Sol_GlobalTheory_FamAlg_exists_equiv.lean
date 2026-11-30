-- Prove2me | solution 1 for GlobalTheory.FamAlg.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:46:45.227184+00:00
-- url     : https://prove2.me/submissions/750c5880-fc41-471e-bbe9-47747666400b

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FamAlg_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution (σ R K : Type) [CommRing R] [CommRing K] [Algebra R K] (e : ℕ) :
    ∃ θ : K ⊗[R] homogeneousSubmodule σ R e ≃ₗ[K] homogeneousSubmodule σ K e,
      ∀ F, (θ (1 ⊗ₜ F)).1 = map (algebraMap R K) F.1 := by
  obtain ⟨b, hb⟩ := exists_basis σ R e
  obtain ⟨c, hc⟩ := exists_basis σ K e
  refine ⟨(b.baseChange K).repr ≪≫ₗ c.repr.symm, fun F => ?_⟩
  have : (b.baseChange K).repr (1 ⊗ₜ F) = c.repr ⟨map (algebraMap R K) F.1, IsHomogeneous.map F.2 _⟩ := by
    ext i
    rw [Basis.baseChange_repr_tmul, hb, hc, coeff_map, Algebra.smul_def, mul_one]
  rw [LinearEquiv.trans_apply, this, LinearEquiv.symm_apply_apply]
end GlobalTheory.FamAlg
