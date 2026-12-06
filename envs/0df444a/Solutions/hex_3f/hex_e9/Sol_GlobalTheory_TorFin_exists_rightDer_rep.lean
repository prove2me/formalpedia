-- Prove2me | solution 1 for GlobalTheory.TorFin.exists_rightDer_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:54:47.788953+00:00
-- url     : https://prove2.me/submissions/2d5c862f-9ea6-4137-a0c3-42c94872d783

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_0b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieCommutatorEqBracket
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_d7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLocalLieRepresentation
import Theorems.hex_d8.hex_bf.Thm_GlobalTheory_TorFin_RightRep_hasDerivAt_derL
import Theorems.hex_d1.hex_df.Thm_GlobalTheory_ColPeriodCompare_exists_extension
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_11.hex_d0.Thm_GlobalTheory_SmoothForms_Bracket_der_bracket
import Theorems.hex_97.hex_6a.Thm_GlobalTheory_SmoothForms_der_smooth_and_linear
import Theorems.hex_12.hex_f7.Thm_GlobalTheory_SmoothForms_hasLog_of_isLieData
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_UnitaryLieComplexification_exists_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.TorFin GlobalTheory.SmoothForms
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.TorFin
open RightRep
namespace GlobalTheory.TorFin
theorem _root_.solution : ∀ (n : ℕ) (G : Type) [Group G] (J : Matrix (Fin n) (Fin n) ℂ)
    (s : Matrix (Fin n) (Fin n) ℂ → G), Jᴴ = J → IsUnit J.det → IsMulOn J s →
    ∃ ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (smLoc J s), IsLieRep ρ ∧ IsRightDer J s ρ := by
  intro n G _ J s hJ hu hs
  have H := isLieData hJ hu hs
  have hl := hasLog_of_isLieData _ _ _ _ _ _ H
  let ρ₀ : GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.lieU J → Module.End ℂ (smLoc J s) := fun X => derL hJ hu hs ⟨X.1, X.2⟩
  have hsm : ∀ φ : smLoc J s, Sm (expMap (skewSub J).subtype s) φ.1 := fun φ => (mem_smLoc_iff hJ hu hs _).1 φ.2
  obtain ⟨R, -, hR, hc⟩ := GlobalTheory.UnitaryLieComplexification.exists_extension hJ hu ρ₀
    (fun X Y => LinearMap.ext fun φ => Subtype.ext
      ((der_smooth_and_linear _ _ _ _ _ _ H hl φ.1 (hsm φ)).2.1 ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩))
    (fun c X => LinearMap.ext fun φ => Subtype.ext
      ((der_smooth_and_linear _ _ _ _ _ _ H hl φ.1 (hsm φ)).2.2 c ⟨X.1, X.2⟩))
    (fun X Y Z hZ => LinearMap.ext fun φ => Subtype.ext
      (Bracket.der_bracket _ _ _ _ _ _ H hl φ.1 (hsm φ) ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩ ⟨Z.1, Z.2⟩ hZ).symm)
  refine ⟨R, hc, fun Z hZ φ g t => ?_⟩
  have hRZ : R Z = derL hJ hu hs ⟨Z, hZ⟩ := hR ⟨Z, hZ⟩
  rw [hRZ]
  exact hasDerivAt_derL hJ hu hs ⟨Z, hZ⟩ φ g t
end GlobalTheory.TorFin
