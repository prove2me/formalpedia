-- Prove2me | Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T08:04:35.599163+00:00
-- url     : https://prove2.me/theorems/23d9c9c3-16da-55b8-9d35-95d1e2bea66f
-- title:
--   Cyclotomic Image
-- statement:
--   Definitions and structural lemmas for Cyclotomic Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Theorems.hex_d7.hex_e6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one
import Theorems.hex_11.hex_2d.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
abbrev layer (m : ℕ+) : FiniteSubfield :=
  ⟨rootsOfUnityField m, inferInstance⟩
def AgreesOn (m : ℕ+) (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) (τ : maxCyclotomic ≃ₐ[ℚ] maxCyclotomic) : Prop :=
  ∀ z (hz : z ∈ rootsOfUnityField m), g z = (τ ⟨z, rootsOfUnityField_le_maxCyclotomic m hz⟩ : ℚ̄)
variable (K : FiniteSubfield)
def cycSymbol : IdeleClassGroup K.1 →* (maxCyclotomic ≃ₐ[ℚ] maxCyclotomic) :=
  reciprocityMap.comp (ideleClassNorm ℚ K.1)
theorem range_diagonal_le_ker_layer (m : ℕ+) :
    (diagonal ℚ).range ≤ (ideleSymbol ℚ (rootsOfUnityField m)).ker := by
  rintro _ ⟨a, rfl⟩
  exact RationalSymbol.ideleSymbol_diagonal_eq_one _ {(m : ℕ)} a
def layerSymbol (m : ℕ+) :
    IdeleClassGroup K.1 →* (rootsOfUnityField m ≃ₐ[ℚ] rootsOfUnityField m) :=
  (ideleClassSymbol (K := ℚ) (rootsOfUnityField m) (range_diagonal_le_ker_layer m)).comp
    (ideleClassNorm ℚ K.1)
section Positive
variable {F : Type*} [Field F] [NumberField F]
end Positive
def cycDegree : (maxCyclotomic ≃ₐ[ℚ] maxCyclotomic) →* Multiplicative ℤ̂ :=
  unitsDegree.comp cycCharacter.toMonoidHom
end CyclotomicSymbol
end
end GroundTheory.Global


