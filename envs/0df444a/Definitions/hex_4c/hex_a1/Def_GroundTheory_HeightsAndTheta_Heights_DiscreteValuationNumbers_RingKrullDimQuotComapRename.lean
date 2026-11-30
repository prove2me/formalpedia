-- Prove2me | Definitions.hex_4c.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_RingKrullDimQuotComapRename
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_RingKrullDimQuotComapRename
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:11.896124+00:00
-- url     : https://prove2.me/theorems/4ca13d71-10c7-5d32-803f-3a3e7638b496
-- title:
--   Ring Krull Dim Quot Comap Rename
-- statement:
--   Definitions and structural lemmas for Ring Krull Dim Quot Comap Rename, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/RingKrullDimQuotComapRename.lean

import Mathlib
import Definitions.hex_95.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisor
import Definitions.hex_e4.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagBundle
import Definitions.hex_fd.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsHsymmShift
import Definitions.hex_8b.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsGenericPoint
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
namespace ProjectiveBundleNumbers
def extMap {K : Type*} {ι : K → Type} {τ τ' : Type} (g : τ' → τ) :
    (Σ o, IndefiniteRowSideFullHecke.NumbersDVR.extIdx ι τ' o) → Σ o, IndefiniteRowSideFullHecke.NumbersDVR.extIdx ι τ o
  | ⟨none, t⟩ => ⟨none, g t⟩
  | ⟨some k, i⟩ => ⟨some k, i⟩
def extEquiv {K : Type*} {ι : K → Type} {τ τ' : Type} (g : τ' ≃ τ) :
    (Σ o, IndefiniteRowSideFullHecke.NumbersDVR.extIdx ι τ' o) ≃ Σ o, IndefiniteRowSideFullHecke.NumbersDVR.extIdx ι τ o where
  toFun := extMap g
  invFun := extMap g.symm
  left_inv := by
    rintro ⟨(_ | k), i⟩
    · exact congrArg (fun t : τ' => (⟨none, t⟩ : Σ o, IndefiniteRowSideFullHecke.NumbersDVR.extIdx ι τ' o))
        (g.symm_apply_apply i)
    · rfl
  right_inv := by
    rintro ⟨(_ | k), i⟩
    · exact congrArg (fun t : τ => (⟨none, t⟩ : Σ o, IndefiniteRowSideFullHecke.NumbersDVR.extIdx ι τ o))
        (g.apply_symm_apply i)
    · rfl
def bundleEquiv {K : Type*} (ι : K → Type) (M : ℕ) :
    (Σ o, bundleIdx ι M o) ≃ Σ o, IndefiniteRowSideFullHecke.NumbersDVR.extIdx ι (Fin M) o where
  toFun := FlagTypings.bundleToExt ι M
  invFun := FlagTypings.extToBundle ι M
  left_inv := by rintro ⟨(_ | k), i⟩ <;> rfl
  right_inv := by rintro ⟨(_ | k), i⟩ <;> rfl
section ProjBundle
variable {K : Type*} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]
variable {E : Type*} [AddCommGroup E] [Module Ω E] {N : ℕ}
end ProjBundle
section Rename
variable {F : Type} [Field F] {S : Type} [Fintype S] [DecidableEq S] {κ ι' : S → Type}
  [∀ s, Fintype (κ s)] [∀ s, Fintype (ι' s)]
end Rename
end ProjectiveBundleNumbers
end
end GroundTheory.Heights₂.Heights.NumbersDVR


