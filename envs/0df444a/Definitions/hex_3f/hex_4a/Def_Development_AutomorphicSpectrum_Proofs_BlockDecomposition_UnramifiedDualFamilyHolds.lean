-- Prove2me | Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:06:53.424151+00:00
-- url     : https://prove2.me/theorems/3f4a085b-45b6-4432-8104-fac643409b72
-- title:
--   Unramified Dual Family Holds
-- statement:
--   Definitions and structural lemmas for Unramified Dual Family Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace GlobalTheory.CompanionTheory.UnramDual
section Core
variable {A : Type*} [CommRing A] [IsLocalRing A] {ι : Type*} [Fintype ι]
end Core
noncomputable section Local
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E]
abbrev RO (E : Type) [Field E] [ValuativeRel E] : ValuationSubring E :=
  (valuation E).valuationSubring
def autRO (τ : E ≃ₐ[k] E) (h : ∀ x, valuation E x ≤ 1 → valuation E (τ x) ≤ 1)
    (h' : ∀ x, valuation E x ≤ 1 → valuation E (τ.symm x) ≤ 1) : RO E ≃+* RO E where
  toFun x := ⟨τ x, h _ x.2⟩
  invFun x := ⟨τ.symm x, h' _ x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp
end Local
noncomputable section Main
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
end Main
end GlobalTheory.CompanionTheory.UnramDual


