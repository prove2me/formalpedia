-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.sl_eq_of_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:17.540802+00:00
-- url     : https://prove2.me/submissions/998c8c3c-ff87-4621-b3ca-a72391a9a47c

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution (X : Tower Ω ε) {M : ℕ} {f : X.K} (hf : Lev X M f) {γ δ : SL(2, ℤ)}
    (h : SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ = SpecialLinearGroup.map (Int.castRingHom (ZMod M)) δ) :
    X.sl (ofSL γ) f = X.sl (ofSL δ) f := by
  have h1 : γ * δ⁻¹ ∈ CongruenceSubgroup.Gamma M :=
    CongruenceSubgroup.Gamma_mem'.2 (by rw [map_mul, map_inv, h, mul_inv_cancel])
  have h2 : γ = γ * δ⁻¹ * δ := by group
  conv_lhs => rw [h2, map_mul, X.sl_mul, hf _ h1]
end GlobalTheory.KZ.ES.RootGal
