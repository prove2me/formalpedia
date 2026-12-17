-- Prove2me | solution 1 for GlobalTheory.UPel.HT.unifCls_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:04.066881+00:00
-- url     : https://prove2.me/submissions/c09b3060-df5e-4012-8e19-b8050d4f869b

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_02.hex_de.Thm_GlobalTheory_UPel_HT_unifCls_unit_iff
import Theorems.hex_4a.hex_4b.Thm_GlobalTheory_UPel_HT_unifCls_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {g : ℕ} {Q : Type} [CommGroup Q] {L : Type} [AddCommGroup L]
  (e : (Fin g → ℂ) → Q) (P : L →+ (Fin g → ℂ))
namespace GlobalTheory.UPel.HT
theorem _root_.solution (hadd : ∀ z w, e (z + w) = e z * e w) (hker : ∀ z, e z = 1 ↔ z ∈ P.range)
    (hinj : Function.Injective P) {n : ℕ} (hn : 0 < n) (v v' : L) :
    e ((n : ℂ)⁻¹ • P v) = e ((n : ℂ)⁻¹ • P v') ↔ ∃ w, v = v' + n • w := by
  have h : e ((n : ℂ)⁻¹ • P v) = e ((n : ℂ)⁻¹ • P (v - v')) * e ((n : ℂ)⁻¹ • P v') := by
    rw [← unifCls_mul e P hadd, sub_add_cancel]
  rw [h, mul_eq_right, unifCls_unit_iff e P hker hinj hn]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨w, by rw [← hw, add_sub_cancel]⟩
  · rintro ⟨w, hw⟩; exact ⟨w, by rw [hw, add_sub_cancel_left]⟩
end GlobalTheory.UPel.HT
