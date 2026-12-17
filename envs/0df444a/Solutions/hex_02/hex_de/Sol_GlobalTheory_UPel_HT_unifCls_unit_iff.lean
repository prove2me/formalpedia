-- Prove2me | solution 1 for GlobalTheory.UPel.HT.unifCls_unit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:03:23.789911+00:00
-- url     : https://prove2.me/submissions/8d5a6dd7-6d45-42ef-b30f-1321bf306f8a

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_8f.hex_da.Thm_GlobalTheory_UPel_HT_unifCls_nsmul_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
theorem _root_.solution (hker : ∀ z, e z = 1 ↔ z ∈ P.range) (hinj : Function.Injective P) {n : ℕ}
    (hn : 0 < n) (v : L) : e ((n : ℂ)⁻¹ • P v) = 1 ↔ ∃ w, v = n • w := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (hker _).1 h
    refine ⟨u, hinj ?_⟩
    rw [map_nsmul, hu, unifCls_nsmul_inv hn]
  · rintro ⟨w, rfl⟩
    refine (hker _).2 ⟨w, ?_⟩
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ this, one_smul]
end GlobalTheory.UPel.HT
