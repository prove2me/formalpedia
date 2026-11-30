-- Prove2me | solution 1 for GlobalTheory.EmbConj.isAlgebraic_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:13:48.366423+00:00
-- url     : https://prove2.me/submissions/e74c49f7-79e5-4da0-8cf8-57a7dab5cf32

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
import Theorems.hex_fe.hex_f6.Thm_GlobalTheory_EmbConj_apply_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EmbConj
theorem _root_.solution {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ]
    (t : Λ →+* 𝓞_ℂ_[p]) (x : Λ) : IsAlgebraic ℚ_[p] ((t x : 𝓞_ℂ_[p]) : ℂ_[p]) := by
  obtain ⟨f, hf, hfx⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) x
  let g : Λ →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype.comp t
  have hstd : g.comp (algebraMap ℤ_[p] Λ) =
      (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]) := by
    ext a
    refine (apply_algebraMap t a).trans ?_
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
      IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  refine ⟨f.map (algebraMap ℤ_[p] ℚ_[p]), (hf.map _).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hstd]
  change Polynomial.eval₂ (g.comp (algebraMap ℤ_[p] Λ)) (g x) f = 0
  rw [← Polynomial.hom_eval₂, hfx, map_zero]
end GlobalTheory.EmbConj
