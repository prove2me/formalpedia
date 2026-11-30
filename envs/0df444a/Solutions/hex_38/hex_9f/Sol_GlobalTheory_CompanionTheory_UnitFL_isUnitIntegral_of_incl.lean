-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.isUnitIntegral_of_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:27:12.695286+00:00
-- url     : https://prove2.me/submissions/f1e2057a-5d51-4834-9bd3-f2139d784488

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_93.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_charpoly_incl__01c963b55fca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution (hO : ∀ a : k, algebraMap k E a ∈ intO E ↔ a ∈ intO k) {n : ℕ}
    (γ : GL (Fin n) k) (h : IsUnitIntegral (incl γ : GL (Fin n) E)) : IsUnitIntegral γ := by
  obtain ⟨h1, h2⟩ := h
  rw [charpoly_incl'] at h1 h2
  simp only [Polynomial.coeff_map] at h1 h2
  refine ⟨fun i => (hO _).1 (h1 i), ?_⟩
  have ha : (γ : Matrix (Fin n) (Fin n) k).charpoly.coeff 0 ∈ intO k := (hO _).1 (h1 0)
  have ha0 : (γ : Matrix (Fin n) (Fin n) k).charpoly.coeff 0 ≠ 0 := by
    intro e
    rw [e, map_zero, map_zero] at h2
    exact zero_ne_one h2
  have hi : ((γ : Matrix (Fin n) (Fin n) k).charpoly.coeff 0)⁻¹ ∈ intO k := (hO _).1 (by
    rw [map_inv₀]
    show ValuativeRel.valuation E _ ≤ 1
    rw [map_inv₀, h2, inv_one])
  have e1 : ValuativeRel.valuation k ((γ : Matrix (Fin n) (Fin n) k).charpoly.coeff 0) ≤ 1 := ha
  have e2 : ValuativeRel.valuation k (((γ : Matrix (Fin n) (Fin n) k).charpoly.coeff 0)⁻¹) ≤ 1 := hi
  rw [map_inv₀] at e2
  have hv0 : ValuativeRel.valuation k ((γ : Matrix (Fin n) (Fin n) k).charpoly.coeff 0) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ha0
  exact le_antisymm e1 ((inv_le_one₀ (zero_lt_iff.2 hv0)).1 e2)
end GlobalTheory.CompanionTheory.UnitFL
