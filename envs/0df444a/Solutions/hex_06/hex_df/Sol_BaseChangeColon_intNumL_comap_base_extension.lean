-- Prove2me | solution 1 for BaseChangeColon.intNumL_comap_base_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:33.008162+00:00
-- url     : https://prove2.me/submissions/8216d776-1e94-4a35-9c82-d3d6b50815f5

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
import Theorems.hex_f6.hex_37.Thm_BaseChangeColon_PlField_foldr_eventually
import Theorems.hex_97.hex_f4.Thm_BaseChangeColon_PlField_eventualValue_mul
import Theorems.hex_1e.hex_e0.Thm_BaseChangeColon_PlField_exists_uniform
import Theorems.hex_bc.hex_68.Thm_BaseChangeColon_PlField_lift_form
import Theorems.hex_fd.hex_be.Thm_BaseChangeColon_PlField_finrank_piece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
namespace BaseChangeColon
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (F F' : Type) [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F'] (V' : Ideal (MRing ι F')), IsMultiHomogIdeal V' → (∀ (c : ∀ k, ι k) (a : F'), ∃ (n : ℕ) (G : MRing ι F), IsMultiHomog G (fun _ => n) ∧ C a * (∏ k, X ⟨k, c k⟩) ^ n - MvPolynomial.map (algebraMap F F') G ∈ V') → ∀ l : List (K → ℤ), intNumL F (V'.comap (MvPolynomial.map (algebraMap F F'))) l = (Module.finrank F F' : ℤ) * intNumL F' V' l := by
  intro K _ _ ι _ F F' _ _ _ _ V' _ h l
  obtain ⟨n, hn⟩ := BaseChangeColon.PlField.exists_uniform (F := F) (V' := V') h
  have hc : (Module.finrank F F' : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := F')).ne'
  refine BaseChangeColon.PlField.eventualValue_mul hc (BaseChangeColon.PlField.foldr_eventually _ _ ?_)
  filter_upwards [Filter.eventually_ge_atTop fun k => ((n * Fintype.card (ι k) + 1 : ℕ) : ℤ)] with m hm
  have h0 : ∀ k, 0 ≤ m k := fun k => le_trans (Int.natCast_nonneg _) (hm k)
  have h1 : ∀ k, n * Fintype.card (ι k) < (m k).toNat := fun k => by
    have h2 : ((n * Fintype.card (ι k) + 1 : ℕ) : ℤ) ≤ m k := hm k
    generalize n * Fintype.card (ι k) = t at h2 ⊢
    omega
  rw [hilbFn, hilbFn, if_pos h0, if_pos h0,
    BaseChangeColon.PlField.finrank_piece fun q hq => BaseChangeColon.PlField.lift_form hn h1 hq]
  push_cast
  rfl
end BaseChangeColon
