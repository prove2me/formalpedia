-- Prove2me | solution 1 for GlobalTheory.T.unit_section_avoid_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:07.97242+00:00
-- url     : https://prove2.me/submissions/60f95b28-3605-4f85-9b2a-ada5fd6979cb

import Mathlib
import Definitions.hex_e0.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionAvoidPrime
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_36.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionAvoidPrimeStatement
import Theorems.hex_54.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_rep_avoiding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P W : Ideal (MRing ι)) (f g : MRing ι) (df dg : K → ℕ), IsMultiProjPrime P → IsMultiProjPrime W → P ≤ W → IsMultiHomog f df → IsMultiHomog g dg → g ∉ P → IsUnitSec P f g → ∃ (f' g' : MRing ι) (df' dg' : K → ℕ), IsMultiHomog f' df' ∧ IsMultiHomog g' dg' ∧ (∀ k, (df' k : ℤ) - dg' k = (df k : ℤ) - dg k) ∧ f' ∉ W ∧ g' ∉ W ∧ f' * g - g' * f ∈ P ∧ IsUnitSec P f' g' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.exists_rep_avoiding | exact GlobalTheory.CompanionTheory.Ar.Flat.exists_rep_avoiding | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.exists_rep_avoiding <;> assumption)
end _root_.GlobalTheory.T
