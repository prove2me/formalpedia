-- Prove2me | Definitions.hex_7b.hex_7a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsRepresentativeAvoidingIdeal
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsRepresentativeAvoidingIdeal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:07:35.540802+00:00
-- url     : https://prove2.me/theorems/7b7af86b-cfc7-48fc-8d47-5b94ad66cb22
-- title:
--   Exists Representative Avoiding Ideal
-- statement:
--   Definitions and structural lemmas for Exists Representative Avoiding Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsRepresentativeAvoidingIdeal.lean

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
namespace PositivityTheory.Xgn.RepresentativeAvoidance
section General
variable {σ M R : Type*} [CommRing R] [AddCommGroup M] (w : σ → M)
end General
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
def wt (ι : K → Type) : (Σ k, ι k) → (K → ℤ) := fun p => Pi.single p.1 1
end PositivityTheory.Xgn.RepresentativeAvoidance


