-- Prove2me | Definitions.hex_3a.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CPtsat
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CPtsat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:11.682412+00:00
-- url     : https://prove2.me/theorems/3a8cf2e8-2f05-5024-ba01-93f3d60f25cd
-- title:
--   CPtsat
-- statement:
--   Definitions and structural lemmas for CPtsat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CPtsat.lean

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_f7.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexConjugationHermCompatStatement
import Definitions.hex_aa.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CMadens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace PositivityTheory.UnitarySelfGeneration
section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  {Ψ Ψ' : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
end
end PositivityTheory.UnitarySelfGeneration


