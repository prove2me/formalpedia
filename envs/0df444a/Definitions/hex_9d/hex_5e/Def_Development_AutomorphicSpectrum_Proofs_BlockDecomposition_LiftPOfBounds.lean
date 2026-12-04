-- Prove2me | Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:57:30.000365+00:00
-- url     : https://prove2.me/theorems/9d5eeba1-90ec-5a25-8dc4-cd4745f0725a
-- title:
--   Lift POf Bounds
-- statement:
--   Definitions and structural lemmas for Lift POf Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LiftPOfBounds.lean

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.LiftLat
section Coch
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} R} {G : ℕ → C ⥤ ModuleCat.{0} R}
end Coch
section Sq
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
end Sq
section Fin
variable {R : Type} [CommRing R]
end Fin
section Main
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
end Main
end GlobalTheory.CompanionTheory.LiftLat


