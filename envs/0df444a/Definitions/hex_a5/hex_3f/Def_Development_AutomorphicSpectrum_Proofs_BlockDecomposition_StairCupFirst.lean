-- Prove2me | Definitions.hex_a5.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StairCupFirst
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StairCupFirst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:26:06.949685+00:00
-- url     : https://prove2.me/theorems/a53f0823-27f2-52d5-9d6c-ced638a4743e
-- title:
--   Stair Cup First
-- statement:
--   Definitions and structural lemmas for Stair Cup First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StairCupFirst.lean

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.StairCupFirst
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}
  {T₁ : Res.{1} F₁} {T₂ : Res.{1} F₂} {T₃ : Res.{1} F₃} {P : Pairing F₁ F₂ F₃}
end GlobalTheory.CompanionTheory.StairCupFirst


