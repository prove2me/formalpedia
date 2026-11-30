-- Prove2me | Definitions.hex_6f.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolution
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolution
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:08:27.428134+00:00
-- url     : https://prove2.me/theorems/6fe3dcdc-2640-451e-ac82-749e4b5a7246
-- title:
--   Initial Object Augmented Resolution
-- statement:
--   Definitions and structural lemmas for Initial Object Augmented Resolution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InitialObjectAugmentedResolution.lean

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
noncomputable section
namespace GlobalTheory.CompanionTheory.InitialCoh
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T₀ : C}
def pre (h : Limits.IsInitial T₀) {n : ℕ} (s : ComposableArrows C n) : ComposableArrows C (n + 1) :=
  s.precomp (h.to s.left)
def con (F : C ⥤ ModuleCat.{w} R) (h : Limits.IsInitial T₀) (n : ℕ) (y : Cn F (n + 1)) : Cn F n := fun s => y (pre h s)
end GlobalTheory.CompanionTheory.InitialCoh


