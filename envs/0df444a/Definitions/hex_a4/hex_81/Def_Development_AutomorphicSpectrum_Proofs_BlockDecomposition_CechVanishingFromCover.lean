-- Prove2me | Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:24.493615+00:00
-- url     : https://prove2.me/theorems/a48137c5-74a6-563b-89ad-a4618fb90559
-- title:
--   Cech Vanishing From Cover
-- statement:
--   Definitions and structural lemmas for Cech Vanishing From Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechVanishingFromCover.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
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
noncomputable section
universe w v u
namespace GlobalTheory.CompanionTheory.CosieveMV
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
def Cob (W : ObjectProperty C) : ∀ j : ℕ, CrystallineSemistableComparison.CH.Cn F j → Prop
  | 0, x => ∀ s : ComposableArrows C 0, W (s.obj 0) → x s = 0
  | j + 1, x => ∃ y : CrystallineSemistableComparison.CH.Cn F j, ∀ s : ComposableArrows C (j + 1), W (s.obj 0) → x s = CrystallineSemistableComparison.CH.d F j y s
def Van (W : ObjectProperty C) (j : ℕ) : Prop :=
  ∀ x : CrystallineSemistableComparison.CH.Cn F j, (∀ s : ComposableArrows C (j + 1), W (s.obj 0) → CrystallineSemistableComparison.CH.d F j x s = 0) → Cob F W j x
variable {F}
def liftCh {W : ObjectProperty C} (hW : Cosieve W) {n : ℕ} (s : ComposableArrows C n) (h : W (s.obj 0)) :
    ComposableArrows W.FullSubcategory n :=
  W.lift s fun i => hW (s.map (homOfLE (Fin.zero_le i))) h
open Classical in

def extZ {W : ObjectProperty C} (hW : Cosieve W) {n : ℕ} (y : CrystallineSemistableComparison.CH.Cn (W.ι ⋙ F) n) : CrystallineSemistableComparison.CH.Cn F n :=
  fun s => if h : W (s.obj 0) then y (liftCh hW s h) else 0
def Wc {ι : Type} (U : ι → ObjectProperty C) (A S : Finset ι) : ObjectProperty C :=
  fun T => (∃ α ∈ A, U α T) ∧ capS U S T
end GlobalTheory.CompanionTheory.CosieveMV


