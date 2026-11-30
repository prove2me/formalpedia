-- Prove2me | Definitions.hex_7a.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormula
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:52:35.942242+00:00
-- url     : https://prove2.me/theorems/7a1ede3a-05a1-4fd7-8624-dd4c3c96089b
-- title:
--   Shuffle Coboundary Formula
-- statement:
--   Definitions and structural lemmas for Shuffle Coboundary Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShuffleCoboundaryFormula.lean

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
namespace GlobalTheory.CompanionTheory.HopfC.Prism
section
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
def aT {n : ℕ} (w : Cn (box F) (n + 1)) (i j : ℕ) : Bi F 1 (n + 1) :=
  if h : i < n + 2 ∧ j < n + 3 then
    bv F ((sI (⟨i, h.1⟩ : Fin (n + 1 + 1))).comp (dl (⟨j, h.2⟩ : Fin (n + 1 + 1 + 1))))
      ((Fin.predAboveOrderHom (⟨i, h.1⟩ : Fin (n + 1 + 1))).comp (dl (⟨j, h.2⟩ : Fin (n + 1 + 1 + 1)))) w
  else 0
def bT {n : ℕ} (w : Cn (box F) (n + 1)) (k j : ℕ) : Bi F 1 (n + 1) :=
  if h : k < n + 1 ∧ j < n + 2 then
    bv F (sI (⟨k, h.1⟩ : Fin (n + 1)))
      ((dl (⟨j, h.2⟩ : Fin (n + 1 + 1))).comp (Fin.predAboveOrderHom (⟨k, h.1⟩ : Fin (n + 1)))) w
  else 0
variable {F}
end
end GlobalTheory.CompanionTheory.HopfC.Prism


