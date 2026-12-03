-- Prove2me | Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:00.276492+00:00
-- url     : https://prove2.me/theorems/c051a408-cd1b-594a-a37d-287166c5ad15
-- title:
--   DForm Mem
-- statement:
--   Definitions and structural lemmas for DForm Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DFormMem.lean

import Mathlib
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DpZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
noncomputable section
namespace GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
def ga (i : Fin d) {n : ℕ} (s : ComposableArrows C n) (p q : Fin (n + 1)) (h : p ≤ q) :
    Φ.A.obj (s.obj (Fin.last n)) :=
  (Φ.A.map (s.map (homOfLE (Fin.le_last q)))).hom (E.a σ i (s.map (homOfLE h)))
theorem sa_val {n : ℕ} (i : Fin (n + 1)) (m : Fin n) :
    ((i.succAbove m : Fin (n + 1)) : ℕ) = if (m : ℕ) < i then (m : ℕ) else m + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def]
end GlobalTheory.CompanionTheory.CocProd


