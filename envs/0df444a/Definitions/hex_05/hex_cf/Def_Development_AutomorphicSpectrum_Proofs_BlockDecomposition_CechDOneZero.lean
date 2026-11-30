-- Prove2me | Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:47:37.138449+00:00
-- url     : https://prove2.me/theorems/05cf267e-cb1d-49a7-a862-448d224bb09e
-- title:
--   Cech DOne Zero
-- statement:
--   Definitions and structural lemmas for Cech DOne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechDOneZero.lean

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
abbrev Co (k : ℕ) : Type 1 := CH.Cn (CH.modF A) k
def one0 : Co A 0 := fun s => (1 : A.obj (s.obj (Fin.last 0)))
def aL : ∀ {p : ℕ}, (Fin (p + 1) → Co A 1) → Co A p := fun {p} =>
  Nat.rec (motive := fun p => (Fin (p + 1) → Co A 1) → Co A p) (fun _ => one0 A)
    (fun p ih β => (CH.mulP A).cupC (by omega : 1 + p = p + 1) (β 0 - β 1) (ih fun i => β i.succ)) p
def fP (z : Co A 2) {p : ℕ} (β : Fin (p + 1) → Co A 1) (k q : ℕ) (h : 2 * k + (p + 1) = q) : Co A q :=
  (CH.mulP A).cupC h (cupPowC A z k) ((CH.mulP A).cupC (by omega : 1 + p = p + 1) (β 0) (aL A β))
def gP (z : Co A 2) {p : ℕ} (β : Fin (p + 1) → Co A 1) (k q : ℕ) (h : 2 * k + p = q) : Co A q :=
  (CH.mulP A).cupC h (cupPowC A z k) (aL A β)
section Res
variable {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R) {U V : ObjectProperty C}
def resM (h : V ≤ U) : CH.Mor (CH.modF (U.ι ⋙ A)) (CH.modF (V.ι ⋙ A)) (RingHom.id R) where
  G := ObjectProperty.ιOfLE h
  τ _ := LinearMap.id
  nat _ _ := rfl
end Res
end GlobalTheory.CompanionTheory.ConeCech


