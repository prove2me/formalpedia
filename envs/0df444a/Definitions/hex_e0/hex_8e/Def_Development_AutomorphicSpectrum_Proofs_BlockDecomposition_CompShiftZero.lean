-- Prove2me | Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:45.423891+00:00
-- url     : https://prove2.me/theorems/e08eadd1-eeae-5b4c-9b5b-97570f7d348d
-- title:
--   Comp Shift Zero
-- statement:
--   Definitions and structural lemmas for Comp Shift Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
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
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
namespace GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
def comp (r : ℕ) {n : ℕ} (c : Cn Φ.rees n) : Cn (Φ.S r).fn n :=
  fun s => (show Φ.Pr (s.obj (Fin.last n)) from c s) r
def asm {n : ℕ} (x : ∀ r, Cn (Φ.S r).fn n) : Cn Φ.rees n :=
  fun s => (show Φ.Pr (s.obj (Fin.last n)) from fun r => x r s)
def cv {T : C} (x : Φ.rees.obj T) (r : ℕ) : (Φ.S r).fn.obj T := (show Φ.Pr T from x) r
def shiftV {T : C} (m : ∀ r, (Φ.S (r + 1)).S T) : Φ.rees.obj T :=
  show Φ.Pr T from fun r => match r with
    | 0 => 0
    | r + 1 => m r
def shiftC {n : ℕ} (m : ∀ r, Cn (Φ.S (r + 1)).fn n) : Cn Φ.rees n :=
  fun s => shiftV Φ fun r => m r s
def up (ξ : R) (hξ : ∀ r T x, x ∈ (Φ.S r).S T → ξ • x ∈ (Φ.S (r + 1)).S T) (r : ℕ) :
    (Φ.S r).fn ⟶ (Φ.S (r + 1)).fn where
  app T := ModuleCat.ofHom ((ξ • (LinearMap.id : F.obj T →ₗ[R] F.obj T)).restrict fun x hx => hξ r T x hx)
  naturality T T' φ := by
    ext x
    exact Subtype.ext (map_smul (F.map φ).hom ξ x.1).symm
end GlobalTheory.CompanionTheory.ReesUp


