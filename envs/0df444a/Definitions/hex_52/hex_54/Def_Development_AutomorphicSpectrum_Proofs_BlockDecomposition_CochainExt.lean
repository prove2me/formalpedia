-- Prove2me | Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:03.37317+00:00
-- url     : https://prove2.me/theorems/52540715-541d-56e4-992a-11c1268b49b2
-- title:
--   Cochain Ext
-- statement:
--   Definitions and structural lemmas for Cochain Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainExt.lean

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
namespace GlobalTheory.CompanionTheory.CatPieces
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
  {ι : Type t} (c : C → ι)
abbrev piece (i : ι) : ObjectProperty C := fun T => c T = i
abbrev res (i : ι) : Mor F ((ObjectProperty.ι (piece c i)) ⋙ F) (RingHom.id R) :=
  Mor.restrict F (ObjectProperty.ι (piece c i))
variable {c}
theorem chain_piece (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') {n : ℕ} (s : ComposableArrows C n)
    (k : Fin (n + 1)) : c (s.obj k) = c (s.obj 0) :=
  (hc (s.map (homOfLE (Fin.zero_le k)))).symm
variable {F}
def glue (hc : ∀ {T T' : C}, (T ⟶ T') → c T = c T') {n : ℕ}
    (g : ∀ i, Cn ((ObjectProperty.ι (piece c i)) ⋙ F) n) : Cn F n :=
  fun s => g (c (s.obj 0)) (ObjectProperty.lift (piece c (c (s.obj 0))) s (chain_piece hc s))
end GlobalTheory.CompanionTheory.CatPieces


