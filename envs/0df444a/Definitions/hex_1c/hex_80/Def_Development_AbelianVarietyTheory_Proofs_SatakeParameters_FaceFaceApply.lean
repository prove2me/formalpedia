-- Prove2me | Definitions.hex_1c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FaceFaceApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:42:56.203806+00:00
-- url     : https://prove2.me/theorems/1c802604-5432-516b-b40f-477590bf1bf9
-- title:
--   Face Face Apply
-- statement:
--   Definitions and structural lemmas for Face Face Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FaceFaceApply.lean

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory
universe v u
namespace GlobalTheory.CatH.DSq
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{0} R)
noncomputable def term {n : ℕ} (s : ComposableArrows C (n + 2)) (f : Cn F n) (g : Fin (n + 1) → Fin (n + 3))
    (hg : Monotone g) : F.obj (s.obj (Fin.last (n + 2))) :=
  (F.map (s.map (homOfLE (Fin.le_last (g (Fin.last n)))))).hom (f (hg.functor ⋙ s))
end GlobalTheory.CatH.DSq


