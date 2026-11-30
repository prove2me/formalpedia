-- Prove2me | Definitions.hex_99.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevExistsPull
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevExistsPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T23:01:40.052248+00:00
-- url     : https://prove2.me/theorems/9914482f-8c81-4bbe-a5b1-2bf817212e0c
-- title:
--   Is Et Lev Exists Pull
-- statement:
--   Definitions and structural lemmas for Is Et Lev Exists Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtLevExistsPull.lean

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtLevZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
noncomputable section
namespace GlobalTheory.UPel.HT.EtLev
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {S S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R} {o : Obj b N s} {o' : Obj b N s'} {f : S' ⟶ S}
def secPush (m : ObjMap o' o f) (T : Over S') (u : T ⟶ o'.A) : Over.mk (T.hom ≫ f) ⟶ o.A :=
  Over.homMk (u.left ≫ m.φ) (by
    rw [Category.assoc, m.cart.1.w, ← Category.assoc, Over.w]; rfl)
end GlobalTheory.UPel.HT.EtLev


