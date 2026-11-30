-- Prove2me | Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
-- name    : Nikodym_LowerBound_PrivateFamily
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:13:05.211526+00:00
-- url     : https://prove2.me/theorems/2527799b-6142-5ab0-acea-dcf29013fb33
-- title:
--   Private Family
-- statement:
--   Definitions and structural lemmas for Private Family, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
namespace Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
structure PrivateFamily (F : Type*) [Field F] (d : ℕ) (E : Type*) [Fintype E] where
  /-- The anchors of the lines. -/
  b : E → Fin d → F
  /-- The directions of the lines. -/
  v : E → Fin d → F
  /-- Every direction is nonzero. -/
  v_ne_zero : ∀ e, v e ≠ 0
  /-- The line through `b e` with direction `v e` contains no other anchor of the family. -/
  anchor_private : ∀ e f : E, ∀ t : F, b f = b e + t • v e → f = e
namespace PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
theorem b_injective : Function.Injective P.b := fun e f h ↦
  (P.anchor_private e f 0 (by rw [zero_smul, add_zero, h])).symm
section LineIdeal
variable [Algebra F K]
noncomputable def lineIdeal (e : E) : Ideal (MvPolynomial (Fin d) K) :=
  LowerBound.lineIdeal (liftPt (K := K) (P.b e)) (liftPt (P.v e))
end LineIdeal
section Subfamily
def comap {E' : Type*} [Fintype E'] (g : E' → E) (hg : Function.Injective g) :
    PrivateFamily F d E' where
  b := P.b ∘ g
  v := P.v ∘ g
  v_ne_zero e := P.v_ne_zero (g e)
  anchor_private e f t h := hg (P.anchor_private (g e) (g f) t h)
def restrict (s : Finset E) : PrivateFamily F d s :=
  P.comap Subtype.val Subtype.val_injective
end Subfamily
section Anchors
def anchors : Finset (Fin d → F) :=
  univ.map ⟨P.b, P.b_injective⟩
end Anchors
end PrivateFamily
end Nikodym.LowerBound


