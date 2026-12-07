-- Prove2me | Definitions.hex_a4.hex_67.Def_WeilConjectures_CurveTrace_PerfectEpiEndTransport
-- name    : WeilConjectures_CurveTrace_PerfectEpiEndTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:45.705414+00:00
-- url     : https://prove2.me/theorems/a467072c-3bce-52cc-a91c-acd2d6dae0b1
-- title:
--   Endomorphisms compatible with an epimorphism, an isomorphism or a span of isomorphisms
-- statement:
--   In a category:
--   - if $u:A\to B$ is an epimorphism, $v:A\to D$, $f:B\to D$ with $uf=v$, and endomorphisms $a,b,d$ satisfy $ub=au$ and $vd=av$, then $bf=fd$;
--   - if $e:A\cong B$ and $ae=eb$, then $e^{-1}a=be^{-1}$;
--   - for isomorphisms $e_A:A\cong B$, $e_D:D\cong E$ and $r:B\to E$ intertwining the endomorphisms, the composite $e_A\,r\,e_D^{-1}$ intertwines $a$ and $d$
--   (composition written left to right).
-- source:
--   Auxiliary material of this formalization (category theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Preadditive.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Endomorphisms compatible with an epimorphism, an isomorphism or a span of isomorphisms -/

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {C : Type*} [Category* C] {A B D : C}

theorem epi_end_transport (u : A ⟶ B) [Epi u] (v : A ⟶ D) (f : B ⟶ D)
    (a : End A) (b : End B) (d : End D)
    (hu : u ≫ b = a ≫ u) (hv : v ≫ d = a ≫ v) (hf : u ≫ f = v) :
    b ≫ f = f ≫ d := by
  apply (cancel_epi u).1
  rw [← Category.assoc, hu, Category.assoc, hf, ← Category.assoc, hf, hv]

theorem iso_inverse_end_square (e : A ≅ B) (a : End A) (b : End B)
    (h : a ≫ e.hom = e.hom ≫ b) : e.inv ≫ a = b ≫ e.inv := by
  apply (cancel_mono e.hom).1
  rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem iso_span_end_square {E : C} (eA : A ≅ B) (eD : D ≅ E)
    (r : B ⟶ E) (a : End A) (b : End B) (d : End D) (e : End E)
    (hA : a ≫ eA.hom = eA.hom ≫ b)
    (hD : d ≫ eD.hom = eD.hom ≫ e) (hr : r ≫ e = b ≫ r) :
    (eA.hom ≫ r ≫ eD.inv) ≫ d = a ≫ (eA.hom ≫ r ≫ eD.inv) := by
  simp only [Category.assoc]
  rw [iso_inverse_end_square eD d e hD, ← Category.assoc r, hr]
  simp only [← Category.assoc]
  rw [← hA]

end WeilConjectures.CurveTrace


