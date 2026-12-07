-- Prove2me | Definitions.hex_e3.hex_d3.Def_WeilConjectures_CurveTrace_PerfectMappedEndConjugation
-- name    : WeilConjectures_CurveTrace_PerfectMappedEndConjugation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:56.66316+00:00
-- url     : https://prove2.me/theorems/e3d3bf6d-14ba-5507-8ac4-33303d7f17c3
-- title:
--   Endomorphisms identified by an isomorphism between images under two functors, and their powers
-- statement:
--   Let $F:\mathcal C\to\mathcal E$, $G:\mathcal D\to\mathcal E$ be functors, $e:F(X)\cong G(Y)$, and endomorphisms $a$ of $X$, $b$ of $Y$ with $F(a)\,e=e\,G(b)$. Then conjugation by $e$ sends $F(a)$ to $G(b)$, and $F(a^r)$ to $G(b^r)$ for every $r\in\mathbb N$.
-- source:
--   Auxiliary material of this formalization (category theory), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Conj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Endomorphisms identified by an isomorphism between images under two functors, and their powers -/

open CategoryTheory
namespace WeilConjectures.CurveTrace

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  (F : C ⥤ E) (G : D ⥤ E) {X : C} {Y : D} (e : F.obj X ≅ G.obj Y)
  (a : End X) (b : End Y) (h : F.map a ≫ e.hom = e.hom ≫ G.map b)

include h in
theorem mapped_end_conj : e.conj (F.map a) = G.map b := by
  rw [Iso.conj_apply, h, Iso.inv_hom_id_assoc]

include h in
theorem mapped_end_conj_pow (r : ℕ) : e.conj (F.map (a ^ r)) = G.map (b ^ r) := by
  change e.conj ((F.mapEnd X) (a ^ r)) = (G.mapEnd Y) (b ^ r)
  rw [(F.mapEnd X).map_pow, Iso.conj_pow, (G.mapEnd Y).map_pow]
  have hc : e.conj ((F.mapEnd X) a) = (G.mapEnd Y) b := mapped_end_conj F G e a b h
  exact congrArg (fun t : End (G.obj Y) => t ^ r) hc

end WeilConjectures.CurveTrace


